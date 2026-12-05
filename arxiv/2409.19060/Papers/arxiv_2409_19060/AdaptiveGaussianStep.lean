module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.AnalyticGaussianVec
public import Papers.arxiv_2409_19060.NotearsGradient
public import Papers.arxiv_2409_19060.ScoreCurate
public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Matrix NNReal ENNReal

public section

/-!
# Algorithm 2 (`Adaptive Priv-Minimize`) and Cumulative Analytic Gaussian Privacy

Formalizes Section 3.2, Algorithm 2 (`\label{CURATE_algo}`, `main.tex:350–374`,
`arXiv:2409.19060v1`): `algo2Schedule`, `algo2_total_budget`, kernel measurability, post-noise
(`Δ₂ = d * s / n`) and pre-noise (`Δ₂ = √(d (d - 1)) * s / n`, `main.tex:216`) Analytic Gaussian
steps, `I`-step composition, and NOTEARS (`notearsSampleGrad`).
-/

section Algorithm2Schedule

/-- **Algorithm 2 per-iteration privacy budget schedule (`main.tex:361`)**:
`ε_k = ε₀ ^ (1 + k / (I - 1))` at step `k ∈ {0, ..., I - 1}` (`I ≥ 2`). -/
noncomputable def algo2Schedule (ε₀ : ℝ) (I k : ℕ) : ℝ := ε₀ ^ (1 + (k : ℝ) / ((I : ℝ) - 1))
lemma algo2Schedule_def (ε₀ : ℝ) (I k : ℕ) :
    algo2Schedule ε₀ I k = ε₀ ^ (1 + (k : ℝ) / ((I : ℝ) - 1)) := by rfl

/-- At `k = 0`, Algorithm 2 uses privacy budget `ε₀`. -/
@[simp] lemma algo2Schedule_zero (ε₀ : ℝ) (I : ℕ) : algo2Schedule ε₀ I 0 = ε₀ := by
  rw [algo2Schedule_def]; simp [Real.rpow_one]

/-- At the final iteration `k = I - 1` (`I ≥ 2`), Algorithm 2 uses privacy budget `ε₀ ^ 2`. -/
lemma algo2Schedule_last (ε₀ : ℝ) {I : ℕ} (hI : 2 ≤ I) :
    algo2Schedule ε₀ I (I - 1) = ε₀ ^ (2 : ℕ) := by
  have hsub : (I : ℝ) - 1 ≠ 0 := by have h2 : (2 : ℝ) ≤ I := Nat.cast_le.mpr hI; linarith
  rw [algo2Schedule_def, Nat.cast_sub (by omega), Nat.cast_one, div_self hsub, ← Real.rpow_two]
  norm_num

/-- Positivity of `algo2Schedule ε₀ I k` whenever `0 < ε₀`. -/
lemma algo2Schedule_pos {ε₀ : ℝ} (hε : 0 < ε₀) (I k : ℕ) : 0 < algo2Schedule ε₀ I k := by
  rw [algo2Schedule_def]; exact Real.rpow_pos_of_pos hε _

private lemma algo2Schedule_exp_lt {I j k : ℕ} (hI : 2 ≤ I) (hjk : j < k) :
    1 + (j : ℝ) / ((I : ℝ) - 1) < 1 + (k : ℝ) / ((I : ℝ) - 1) := by
  have hI_pos : (0 : ℝ) < (I : ℝ) - 1 := by have h2 : (2 : ℝ) ≤ I := Nat.cast_le.mpr hI; linarith
  linarith [div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) hI_pos]

/-- High-privacy regime (`0 < ε₀ < 1`): `algo2Schedule ε₀ I` is strictly decreasing (`I ≥ 2`). -/
theorem algo2Schedule_strictAnti_of_lt_one {ε₀ : ℝ} {I : ℕ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hI : 2 ≤ I) : StrictAnti (algo2Schedule ε₀ I) :=
  fun _ _ hjk ↦ Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (algo2Schedule_exp_lt hI hjk)

/-- Low-privacy regime (`1 < ε₀`): `algo2Schedule ε₀ I` is strictly increasing (`I ≥ 2`). -/
theorem algo2Schedule_strictMono_of_one_lt {ε₀ : ℝ} {I : ℕ}
    (hε : 1 < ε₀) (hI : 2 ≤ I) : StrictMono (algo2Schedule ε₀ I) :=
  fun _ _ hjk ↦ Real.rpow_lt_rpow_of_exponent_lt hε (algo2Schedule_exp_lt hI hjk)

private lemma algo2Schedule_eq_mul_rpow {ε₀ : ℝ} (hε : 0 < ε₀) (I k : ℕ) :
    algo2Schedule ε₀ I k = ε₀ * (ε₀ ^ ((1 : ℝ) / ((I : ℝ) - 1))) ^ k := by
  rw [algo2Schedule_def, Real.rpow_add hε, Real.rpow_one]
  congr 1; rw [div_eq_mul_one_div, mul_comm, Real.rpow_mul hε.le, Real.rpow_natCast]

/-- Exact closed-form cumulative privacy budget across `I ≥ 2` iterations of Algorithm 2. -/
theorem algo2_total_budget {ε₀ : ℝ} (hε : 0 < ε₀) (hne : ε₀ ≠ 1) {I : ℕ} (hI : 2 ≤ I) :
    ∑ k ∈ Finset.range I, algo2Schedule ε₀ I k =
      ε₀ * (ε₀ ^ ((I : ℝ) / ((I : ℝ) - 1)) - 1) / (ε₀ ^ ((1 : ℝ) / ((I : ℝ) - 1)) - 1) := by
  set d : ℝ := (I : ℝ) - 1; set r : ℝ := ε₀ ^ ((1 : ℝ) / d)
  have hd_pos : 0 < d := by have h2 : (2 : ℝ) ≤ I := Nat.cast_le.mpr hI; linarith
  have hr_pow : r ^ I = ε₀ ^ ((I : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; congr 1; ring
  have hr_ne : r ≠ 1 := by
    intro hr1; apply hne
    calc ε₀ = ε₀ ^ (1 : ℝ) := (Real.rpow_one ε₀).symm
      _ = ε₀ ^ (((1 : ℝ) / d) * d) := by rw [one_div_mul_cancel hd_pos.ne']
      _ = r ^ d := Real.rpow_mul hε.le _ _
      _ = 1 := by rw [hr1, Real.one_rpow]
  calc ∑ k ∈ Finset.range I, algo2Schedule ε₀ I k
      = ε₀ * ∑ k ∈ Finset.range I, r ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simpa [d, r] using algo2Schedule_eq_mul_rpow hε I k
    _ = ε₀ * (ε₀ ^ ((I : ℝ) / d) - 1) / (r - 1) := by rw [geom_sum_eq hr_ne I, hr_pow]; ring

end Algorithm2Schedule

section KernelMeasurability

/-- Zeroing the diagonal entries of a `d × d` matrix is measurable. -/
theorem measurable_zeroDiag {d : ℕ} : Measurable (zeroDiag (d := d)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  by_cases hij : i = j
  · rw [show (fun W : Matrix (Fin d) (Fin d) ℝ ↦ zeroDiag W i j) = fun _ ↦ 0 from by
      ext W; simp [zeroDiag_apply, hij]]; exact measurable_const
  · rw [show (fun W : Matrix (Fin d) (Fin d) ℝ ↦ zeroDiag W i j) = fun W ↦ W i j from by
      ext W; simp [zeroDiag_apply, hij]]; exact (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Entrywise clipping of a `d × d` matrix is measurable. -/
theorem measurable_clipMatrix {d : ℕ} (s : ℝ) : Measurable (clipMatrix (d := d) s) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [clipMatrix_def, Matrix.of_apply]
  exact measurable_const.max
    (measurable_const.min ((measurable_pi_apply j).comp (measurable_pi_apply i)))

/-- Clipped empirical mean gradient `W ↦ clippedGradAvg (g W) s D` is measurable whenever each
per-sample gradient `W ↦ g W z` is measurable. -/
theorem measurable_clippedGradAvg {Z : Type*} {n d : ℕ}
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z)) (s : ℝ) (D : Fin n → Z) :
    Measurable (fun W ↦ clippedGradAvg (g W) s D) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [clippedGradAvg_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).const_mul ((n : ℝ)⁻¹)
  exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
    ((measurable_clipMatrix s).comp (hg (D k)))

/-- Measurability of `μ ↦ gaussianVecMeasure μ σ` on `EuclideanSpace ℝ ι`. -/
theorem measurable_gaussianVecMeasure {ι : Type*} [Fintype ι] (σ : ℝ) :
    Measurable (fun μ : EuclideanSpace ℝ ι ↦ gaussianVecMeasure μ σ) := by
  let κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    Kernel.const (EuclideanSpace ℝ ι) (stdGaussian (EuclideanSpace ℝ ι))
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  rw [show (fun μ : EuclideanSpace ℝ ι ↦ gaussianVecMeasure μ σ s) =
      fun μ ↦ ∫⁻ z, s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (μ + σ • z) ∂κ μ from by
    ext μ; have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦ μ + σ • z) :=
      ((continuous_id.const_smul σ).const_add μ).measurable
    rw [gaussianVecMeasure_def, Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]; rfl]
  have hind : Measurable (Function.uncurry fun μ z : EuclideanSpace ℝ ι ↦
      s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (μ + σ • z)) :=
    (measurable_const.indicator hs).comp
      (continuous_fst.add (continuous_snd.const_smul σ)).measurable
  exact hind.lintegral_kernel_prod_right

private lemma measurable_toLp_matrix (d : ℕ) : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦
    WithLp.toLp 2 fun p : Fin d × Fin d ↦ M p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin d ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))

private lemma measurable_ofLp_matrix (d : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d × Fin d) ↦ Matrix.of fun i j ↦ x (i, j)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d × Fin d ↦ ℝ))).measurable

/-- Measurability of `M ↦ gaussianMatrixMeasure M σ` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem measurable_gaussianMatrixMeasure {d : ℕ} (σ : ℝ) :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ gaussianMatrixMeasure M σ) := by
  rw [show (fun M : Matrix (Fin d) (Fin d) ℝ ↦ gaussianMatrixMeasure M σ) =
      fun M ↦ (gaussianVecMeasure (WithLp.toLp 2 fun p : Fin d × Fin d ↦ M p.1 p.2) σ).map
        (fun x ↦ Matrix.of fun i j ↦ x (i, j)) from funext fun M ↦ gaussianMatrixMeasure_def M σ]
  exact (Measure.measurable_map _ (measurable_ofLp_matrix d)).comp
    ((measurable_gaussianVecMeasure σ).comp (measurable_toLp_matrix d))

private lemma measurable_map_uncurry {Θ Ω Ω' : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Q : Θ → Measure Ω} (hQm : Measurable Q) (hQprob : ∀ x, IsProbabilityMeasure (Q x))
    {f : Θ → Ω → Ω'} (hf : Measurable (Function.uncurry f)) :
    Measurable fun x ↦ (Q x).map (f x) := by
  let κ : Kernel Θ Ω := Kernel.mk Q hQm; have _ : IsMarkovKernel κ := ⟨hQprob⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfun : (fun x ↦ ((Q x).map (f x)) s) =
      fun x ↦ ∫⁻ y, s.indicator (1 : Ω' → ℝ≥0∞) (f x y) ∂κ x := by
    ext x; have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfx hs, ← lintegral_indicator_one (hfx hs)]; rfl
  rw [hfun]
  have hind : Measurable (Function.uncurry fun x y ↦ s.indicator (1 : Ω' → ℝ≥0∞) (f x y)) :=
    (measurable_const.indicator hs).comp hf
  exact hind.lintegral_kernel_prod_right

private lemma measurable_bind_uncurry {Θ Ω₁ Ω₂ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Θ → Measure Ω₁} (hPm : Measurable P) (hPprob : ∀ x, IsProbabilityMeasure (P x))
    {K : Θ → Ω₁ → Measure Ω₂} (hKm : Measurable (Function.uncurry K)) :
    Measurable fun x ↦ (P x).bind (K x) := by
  let κ : Kernel Θ Ω₁ := Kernel.mk P hPm; have _ : IsMarkovKernel κ := ⟨hPprob⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfun : (fun x ↦ ((P x).bind (K x)) s) = fun x ↦ ∫⁻ y, K x y s ∂κ x := by
    ext x
    have hKx : AEMeasurable (K x) (P x) :=
      (hKm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [Measure.bind_apply hs hKx]; rfl
  rw [hfun]
  have hind : Measurable (Function.uncurry fun x y ↦ K x y s) :=
    (Measure.measurable_coe hs).comp hKm
  exact hind.lintegral_kernel_prod_right

private lemma isProbabilityMeasure_bind_uncurry {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (P : Measure Ω₁) [IsProbabilityMeasure P]
    {K : Ω₁ → Measure Ω₂} (hKm : Measurable K) (hKprob : ∀ y, IsProbabilityMeasure (K y)) :
    IsProbabilityMeasure (P.bind K) :=
  isProbabilityMeasure_bind hKm.aemeasurable (ae_of_all _ hKprob)

end KernelMeasurability

section AdaptiveGaussianStep

private lemma frobSensitivity_pos {n d : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) :
    0 < (d : ℝ) * s / (n : ℝ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n); positivity

private lemma isDifferentiallyPrivate_gaussianMatrix_of_pos {Z : Type*} {n d : ℕ}
    {q : (Fin n → Z) → Matrix (Fin d) (Fin d) ℝ} {Δ₂ ε δ σ : ℝ} (hΔ : 0 < Δ₂)
    (hq : ∀ D D' : Fin n → Z, AdjacentDatasets D D' → Matrix.matrixFrobNorm (q D - q D') ≤ Δ₂)
    (hε : 0 ≤ ε) (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxDPMechanism (fun D ↦ gaussianMatrixMeasure (q D) σ) ε δ := by
  rcases (satisfiesAnalyticGaussian_iff Δ₂ ε δ σ).mp hsat with ⟨hσ, _, hlhs⟩
  exact isDifferentiallyPrivate_gaussianMatrix hq hε
    ((satisfiesAnalyticGaussian_iff Δ₂ ε δ σ).mpr ⟨hσ, hΔ, hlhs⟩)

private theorem IsApproxDPMechanism.bindKernel {Z Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {n : ℕ}
    {M : (Fin n → Z) → Measure Ω₁} {ε δ : ℝ}
    (hM_prob : ∀ D, IsProbabilityMeasure (M D)) (hM_dp : IsApproxDPMechanism M ε δ)
    {K : Ω₁ → Measure Ω₂} (hKm : Measurable K) (hK_prob : ∀ y, IsProbabilityMeasure (K y)) :
    IsApproxDPMechanism (fun D ↦ (M D).bind K) ε δ := by
  have hK_dp : ∀ y : Ω₁, IsDifferentiallyPrivate (fun _ : Fin n → Z ↦ K y) 0 0 := fun y ↦ by
    rw [isDifferentiallyPrivate_iff]; intro D D' _
    exact isApproxIndistinguishable_zero_zero_refl (K y)
  have hprod : IsDifferentiallyPrivate
      (fun D : Fin n → Z ↦ (M D).bind fun y ↦ (K y).map (Prod.mk y)) (ε + 0) (δ + 0) :=
    IsDifferentiallyPrivate.bindProd_of_isProbabilityMeasure hM_prob (fun _ ↦ hKm.aemeasurable)
      (fun _ y ↦ hK_prob y) ((isApproxDPMechanism_iff M ε δ).mp hM_dp) hK_dp
  have hsnd := ((isApproxDPMechanism_iff _ _ _).mpr hprod).postProcess measurable_snd
  have heq : (fun D : Fin n → Z ↦ ((M D).bind fun y ↦ (K y).map (Prod.mk y)).map Prod.snd) =
      fun D ↦ (M D).bind K := by
    funext D
    have hae : AEMeasurable (fun y : Ω₁ ↦ (K y).map (Prod.mk y)) (M D) :=
      (measurable_map_uncurry hKm hK_prob (measurable_fst.prodMk measurable_snd)).aemeasurable
    rw [Measure.map_bind hae measurable_snd.aemeasurable]
    refine Measure.bind_congr_right (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [Measure.map_map measurable_snd measurable_prodMk_left]; simp [Function.comp_def]
  rw [heq, add_zero, add_zero] at hsnd; exact hsnd

section MatrixStepGeneric

variable {Z : Type*} {n d : ℕ}
  (noisyGrad : Matrix (Fin d) (Fin d) ℝ → (Fin n → Z) → Measure (Matrix (Fin d) (Fin d) ℝ))
  (stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)

/-- Generic pushforward of a noisy gradient kernel `noisyGrad W D` by an update `stepUpdate W`. -/
noncomputable def adaptiveMatrixStep (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (noisyGrad W D).map (stepUpdate W)
lemma adaptiveMatrixStep_def (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    adaptiveMatrixStep noisyGrad stepUpdate D W = (noisyGrad W D).map (stepUpdate W) := by rfl

private lemma isProbabilityMeasure_adaptiveMatrixStep
    {noisyGrad : Matrix (Fin d) (Fin d) ℝ → (Fin n → Z) → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hprob : ∀ W D, IsProbabilityMeasure (noisyGrad W D))
    {stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hstep : ∀ W, Measurable (stepUpdate W)) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (adaptiveMatrixStep noisyGrad stepUpdate D W) := by
  have _ := hprob W D
  exact (Measure.isProbabilityMeasure_map_iff (hstep W).aemeasurable).mpr inferInstance

private lemma measurable_adaptiveMatrixStep
    {noisyGrad : Matrix (Fin d) (Fin d) ℝ → (Fin n → Z) → Measure (Matrix (Fin d) (Fin d) ℝ)}
    {stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {D : Fin n → Z} (hng : Measurable (fun W ↦ noisyGrad W D))
    (hprob : ∀ W, IsProbabilityMeasure (noisyGrad W D))
    (hstep : Measurable (Function.uncurry stepUpdate)) :
    Measurable (fun W ↦ adaptiveMatrixStep noisyGrad stepUpdate D W) :=
  measurable_map_uncurry hng hprob hstep

end MatrixStepGeneric

section NoisyGrad

variable {Z : Type*} {n d : ℕ}

/-- One-step Analytic Gaussian clipped gradient mechanism with post-noise zeroed diagonal
(Algorithm 2, lines 2–3 and 10–11, `main.tex:357–358, 368–369`). -/
noncomputable def adaptiveGaussianNoisyGrad (g : Z → Matrix (Fin d) (Fin d) ℝ) (s σ : ℝ)
    (D : Fin n → Z) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (gaussianMatrixMeasure (clippedGradAvg g s D) σ).map zeroDiag
lemma adaptiveGaussianNoisyGrad_def (g : Z → Matrix (Fin d) (Fin d) ℝ) (s σ : ℝ) (D : Fin n → Z) :
    adaptiveGaussianNoisyGrad g s σ D =
      (gaussianMatrixMeasure (clippedGradAvg g s D) σ).map zeroDiag := by rfl

instance isProbabilityMeasure_adaptiveGaussianNoisyGrad (g : Z → Matrix (Fin d) (Fin d) ℝ)
    (s σ : ℝ) (D : Fin n → Z) : IsProbabilityMeasure (adaptiveGaussianNoisyGrad g s σ D) :=
  (Measure.isProbabilityMeasure_map_iff measurable_zeroDiag.aemeasurable).mpr inferInstance

theorem measurable_adaptiveGaussianNoisyGrad
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z)) (s σ : ℝ) (D : Fin n → Z) :
    Measurable (fun W ↦ adaptiveGaussianNoisyGrad (g W) s σ D) :=
  (Measure.measurable_map _ measurable_zeroDiag).comp
    ((measurable_gaussianMatrixMeasure σ).comp (measurable_clippedGradAvg hg s D))

/-- **Per-step Analytic Gaussian noisy gradient privacy** with sensitivity `Δ₂ = d * s / n`
(`[NeZero n]`, `0 < s`, `1 ≤ d`). -/
theorem adaptiveGaussianNoisyGrad_isApproxDP [NeZero n] (g : Z → Matrix (Fin d) (Fin d) ℝ)
    {s ε₀ δ σ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hε : 0 < ε₀) (I k : ℕ)
    (hsat : SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ σ) :
    IsApproxDPMechanism (adaptiveGaussianNoisyGrad (n := n) g s σ) (algo2Schedule ε₀ I k) δ :=
  (isDifferentiallyPrivate_gaussianMatrix_of_pos (frobSensitivity_pos hs hd)
    (fun _ _ hadj ↦ clippedGradAvg_frob_sensitivity_le g hs.le hadj)
    (algo2Schedule_pos hε I k).le hsat).postProcess measurable_zeroDiag

/-- Pre-noise diagonal-zeroed Analytic Gaussian clipped gradient mechanism (`main.tex:216`),
yielding reduced sensitivity `Δ₂ = √(d (d - 1)) * s / n`. -/
noncomputable def adaptiveGaussianZeroDiagNoisyGrad (g : Z → Matrix (Fin d) (Fin d) ℝ) (s σ : ℝ)
    (D : Fin n → Z) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (gaussianMatrixMeasure (zeroDiag (clippedGradAvg g s D)) σ).map zeroDiag
lemma adaptiveGaussianZeroDiagNoisyGrad_def (g : Z → Matrix (Fin d) (Fin d) ℝ) (s σ : ℝ)
    (D : Fin n → Z) : adaptiveGaussianZeroDiagNoisyGrad g s σ D =
      (gaussianMatrixMeasure (zeroDiag (clippedGradAvg g s D)) σ).map zeroDiag := by rfl

instance isProbabilityMeasure_adaptiveGaussianZeroDiagNoisyGrad
    (g : Z → Matrix (Fin d) (Fin d) ℝ) (s σ : ℝ) (D : Fin n → Z) :
    IsProbabilityMeasure (adaptiveGaussianZeroDiagNoisyGrad g s σ D) :=
  (Measure.isProbabilityMeasure_map_iff measurable_zeroDiag.aemeasurable).mpr inferInstance

theorem measurable_adaptiveGaussianZeroDiagNoisyGrad
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z)) (s σ : ℝ) (D : Fin n → Z) :
    Measurable (fun W ↦ adaptiveGaussianZeroDiagNoisyGrad (g W) s σ D) :=
  (Measure.measurable_map _ measurable_zeroDiag).comp
    ((measurable_gaussianMatrixMeasure σ).comp
      (measurable_zeroDiag.comp (measurable_clippedGradAvg hg s D)))

/-- **Sharpened per-step Analytic Gaussian noisy gradient privacy (`main.tex:216`)**
for `0 < s` and `2 ≤ d` with reduced sensitivity `Δ₂ = √(d (d - 1)) * s / n`
(`AdjacentDatasets` ensures `n > 0`). -/
theorem adaptiveGaussianZeroDiagNoisyGrad_isApproxDP (g : Z → Matrix (Fin d) (Fin d) ℝ)
    {s ε₀ δ σ : ℝ} (hs : 0 < s) (hd : 2 ≤ d) (hε : 0 < ε₀) (I k : ℕ)
    (hsat : SatisfiesAnalyticGaussian (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ σ) :
    IsApproxDPMechanism (adaptiveGaussianZeroDiagNoisyGrad (n := n) g s σ)
      (algo2Schedule ε₀ I k) δ :=
  (isDifferentiallyPrivate_gaussianMatrix
    (fun _ _ hadj ↦ zeroDiag_clippedGradAvg_frob_sensitivity_le g hs.le
      (le_trans one_le_two hd) hadj)
    (algo2Schedule_pos hε I k).le hsat).postProcess measurable_zeroDiag

end NoisyGrad

section StepDefs

variable {Z : Type*} {n d : ℕ}
  (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)
  (stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
  (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ)

/-- One iteration of Algorithm 2 (`Adaptive Priv-Minimize`, lines 5–8, `main.tex:361–366`). -/
noncomputable def adaptiveGaussianStep : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  adaptiveMatrixStep (fun W' D' ↦ adaptiveGaussianNoisyGrad (g W') s σ D') stepUpdate D W
lemma adaptiveGaussianStep_def : adaptiveGaussianStep g stepUpdate s σ D W =
    (adaptiveGaussianNoisyGrad (g W) s σ D).map (stepUpdate W) := by rfl

/-- One iteration of Algorithm 2 using pre-noise diagonal zeroing (`main.tex:216`). -/
noncomputable def adaptiveGaussianZeroDiagStep : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  adaptiveMatrixStep (fun W' D' ↦ adaptiveGaussianZeroDiagNoisyGrad (g W') s σ D') stepUpdate D W
lemma adaptiveGaussianZeroDiagStep_def : adaptiveGaussianZeroDiagStep g stepUpdate s σ D W =
    (adaptiveGaussianZeroDiagNoisyGrad (g W) s σ D).map (stepUpdate W) := by rfl

end StepDefs

section StepLemmas

variable {Z : Type*} {n d : ℕ}
  {stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem measurable_adaptiveGaussianStep
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z)) (hstep : Measurable (Function.uncurry stepUpdate))
    (s σ : ℝ) (D : Fin n → Z) : Measurable (fun W ↦ adaptiveGaussianStep g stepUpdate s σ D W) :=
  measurable_adaptiveMatrixStep (measurable_adaptiveGaussianNoisyGrad hg s σ D)
    (fun _ ↦ inferInstance) hstep

theorem measurable_adaptiveGaussianZeroDiagStep
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z)) (hstep : Measurable (Function.uncurry stepUpdate))
    (s σ : ℝ) (D : Fin n → Z) :
    Measurable (fun W ↦ adaptiveGaussianZeroDiagStep g stepUpdate s σ D W) :=
  measurable_adaptiveMatrixStep (measurable_adaptiveGaussianZeroDiagNoisyGrad hg s σ D)
    (fun _ ↦ inferInstance) hstep

section ExplicitG

variable (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)

lemma isProbabilityMeasure_adaptiveGaussianStep (hstep : ∀ W, Measurable (stepUpdate W))
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (adaptiveGaussianStep g stepUpdate s σ D W) :=
  isProbabilityMeasure_adaptiveMatrixStep (fun _ _ ↦ inferInstance) hstep D W

/-- **Per-iteration `(ε_k, δ)`-DP of Algorithm 2** at iterate `W`
(`[NeZero n]`, `0 < s`, `1 ≤ d`, `Δ₂ = d * s / n`). -/
theorem adaptiveGaussianStep_isApproxDP [NeZero n] (hstep : ∀ W, Measurable (stepUpdate W))
    {s ε₀ δ σ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hε : 0 < ε₀) (I k : ℕ)
    (hsat : SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ σ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism (fun D : Fin n → Z ↦ adaptiveGaussianStep g stepUpdate s σ D W)
      (algo2Schedule ε₀ I k) δ :=
  (adaptiveGaussianNoisyGrad_isApproxDP (n := n) (g W) hs hd hε I k hsat).postProcess (hstep W)

lemma isProbabilityMeasure_adaptiveGaussianZeroDiagStep (hstep : ∀ W, Measurable (stepUpdate W))
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (adaptiveGaussianZeroDiagStep g stepUpdate s σ D W) :=
  isProbabilityMeasure_adaptiveMatrixStep (fun _ _ ↦ inferInstance) hstep D W

/-- **Sharpened per-iteration `(ε_k, δ)`-DP of Algorithm 2 (`main.tex:216`)** at `W`
(`0 < s`, `2 ≤ d`). -/
theorem adaptiveGaussianZeroDiagStep_isApproxDP (hstep : ∀ W, Measurable (stepUpdate W))
    {s ε₀ δ σ : ℝ} (hs : 0 < s) (hd : 2 ≤ d) (hε : 0 < ε₀) (I k : ℕ)
    (hsat : SatisfiesAnalyticGaussian (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ σ) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism (fun D : Fin n → Z ↦ adaptiveGaussianZeroDiagStep g stepUpdate s σ D W)
      (algo2Schedule ε₀ I k) δ :=
  (adaptiveGaussianZeroDiagNoisyGrad_isApproxDP (n := n) (g W) hs hd hε I k hsat).postProcess
    (hstep W)

end ExplicitG

end StepLemmas

section LineSearchStep

private noncomputable def lineSearchPostKernel {d : ℕ}
    (searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ)
    (W gHat : Matrix (Fin d) (Fin d) ℝ) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (lineSearchKernel W gHat).map fun η ↦ W + η • searchDir W gHat

private lemma measurable_matrix_add {d : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ p.1 + p.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hij : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  simp only [Matrix.add_apply]; exact (hij.comp measurable_fst).add (hij.comp measurable_snd)

section LineSearchPublic

variable {Z : Type*} {n d : ℕ}
  (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)
  {searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ}

private lemma measurable_lineSearchPostKernel_uncurry
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat)) :
    Measurable (Function.uncurry (lineSearchPostKernel searchDir lineSearchKernel)) :=
  measurable_map_uncurry hls_meas (fun p ↦ hls_prob p.1 p.2)
    (measurable_matrix_add.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.smul (hdir.comp measurable_fst))))

private lemma isProbabilityMeasure_lineSearchPostKernel
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    (W gHat : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (lineSearchPostKernel searchDir lineSearchKernel W gHat) := by
  have _ := hls_prob W gHat
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const.add (continuous_id.smul continuous_const)).measurable.aemeasurable).mpr
    inferInstance

/-- One iteration of Algorithm 2 (`main.tex:361–366`) explicitly modeling `Private-LineSearch()`:
draws privatized gradient `gHat ← adaptiveGaussianNoisyGrad (g W) s σ D`, samples step size
`η ← lineSearchKernel W gHat`, and maps to `W + η • searchDir W gHat`. -/
noncomputable def adaptiveGaussianLineSearchStep
    (searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ)
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (adaptiveGaussianNoisyGrad (g W) s σ D).bind fun gHat ↦
    (lineSearchKernel W gHat).map fun η ↦ W + η • searchDir W gHat

lemma adaptiveGaussianLineSearchStep_def
    (searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ)
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    adaptiveGaussianLineSearchStep g searchDir lineSearchKernel s σ D W =
      (adaptiveGaussianNoisyGrad (g W) s σ D).bind fun gHat ↦
        (lineSearchKernel W gHat).map fun η ↦ W + η • searchDir W gHat := by rfl

lemma isProbabilityMeasure_adaptiveGaussianLineSearchStep
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (adaptiveGaussianLineSearchStep g searchDir lineSearchKernel s σ D W) :=
  isProbabilityMeasure_bind_uncurry (adaptiveGaussianNoisyGrad (g W) s σ D)
    ((measurable_lineSearchPostKernel_uncurry hdir hls_meas hls_prob).comp
      (measurable_const.prodMk measurable_id))
    (isProbabilityMeasure_lineSearchPostKernel hls_prob W)

theorem measurable_adaptiveGaussianLineSearchStep
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z))
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    (s σ : ℝ) (D : Fin n → Z) :
    Measurable (fun W ↦ adaptiveGaussianLineSearchStep g searchDir lineSearchKernel s σ D W) :=
  measurable_bind_uncurry (measurable_adaptiveGaussianNoisyGrad hg s σ D)
    (fun _ ↦ inferInstance) (measurable_lineSearchPostKernel_uncurry hdir hls_meas hls_prob)

/-- **Per-iteration `(ε_k, δ)`-DP of Algorithm 2 with `Private-LineSearch()` (`main.tex:361–366`)**
at iterate `W` (`[NeZero n]`, `0 < s`, `1 ≤ d`, `Δ₂ = d * s / n`). -/
theorem adaptiveGaussianLineSearchStep_isApproxDP [NeZero n]
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    {s ε₀ δ σ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hε : 0 < ε₀) (I k : ℕ)
    (hsat : SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ σ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (fun D : Fin n → Z ↦ adaptiveGaussianLineSearchStep g searchDir lineSearchKernel s σ D W)
      (algo2Schedule ε₀ I k) δ :=
  (adaptiveGaussianNoisyGrad_isApproxDP (n := n) (g W) hs hd hε I k hsat).bindKernel
    (fun _ ↦ inferInstance)
    ((measurable_lineSearchPostKernel_uncurry hdir hls_meas hls_prob).comp
      (measurable_const.prodMk measurable_id))
    (isProbabilityMeasure_lineSearchPostKernel hls_prob W)

/-- Pre-noise diagonal-zeroed iteration of Algorithm 2 with `Private-LineSearch()`:
draws a privatized diagonal-zeroed gradient `gHat`, samples a step size `η` from
`lineSearchKernel W gHat`, and maps to `W + η • searchDir W gHat`. -/
noncomputable def adaptiveGaussianZeroDiagLineSearchStep
    (searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ)
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (adaptiveGaussianZeroDiagNoisyGrad (g W) s σ D).bind fun gHat ↦
    (lineSearchKernel W gHat).map fun η ↦ W + η • searchDir W gHat

lemma adaptiveGaussianZeroDiagLineSearchStep_def
    (searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ)
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    adaptiveGaussianZeroDiagLineSearchStep g searchDir lineSearchKernel s σ D W =
      (adaptiveGaussianZeroDiagNoisyGrad (g W) s σ D).bind fun gHat ↦
        (lineSearchKernel W gHat).map fun η ↦ W + η • searchDir W gHat := by rfl

lemma isProbabilityMeasure_adaptiveGaussianZeroDiagLineSearchStep
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    (s σ : ℝ) (D : Fin n → Z) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure
      (adaptiveGaussianZeroDiagLineSearchStep g searchDir lineSearchKernel s σ D W) :=
  isProbabilityMeasure_bind_uncurry (adaptiveGaussianZeroDiagNoisyGrad (g W) s σ D)
    ((measurable_lineSearchPostKernel_uncurry hdir hls_meas hls_prob).comp
      (measurable_const.prodMk measurable_id))
    (isProbabilityMeasure_lineSearchPostKernel hls_prob W)

theorem measurable_adaptiveGaussianZeroDiagLineSearchStep
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z))
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    (s σ : ℝ) (D : Fin n → Z) :
    Measurable
      (fun W ↦ adaptiveGaussianZeroDiagLineSearchStep g searchDir lineSearchKernel s σ D W) :=
  measurable_bind_uncurry (measurable_adaptiveGaussianZeroDiagNoisyGrad hg s σ D)
    (fun _ ↦ inferInstance) (measurable_lineSearchPostKernel_uncurry hdir hls_meas hls_prob)

/-- Sharpened per-iteration `(ε_k, δ)`-DP of pre-noise diagonal-zeroed Algorithm 2 with
`Private-LineSearch()` at iterate `W` (`0 < s`, `2 ≤ d`), using reduced
sensitivity `Δ₂ = √(d (d - 1)) * s / n`. -/
theorem adaptiveGaussianZeroDiagLineSearchStep_isApproxDP
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    {s ε₀ δ σ : ℝ} (hs : 0 < s) (hd : 2 ≤ d) (hε : 0 < ε₀) (I k : ℕ)
    (hsat : SatisfiesAnalyticGaussian (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ σ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (fun D : Fin n → Z ↦
        adaptiveGaussianZeroDiagLineSearchStep g searchDir lineSearchKernel s σ D W)
      (algo2Schedule ε₀ I k) δ :=
  (adaptiveGaussianZeroDiagNoisyGrad_isApproxDP (n := n) (g W) hs hd hε I k hsat).bindKernel
    (fun _ ↦ inferInstance)
    ((measurable_lineSearchPostKernel_uncurry hdir hls_meas hls_prob).comp
      (measurable_const.prodMk measurable_id))
    (isProbabilityMeasure_lineSearchPostKernel hls_prob W)

end LineSearchPublic

end LineSearchStep

end AdaptiveGaussianStep

section AdaptiveMatrixComposition

private lemma measurable_finSnoc_prod {d m : ℕ} :
    Measurable (fun p : (Fin m → Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
      Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [show (fun p : (Fin m → Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
        Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) p.1 p.2 (Fin.last m)) = Prod.snd from by
      ext p i' j'; simp]; exact measurable_snd
  · rw [show (fun p : (Fin m → Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
        Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) p.1 p.2 j.castSucc) = fun p ↦ p.1 j from
      by ext p i' j'; simp]; exact (measurable_pi_apply j).comp measurable_fst

/-- Current iterate `W_m` extracted from the `m`-step prefix trajectory `traj`. -/
def currentIterate {d : ℕ} (W₀ : Matrix (Fin d) (Fin d) ℝ) {m : ℕ}
    (traj : Fin m → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match m, traj with | 0, _ => W₀ | m' + 1, traj => traj (Fin.last m')
lemma currentIterate_def {d : ℕ} (W₀ : Matrix (Fin d) (Fin d) ℝ) {m : ℕ}
    (traj : Fin m → Matrix (Fin d) (Fin d) ℝ) : currentIterate W₀ traj =
      match m, traj with | 0, _ => W₀ | m' + 1, traj => traj (Fin.last m') := by rfl

lemma measurable_currentIterate {d : ℕ} (W₀ : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    Measurable (currentIterate W₀ (m := m)) := by
  cases m with | zero => exact measurable_const | succ m' => exact measurable_pi_apply (Fin.last m')

section PrefixDefs

variable {Z : Type*} {n d : ℕ}
  (stepKer : ℕ → (Fin n → Z) → Matrix (Fin d) (Fin d) ℝ → Measure (Matrix (Fin d) (Fin d) ℝ))
  (W₀ : Matrix (Fin d) (Fin d) ℝ) (D : Fin n → Z)

/-- Generic `m`-step adaptive Markov trajectory distribution on `Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def adaptiveMatrixPrefix : (m : ℕ) → Measure (Fin m → Matrix (Fin d) (Fin d) ℝ)
  | 0 => Measure.dirac Fin.elim0
  | m + 1 => (adaptiveMatrixPrefix m).bind fun traj ↦
      (stepKer m D (currentIterate W₀ traj)).map
        (Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) traj)
lemma adaptiveMatrixPrefix_def (m : ℕ) : adaptiveMatrixPrefix stepKer W₀ D m =
    match m with
    | 0 => Measure.dirac Fin.elim0
    | m' + 1 => (adaptiveMatrixPrefix stepKer W₀ D m').bind fun traj ↦
        (stepKer m' D (currentIterate W₀ traj)).map
          (Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) traj) := by cases m <;> rfl
@[simp] lemma adaptiveMatrixPrefix_zero :
    adaptiveMatrixPrefix stepKer W₀ D 0 = Measure.dirac Fin.elim0 := by rfl
lemma adaptiveMatrixPrefix_succ (m : ℕ) : adaptiveMatrixPrefix stepKer W₀ D (m + 1) =
    (adaptiveMatrixPrefix stepKer W₀ D m).bind fun traj ↦
      (stepKer m D (currentIterate W₀ traj)).map
        (Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) traj) := by rfl

end PrefixDefs

section PrefixLemmas

variable {Z : Type*} {n d : ℕ}
  {stepKer : ℕ → (Fin n → Z) → Matrix (Fin d) (Fin d) ℝ → Measure (Matrix (Fin d) (Fin d) ℝ)}

private lemma measurable_snoc_stepKer (W₀ : Matrix (Fin d) (Fin d) ℝ) (D : Fin n → Z) (m : ℕ)
    (hm : Measurable (stepKer m D)) (hp : ∀ W, IsProbabilityMeasure (stepKer m D W)) :
    Measurable (fun traj : Fin m → Matrix (Fin d) (Fin d) ℝ ↦
      (stepKer m D (currentIterate W₀ traj)).map
        (Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) traj)) := by
  have hpair := measurable_map_uncurry (hm.comp (measurable_currentIterate W₀ m))
    (fun traj ↦ hp (currentIterate W₀ traj)) (measurable_fst.prodMk measurable_snd)
  rw [show (fun traj : Fin m → Matrix (Fin d) (Fin d) ℝ ↦ (stepKer m D (currentIterate W₀ traj)).map
        (Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) traj)) =
      fun traj ↦ ((stepKer m D (currentIterate W₀ traj)).map (Prod.mk traj)).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) p.1 p.2) from by
    ext traj; rw [Measure.map_map measurable_finSnoc_prod measurable_prodMk_left]; rfl]
  exact (Measure.measurable_map _ measurable_finSnoc_prod).comp hpair

lemma isProbabilityMeasure_adaptiveMatrixPrefix (W₀ : Matrix (Fin d) (Fin d) ℝ) (D : Fin n → Z) :
    ∀ (m : ℕ), (∀ k < m, Measurable (stepKer k D)) →
      (∀ k < m, ∀ W, IsProbabilityMeasure (stepKer k D W)) →
      IsProbabilityMeasure (adaptiveMatrixPrefix stepKer W₀ D m)
  | 0, _, _ => by rw [adaptiveMatrixPrefix_zero]; infer_instance
  | m + 1, hker_meas, hker_prob => by
    have _ := isProbabilityMeasure_adaptiveMatrixPrefix W₀ D m
      (fun k hk ↦ hker_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hker_prob k (Nat.lt_succ_of_lt hk))
    rw [adaptiveMatrixPrefix_succ]
    refine isProbabilityMeasure_bind (measurable_snoc_stepKer W₀ D m
      (hker_meas m (Nat.lt_succ_self m)) (hker_prob m (Nat.lt_succ_self m))).aemeasurable
      (ae_of_all _ fun traj ↦ ?_)
    have _ := hker_prob m (Nat.lt_succ_self m) (currentIterate W₀ traj)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_finSnoc_prod.comp
      (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance

theorem adaptiveMatrixPrefix_isApproxDP {I : ℕ}
    (hker_meas : ∀ k < I, ∀ D : Fin n → Z, Measurable (stepKer k D))
    (hker_prob : ∀ k < I, ∀ (D : Fin n → Z) W, IsProbabilityMeasure (stepKer k D W))
    (ε : ℕ → ℝ) {δ : ℝ}
    (hker_dp : ∀ k < I, ∀ W, IsApproxDPMechanism (fun D : Fin n → Z ↦ stepKer k D W) (ε k) δ)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ m ≤ I, IsApproxDPMechanism (fun D : Fin n → Z ↦ adaptiveMatrixPrefix stepKer W₀ D m)
      (∑ k ∈ Finset.range m, ε k) ((m : ℝ) * δ)
  | 0, _ => by
    rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]; intro D D' _
    simp only [adaptiveMatrixPrefix_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      zero_mul]; exact isApproxIndistinguishable_zero_zero_refl (Measure.dirac Fin.elim0)
  | m + 1, hm => by
    have hm_le : m ≤ I := Nat.le_of_succ_le hm; have hm_lt : m < I := Nat.lt_of_succ_le hm
    have ih := adaptiveMatrixPrefix_isApproxDP hker_meas hker_prob ε hker_dp W₀ m hm_le
    have hstep_dp : ∀ traj : Fin m → Matrix (Fin d) (Fin d) ℝ, IsDifferentiallyPrivate
        (fun D : Fin n → Z ↦ stepKer m D (currentIterate W₀ traj)) (ε m) δ :=
      fun traj ↦ (isApproxDPMechanism_iff _ _ _).mp (hker_dp m hm_lt (currentIterate W₀ traj))
    have hbind : IsDifferentiallyPrivate (fun D : Fin n → Z ↦
          (adaptiveMatrixPrefix stepKer W₀ D m).bind fun traj ↦
            (stepKer m D (currentIterate W₀ traj)).map (Prod.mk traj))
        (∑ k ∈ Finset.range m, ε k + ε m) ((m : ℝ) * δ + δ) :=
      IsDifferentiallyPrivate.bindProd_of_isProbabilityMeasure
        (fun D ↦ isProbabilityMeasure_adaptiveMatrixPrefix W₀ D m
          (fun k hk ↦ hker_meas k (lt_of_lt_of_le hk hm_le) D)
          (fun k hk ↦ hker_prob k (lt_of_lt_of_le hk hm_le) D))
        (fun D ↦ ((hker_meas m hm_lt D).comp (measurable_currentIterate W₀ m)).aemeasurable)
        (fun D traj ↦ hker_prob m hm_lt D (currentIterate W₀ traj))
        ((isApproxDPMechanism_iff _ _ _).mp ih) hstep_dp
    have hmap := hbind.map (measurable_finSnoc_prod (d := d) (m := m))
    have heq_mech : (fun D : Fin n → Z ↦ ((adaptiveMatrixPrefix stepKer W₀ D m).bind fun traj ↦
            (stepKer m D (currentIterate W₀ traj)).map (Prod.mk traj)).map
            (fun p ↦ Fin.snoc (α := fun _ ↦ Matrix (Fin d) (Fin d) ℝ) p.1 p.2)) =
        fun D : Fin n → Z ↦ adaptiveMatrixPrefix stepKer W₀ D (m + 1) := by
      refine funext fun D ↦ ?_; rw [adaptiveMatrixPrefix_succ]
      have hae : AEMeasurable (fun traj : Fin m → Matrix (Fin d) (Fin d) ℝ ↦
            (stepKer m D (currentIterate W₀ traj)).map (Prod.mk traj))
          (adaptiveMatrixPrefix stepKer W₀ D m) :=
        (measurable_map_uncurry ((hker_meas m hm_lt D).comp (measurable_currentIterate W₀ m))
          (fun traj ↦ hker_prob m hm_lt D (currentIterate W₀ traj))
          (measurable_fst.prodMk measurable_snd)).aemeasurable
      rw [Measure.map_bind hae measurable_finSnoc_prod.aemeasurable]
      refine Measure.bind_congr_right (ae_of_all _ fun traj ↦ ?_); dsimp only
      rw [Measure.map_map measurable_finSnoc_prod measurable_prodMk_left]; rfl
    rw [heq_mech] at hmap
    rw [isApproxDPMechanism_iff, Finset.sum_range_succ,
      show ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ by push_cast; ring]; exact hmap

end PrefixLemmas

end AdaptiveMatrixComposition

section AdaptivePrivMinimizeComposition

private lemma measurable_step_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β → γ} (hf : Measurable (Function.uncurry f)) (a : α) :
    Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)

section TrajectoryDefs

variable {Z : Type*} {n d : ℕ}
  (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)
  (stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
  (searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
  (lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ)
  (s : ℝ) (σ : ℕ → ℝ) (W₀ : Matrix (Fin d) (Fin d) ℝ)

/-- Joint distribution of `(W_1, ..., W_m)` produced by Algorithm 2 (`main.tex:350–374`). -/
noncomputable def adaptivePrivMinimizePrefix (D : Fin n → Z) (m : ℕ) :
    Measure (Fin m → Matrix (Fin d) (Fin d) ℝ) :=
  adaptiveMatrixPrefix (fun k ↦ adaptiveGaussianStep g stepUpdate s (σ k)) W₀ D m
lemma adaptivePrivMinimizePrefix_def (D : Fin n → Z) (m : ℕ) :
    adaptivePrivMinimizePrefix g stepUpdate s σ W₀ D m =
      adaptiveMatrixPrefix (fun k ↦ adaptiveGaussianStep g stepUpdate s (σ k)) W₀ D m := by rfl

/-- **Algorithm 2 (`Adaptive Priv-Minimize`) `I`-step trajectory mechanism**. -/
noncomputable def adaptivePrivMinimizeTrajectory (I : ℕ) (D : Fin n → Z) :
    Measure (Fin I → Matrix (Fin d) (Fin d) ℝ) :=
  adaptivePrivMinimizePrefix g stepUpdate s σ W₀ D I
lemma adaptivePrivMinimizeTrajectory_def (I : ℕ) (D : Fin n → Z) :
    adaptivePrivMinimizeTrajectory g stepUpdate s σ W₀ I D =
      adaptivePrivMinimizePrefix g stepUpdate s σ W₀ D I := by rfl

/-- **Algorithm 2 (`Adaptive Priv-Minimize`) output mechanism (`main.tex:372`)** for `W_I`
(`2 ≤ I`). -/
noncomputable def adaptivePrivMinimizeFinal {I : ℕ} (hI : 2 ≤ I) (D : Fin n → Z) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (adaptivePrivMinimizeTrajectory g stepUpdate s σ W₀ I D).map
    (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩)
lemma adaptivePrivMinimizeFinal_def {I : ℕ} (hI : 2 ≤ I) (D : Fin n → Z) :
    adaptivePrivMinimizeFinal g stepUpdate s σ W₀ hI D =
      (adaptivePrivMinimizeTrajectory g stepUpdate s σ W₀ I D).map
        (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩) := by rfl

/-- **Pre-noise diagonal-zeroed Algorithm 2 `I`-step trajectory mechanism** (`main.tex:216`). -/
noncomputable def adaptivePrivMinimizeZeroDiagTrajectory (I : ℕ) (D : Fin n → Z) :
    Measure (Fin I → Matrix (Fin d) (Fin d) ℝ) :=
  adaptiveMatrixPrefix (fun k ↦ adaptiveGaussianZeroDiagStep g stepUpdate s (σ k)) W₀ D I
lemma adaptivePrivMinimizeZeroDiagTrajectory_def (I : ℕ) (D : Fin n → Z) :
    adaptivePrivMinimizeZeroDiagTrajectory g stepUpdate s σ W₀ I D =
      adaptiveMatrixPrefix (fun k ↦ adaptiveGaussianZeroDiagStep g stepUpdate s (σ k))
        W₀ D I := by rfl

/-- **Pre-noise diagonal-zeroed Algorithm 2 output mechanism (`main.tex:216, 372`)** for `W_I`
(`2 ≤ I`). -/
noncomputable def adaptivePrivMinimizeZeroDiagFinal {I : ℕ} (hI : 2 ≤ I) (D : Fin n → Z) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (adaptivePrivMinimizeZeroDiagTrajectory g stepUpdate s σ W₀ I D).map
    (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩)
lemma adaptivePrivMinimizeZeroDiagFinal_def {I : ℕ} (hI : 2 ≤ I) (D : Fin n → Z) :
    adaptivePrivMinimizeZeroDiagFinal g stepUpdate s σ W₀ hI D =
      (adaptivePrivMinimizeZeroDiagTrajectory g stepUpdate s σ W₀ I D).map
        (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩) := by rfl

/-- **Algorithm 2 (`Adaptive Priv-Minimize`) `I`-step trajectory mechanism with
`Private-LineSearch()`** (`main.tex:361–366`). -/
noncomputable def adaptivePrivMinimizeLineSearchTrajectory (I : ℕ) (D : Fin n → Z) :
    Measure (Fin I → Matrix (Fin d) (Fin d) ℝ) :=
  adaptiveMatrixPrefix
    (fun k ↦ adaptiveGaussianLineSearchStep g searchDir lineSearchKernel s (σ k)) W₀ D I
lemma adaptivePrivMinimizeLineSearchTrajectory_def (I : ℕ) (D : Fin n → Z) :
    adaptivePrivMinimizeLineSearchTrajectory g searchDir lineSearchKernel s σ W₀ I D =
      adaptiveMatrixPrefix
        (fun k ↦ adaptiveGaussianLineSearchStep g searchDir lineSearchKernel s (σ k))
        W₀ D I := by rfl

/-- **Algorithm 2 (`Adaptive Priv-Minimize`) output mechanism with `Private-LineSearch()`
(`main.tex:361–372`)** for `W_I` (`2 ≤ I`). -/
noncomputable def adaptivePrivMinimizeLineSearchFinal {I : ℕ} (hI : 2 ≤ I) (D : Fin n → Z) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (adaptivePrivMinimizeLineSearchTrajectory g searchDir lineSearchKernel s σ W₀ I D).map
    (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩)
lemma adaptivePrivMinimizeLineSearchFinal_def {I : ℕ} (hI : 2 ≤ I) (D : Fin n → Z) :
    adaptivePrivMinimizeLineSearchFinal g searchDir lineSearchKernel s σ W₀ hI D =
      (adaptivePrivMinimizeLineSearchTrajectory g searchDir lineSearchKernel s σ W₀ I D).map
        (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩) := by rfl

/-- Pre-noise diagonal-zeroed `I`-step trajectory mechanism with `Private-LineSearch()`. -/
noncomputable def adaptivePrivMinimizeZeroDiagLineSearchTrajectory (I : ℕ) (D : Fin n → Z) :
    Measure (Fin I → Matrix (Fin d) (Fin d) ℝ) :=
  adaptiveMatrixPrefix
    (fun k ↦ adaptiveGaussianZeroDiagLineSearchStep g searchDir lineSearchKernel s (σ k)) W₀ D I
lemma adaptivePrivMinimizeZeroDiagLineSearchTrajectory_def (I : ℕ) (D : Fin n → Z) :
    adaptivePrivMinimizeZeroDiagLineSearchTrajectory g searchDir lineSearchKernel s σ W₀ I D =
      adaptiveMatrixPrefix
        (fun k ↦ adaptiveGaussianZeroDiagLineSearchStep g searchDir lineSearchKernel s (σ k))
        W₀ D I := by rfl

/-- Pre-noise diagonal-zeroed output mechanism with `Private-LineSearch()` for `W_I` (`2 ≤ I`). -/
noncomputable def adaptivePrivMinimizeZeroDiagLineSearchFinal {I : ℕ} (hI : 2 ≤ I)
    (D : Fin n → Z) : Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (adaptivePrivMinimizeZeroDiagLineSearchTrajectory g searchDir lineSearchKernel s σ W₀ I D).map
    (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩)
lemma adaptivePrivMinimizeZeroDiagLineSearchFinal_def {I : ℕ} (hI : 2 ≤ I) (D : Fin n → Z) :
    adaptivePrivMinimizeZeroDiagLineSearchFinal g searchDir lineSearchKernel s σ W₀ hI D =
      (adaptivePrivMinimizeZeroDiagLineSearchTrajectory g searchDir lineSearchKernel s σ W₀ I D).map
        (fun traj ↦ traj ⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩) := by rfl

end TrajectoryDefs

lemma isProbabilityMeasure_adaptivePrivMinimizePrefix {Z : Type*} {n d : ℕ}
    {g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ z, Measurable (fun W ↦ g W z))
    {stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hstep : Measurable (Function.uncurry stepUpdate)) (s : ℝ) (σ : ℕ → ℝ)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) (D : Fin n → Z) (m : ℕ) :
    IsProbabilityMeasure (adaptivePrivMinimizePrefix g stepUpdate s σ W₀ D m) :=
  isProbabilityMeasure_adaptiveMatrixPrefix W₀ D m
    (fun k _ ↦ measurable_adaptiveGaussianStep hg hstep s (σ k) D)
    (fun k _ W ↦ isProbabilityMeasure_adaptiveGaussianStep g
      (measurable_step_apply hstep) s (σ k) D W)

section PrivacyTheorems

variable {Z : Type*} {n d I : ℕ}
  (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)
  (hg : ∀ z, Measurable (fun W ↦ g W z))
  {stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  (hstep : Measurable (Function.uncurry stepUpdate))
  {s ε₀ δ : ℝ} {σ : ℕ → ℝ} (hs : 0 < s) (hε : 0 < ε₀)

include hg hstep hs hε

theorem adaptivePrivMinimizePrefix_isApproxDP [NeZero n] (hd : 1 ≤ d)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ (σ k)) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ m ≤ I, IsApproxDPMechanism
      (fun D : Fin n → Z ↦ adaptivePrivMinimizePrefix g stepUpdate s σ W₀ D m)
      (∑ k ∈ Finset.range m, algo2Schedule ε₀ I k) ((m : ℝ) * δ) :=
  adaptiveMatrixPrefix_isApproxDP (fun k _ D ↦ measurable_adaptiveGaussianStep hg hstep s (σ k) D)
    (fun k _ D W ↦ isProbabilityMeasure_adaptiveGaussianStep g
      (measurable_step_apply hstep) s (σ k) D W)
    (algo2Schedule ε₀ I) (fun k hk W ↦ adaptiveGaussianStep_isApproxDP (n := n) g
      (measurable_step_apply hstep) hs hd hε I k (hsat k hk) W) W₀

/-- **Cumulative `(∑_{k=0}^{I-1} ε_k, I δ)`-DP of Algorithm 2 (`main.tex:350–374`)**
(`[NeZero n]`, `0 < s`, `1 ≤ d`). -/
theorem adaptivePrivMinimize_cumulative_privacy [NeZero n] (hd : 1 ≤ d)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ (σ k)) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism (adaptivePrivMinimizeTrajectory (n := n) g stepUpdate s σ W₀ I)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  adaptivePrivMinimizePrefix_isApproxDP g hg hstep hs hε hd hsat W₀ I le_rfl

/-- **Output Differential Privacy of Algorithm 2 (`main.tex:372`)** for `W_I`
(`[NeZero n]`, `0 < s`, `1 ≤ d`, `2 ≤ I`). -/
theorem adaptivePrivMinimizeFinal_isApproxDP [NeZero n] (hd : 1 ≤ d) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ (σ k)) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism (adaptivePrivMinimizeFinal (n := n) g stepUpdate s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  (adaptivePrivMinimize_cumulative_privacy g hg hstep hs hε hd hsat W₀).postProcess
    (measurable_pi_apply (⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩ : Fin I))

/-- **Closed-form cumulative `(ε_Total, I δ)`-DP of Algorithm 2 (`[NeZero n]`, `0 < s`, `1 ≤ d`,
`2 ≤ I`, `ε₀ ≠ 1`)** for `W_I`. -/
theorem adaptivePrivMinimizeFinal_closedForm_isApproxDP [NeZero n] (hd : 1 ≤ d) (hI : 2 ≤ I)
    (hne : ε₀ ≠ 1) (hsat : ∀ k < I, SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ (σ k)) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism (adaptivePrivMinimizeFinal (n := n) g stepUpdate s σ W₀ hI)
      (ε₀ * (ε₀ ^ ((I : ℝ) / ((I : ℝ) - 1)) - 1) / (ε₀ ^ ((1 : ℝ) / ((I : ℝ) - 1)) - 1))
      ((I : ℝ) * δ) := by
  rw [← algo2_total_budget hε hne hI]
  exact adaptivePrivMinimizeFinal_isApproxDP g hg hstep hs hε hd hI hsat W₀

/-- **Sharpened output DP of pre-noise diagonal-zeroed Algorithm 2 (`main.tex:216, 372`)**:
for `0 < s`, `2 ≤ d`, and `2 ≤ I`, releasing `W_I` under sensitivity
`Δ₂ = √(d (d - 1)) * s / n` is `(∑ k ∈ Finset.range I, algo2Schedule ε₀ I k, I * δ)`-DP. -/
theorem adaptivePrivMinimizeZeroDiagFinal_isApproxDP (hd : 2 ≤ d) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian
      (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ (σ k))
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism (adaptivePrivMinimizeZeroDiagFinal (n := n) g stepUpdate s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  (adaptiveMatrixPrefix_isApproxDP
    (fun k _ D ↦ measurable_adaptiveGaussianZeroDiagStep hg hstep s (σ k) D)
    (fun k _ D W ↦ isProbabilityMeasure_adaptiveGaussianZeroDiagStep g
      (measurable_step_apply hstep) s (σ k) D W)
    (algo2Schedule ε₀ I) (fun k hk W ↦ adaptiveGaussianZeroDiagStep_isApproxDP (n := n) g
      (measurable_step_apply hstep) hs hd hε I k (hsat k hk) W)
    W₀ I le_rfl).postProcess
    (measurable_pi_apply (⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩ : Fin I))

end PrivacyTheorems

section LineSearchComposition

/-- **Output Differential Privacy of Algorithm 2 with `Private-LineSearch()` (`main.tex:361–372`)**
for `W_I` (`[NeZero n]`, `0 < s`, `1 ≤ d`, `2 ≤ I`). -/
theorem adaptivePrivMinimizeLineSearchFinal_isApproxDP {Z : Type*} {n d I : ℕ} [NeZero n]
    (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)
    (hg : ∀ z, Measurable (fun W ↦ g W z))
    {searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ}
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    {s ε₀ δ : ℝ} {σ : ℕ → ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hε : 0 < ε₀) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ (σ k)) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (adaptivePrivMinimizeLineSearchFinal (n := n) g searchDir lineSearchKernel s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  (adaptiveMatrixPrefix_isApproxDP
    (fun k _ D ↦ measurable_adaptiveGaussianLineSearchStep hg hdir hls_meas hls_prob s (σ k) D)
    (fun k _ D W ↦
      isProbabilityMeasure_adaptiveGaussianLineSearchStep g hdir hls_meas hls_prob s (σ k) D W)
    (algo2Schedule ε₀ I) (fun k hk W ↦ adaptiveGaussianLineSearchStep_isApproxDP (n := n) g
      hdir hls_meas hls_prob hs hd hε I k (hsat k hk) W)
    W₀ I le_rfl).postProcess
    (measurable_pi_apply (⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩ : Fin I))

/-- Sharpened trajectory differential privacy of pre-noise diagonal-zeroed Algorithm 2 with
`Private-LineSearch()` under reduced sensitivity `Δ₂ = √(d (d - 1)) * s / n`
(`0 < s`, `2 ≤ d`). -/
theorem adaptivePrivMinimizeZeroDiagLineSearchTrajectory_isApproxDP
    {Z : Type*} {n d I : ℕ}
    (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)
    (hg : ∀ z, Measurable (fun W ↦ g W z))
    {searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ}
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    {s ε₀ δ : ℝ} {σ : ℕ → ℝ} (hs : 0 < s) (hd : 2 ≤ d) (hε : 0 < ε₀)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian
      (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ (σ k))
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (adaptivePrivMinimizeZeroDiagLineSearchTrajectory (n := n)
        g searchDir lineSearchKernel s σ W₀ I)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  adaptiveMatrixPrefix_isApproxDP
    (fun k _ D ↦
      measurable_adaptiveGaussianZeroDiagLineSearchStep hg hdir hls_meas hls_prob s (σ k) D)
    (fun k _ D W ↦
      isProbabilityMeasure_adaptiveGaussianZeroDiagLineSearchStep g
        hdir hls_meas hls_prob s (σ k) D W)
    (algo2Schedule ε₀ I)
    (fun k hk W ↦ adaptiveGaussianZeroDiagLineSearchStep_isApproxDP (n := n) g
      hdir hls_meas hls_prob hs hd hε I k (hsat k hk) W)
    W₀ I le_rfl

/-- Sharpened output differential privacy of pre-noise diagonal-zeroed Algorithm 2 with
`Private-LineSearch()` for `W_I` under reduced sensitivity `Δ₂ = √(d (d - 1)) * s / n`
(`0 < s`, `2 ≤ d`, `2 ≤ I`). -/
theorem adaptivePrivMinimizeZeroDiagLineSearchFinal_isApproxDP
    {Z : Type*} {n d I : ℕ}
    (g : Matrix (Fin d) (Fin d) ℝ → Z → Matrix (Fin d) (Fin d) ℝ)
    (hg : ∀ z, Measurable (fun W ↦ g W z))
    {searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ}
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    {s ε₀ δ : ℝ} {σ : ℕ → ℝ} (hs : 0 < s) (hd : 2 ≤ d) (hε : 0 < ε₀) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian
      (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ (σ k))
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (adaptivePrivMinimizeZeroDiagLineSearchFinal (n := n)
        g searchDir lineSearchKernel s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  (adaptivePrivMinimizeZeroDiagLineSearchTrajectory_isApproxDP g hg hdir hls_meas hls_prob
    hs hd hε hsat W₀).postProcess
    (measurable_pi_apply (⟨I - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hI) zero_lt_one⟩ : Fin I))

end LineSearchComposition

section NotearsInstantiation

variable {n d I : ℕ} (rho alpha : ℝ)
  {stepUpdate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {searchDir : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {lineSearchKernel : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Measure ℝ}
  {s ε₀ δ : ℝ} {σ : ℕ → ℝ} (hs : 0 < s) (hε : 0 < ε₀)

include hs hε

/-- **End-to-end NOTEARS privacy of Algorithm 2 (`main.tex:322–374`)** on `notearsSampleGrad`
(`[NeZero n]`, `0 < s`, `1 ≤ d`, `2 ≤ I`). -/
theorem adaptivePrivMinimizeFinal_notears [NeZero n]
    (hstep : Measurable (Function.uncurry stepUpdate))
    (hd : 1 ≤ d) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ (σ k)) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (adaptivePrivMinimizeFinal (n := n) (notearsSampleGrad rho alpha) stepUpdate s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  adaptivePrivMinimizeFinal_isApproxDP (notearsSampleGrad rho alpha)
    (measurable_notearsSampleGrad rho alpha) hstep hs hε hd hI hsat W₀

/-- **Sharpened end-to-end NOTEARS privacy of Algorithm 2 (`main.tex:216, 322–374`)** with
`0 < s`, `2 ≤ d`, `2 ≤ I`, and reduced sensitivity `Δ₂ = √(d (d - 1)) * s / n`. -/
theorem adaptivePrivMinimizeZeroDiagFinal_notears
    (hstep : Measurable (Function.uncurry stepUpdate)) (hd : 2 ≤ d) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian
      (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ (σ k))
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (adaptivePrivMinimizeZeroDiagFinal (n := n) (notearsSampleGrad rho alpha)
        stepUpdate s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  adaptivePrivMinimizeZeroDiagFinal_isApproxDP (notearsSampleGrad rho alpha)
    (measurable_notearsSampleGrad rho alpha) hstep hs hε hd hI hsat W₀

/-- **End-to-end NOTEARS privacy of Algorithm 2 with `Private-LineSearch()` (`main.tex:322–374`)**
on `notearsSampleGrad` (`[NeZero n]`, `0 < s`, `1 ≤ d`, `2 ≤ I`). -/
theorem adaptivePrivMinimizeLineSearchFinal_notears [NeZero n]
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    (hd : 1 ≤ d) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian ((d : ℝ) * s / (n : ℝ))
      (algo2Schedule ε₀ I k) δ (σ k)) (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (adaptivePrivMinimizeLineSearchFinal (n := n) (notearsSampleGrad rho alpha)
        searchDir lineSearchKernel s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  adaptivePrivMinimizeLineSearchFinal_isApproxDP (notearsSampleGrad rho alpha)
    (measurable_notearsSampleGrad rho alpha) hdir hls_meas hls_prob hs hd hε hI hsat W₀

/-- Sharpened end-to-end NOTEARS privacy of pre-noise diagonal-zeroed Algorithm 2 with
`Private-LineSearch()` on `notearsSampleGrad` (`0 < s`, `2 ≤ d`, `2 ≤ I`)
under reduced sensitivity `Δ₂ = √(d (d - 1)) * s / n`. -/
theorem adaptivePrivMinimizeZeroDiagLineSearchFinal_notears
    (hdir : Measurable (Function.uncurry searchDir))
    (hls_meas : Measurable (Function.uncurry lineSearchKernel))
    (hls_prob : ∀ W gHat, IsProbabilityMeasure (lineSearchKernel W gHat))
    (hd : 2 ≤ d) (hI : 2 ≤ I)
    (hsat : ∀ k < I, SatisfiesAnalyticGaussian
      (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * s / (n : ℝ)) (algo2Schedule ε₀ I k) δ (σ k))
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsApproxDPMechanism
      (adaptivePrivMinimizeZeroDiagLineSearchFinal (n := n) (notearsSampleGrad rho alpha)
        searchDir lineSearchKernel s σ W₀ hI)
      (∑ k ∈ Finset.range I, algo2Schedule ε₀ I k) ((I : ℝ) * δ) :=
  adaptivePrivMinimizeZeroDiagLineSearchFinal_isApproxDP (notearsSampleGrad rho alpha)
    (measurable_notearsSampleGrad rho alpha) hdir hls_meas hls_prob hs hd hε hI hsat W₀

end NotearsInstantiation

section NonVacuityWitness

/-- Non-degenerate joint-hypothesis non-vacuity witness for `adaptivePrivMinimizeFinal_notears`
and `adaptivePrivMinimizeZeroDiagFinal_notears` at `d = 2`, `n = 2`, `I = 2`, `ε₀ = 2`, `s = 1`,
`δ = 1 / 4`, `W₀ = 0`, and gradient step `W ↦ W - (1 / 10) • gHat`: there exists a noise schedule
`σ : ℕ → ℝ` simultaneously satisfying all hypotheses and both end-to-end NOTEARS privacy
guarantees for every `rho alpha : ℝ`. -/
theorem exists_adaptivePrivMinimize_notears_witness :
    let stepUpdate : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ →
        Matrix (Fin 2) (Fin 2) ℝ := fun W gHat ↦ W - (1 / 10 : ℝ) • gHat
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    ∃ σ : ℕ → ℝ,
      Measurable (Function.uncurry stepUpdate) ∧
      (∀ k < 2, SatisfiesAnalyticGaussian (((2 : ℕ) : ℝ) * (1 : ℝ) / ((2 : ℕ) : ℝ))
        (algo2Schedule 2 2 k) (1 / 4 : ℝ) (σ k)) ∧
      (∀ k < 2, SatisfiesAnalyticGaussian
        (Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) * (1 : ℝ) / ((2 : ℕ) : ℝ))
        (algo2Schedule 2 2 k) (1 / 4 : ℝ) (σ k)) ∧
      (∀ rho alpha : ℝ,
        IsApproxDPMechanism
          (adaptivePrivMinimizeFinal (n := 2) (notearsSampleGrad rho alpha)
            stepUpdate 1 σ W₀ le_rfl)
          (∑ k ∈ Finset.range 2, algo2Schedule 2 2 k) (((2 : ℕ) : ℝ) * (1 / 4 : ℝ))) ∧
      (∀ rho alpha : ℝ,
        IsApproxDPMechanism
          (adaptivePrivMinimizeZeroDiagFinal (n := 2) (notearsSampleGrad rho alpha)
            stepUpdate 1 σ W₀ le_rfl)
          (∑ k ∈ Finset.range 2, algo2Schedule 2 2 k) (((2 : ℕ) : ℝ) * (1 / 4 : ℝ))) := by
  intro stepUpdate W₀
  have hstep : Measurable (Function.uncurry stepUpdate) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have hij : Measurable (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact (hij.comp measurable_fst).sub ((hij.comp measurable_snd).const_mul (1 / 10 : ℝ))
  have hΔ_pos : 0 < (((2 : ℕ) : ℝ) * (1 : ℝ) / ((2 : ℕ) : ℝ)) := by norm_num
  have hδ_pos : (0 : ℝ) < 1 / 4 := by norm_num
  choose σ hσ using fun k : ℕ ↦
    exists_satisfiesAnalyticGaussian hΔ_pos
      (algo2Schedule_pos (ε₀ := 2) (by norm_num) 2 k).le hδ_pos
  have hsat : ∀ k < 2, SatisfiesAnalyticGaussian (((2 : ℕ) : ℝ) * (1 : ℝ) / ((2 : ℕ) : ℝ))
      (algo2Schedule 2 2 k) (1 / 4 : ℝ) (σ k) := fun k _ ↦ hσ k
  have hΔ_zd_pos : 0 < Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) * (1 : ℝ) /
      ((2 : ℕ) : ℝ) := by
    have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) := by norm_num
    positivity
  have hΔ_lt : Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) * (1 : ℝ) / ((2 : ℕ) : ℝ) <
      (((2 : ℕ) : ℝ) * (1 : ℝ) / ((2 : ℕ) : ℝ)) := by
    have hsq : Real.sqrt (2 : ℝ) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    norm_num
    linarith
  have hsat_zd : ∀ k < 2, SatisfiesAnalyticGaussian
      (Real.sqrt (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) * (1 : ℝ) / ((2 : ℕ) : ℝ))
      (algo2Schedule 2 2 k) (1 / 4 : ℝ) (σ k) := by
    intro k _
    rcases (satisfiesAnalyticGaussian_iff _ _ _ _).mp (hσ k) with ⟨hσ_pos, hΔ, hlhs⟩
    refine (satisfiesAnalyticGaussian_iff _ _ _ _).mpr ⟨hσ_pos, hΔ_zd_pos, ?_⟩
    exact (strictMonoOn_analyticGaussianLHS hσ_pos hΔ_zd_pos hΔ hΔ_lt).le.trans hlhs
  refine ⟨σ, hstep, hsat, hsat_zd, ?_, ?_⟩
  · intro rho alpha
    exact adaptivePrivMinimizeFinal_notears (n := 2) rho alpha (by norm_num) (by norm_num)
      hstep (by norm_num) le_rfl hsat W₀
  · intro rho alpha
    exact adaptivePrivMinimizeZeroDiagFinal_notears (n := 2) rho alpha (by norm_num) (by norm_num)
      hstep le_rfl le_rfl hsat_zd W₀

end NonVacuityWitness

end AdaptivePrivMinimizeComposition

end

end Papers.arxiv_2409_19060
