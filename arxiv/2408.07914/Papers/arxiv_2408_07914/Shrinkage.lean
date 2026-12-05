module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2408_07914.GaussianModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Instances.Matrix

/-!
# Almost-Sure SLLN Gram Scaling, Estimator Shrinkage, and Normalized-Noise Ridge Limits

This module formalizes in Lean under standard Lean axioms the almost-sure asymptotic results for
growing noise predictors (Sequence I, $d \to \infty$) and growing zero-response noise observations
(Sequence II, $n \to \infty$) in Sections 3.1 and 3.5 of Insha Ullah and A. H. Welsh, *On the
effect of noise on fitting linear regression models* (`arXiv:2408.07914v1`, `JASA-v3.tex`):

1. **Strong Law of Large Numbers for infinite Gaussian streams
   (`ae_tendsto_smul_gram_infinitePi`)**:
   for an independent sequence $\xi_0, \xi_1, \dots \sim N_p(\mathbf{0}, \mathbf{I}_p)$ under
   `Measure.infinitePi`, the normalized sample Gram matrix
   $m^{-1} \sum_{r < m} \xi_r \xi_r^T$ converges almost surely to $\mathbf{I}_p$ as $m \to \infty$.
2. **Sequence I almost-sure Gram scaling and estimator shrinkage (`ae_tendsto_gram_seq1`,
   `ae_isBigO_gram_seq1`, `ae_shrinkage_estimatorSeq1`)**: almost surely as $d \to \infty$,
   $d^{-1} (\mathbf{X} \mathbf{X}^T + \mathbf{Z} \mathbf{Z}^T) \to \mathbf{I}_{n_0}$,
   $\mathbf{X} \mathbf{X}^T + \mathbf{Z} \mathbf{Z}^T = O(d)$,
   $\lVert \hat{\boldsymbol{\beta}}^{(d)}_{d_0} \rVert = O(d^{-1} d_0^{1/2})$,
   $\lVert \hat{\boldsymbol{\beta}}^{(d)}_{-d_0} \rVert = O(d^{-1} (d - d_0)^{1/2})$,
   $\hat{\boldsymbol{\beta}}^{(d)}_{d_0} \to \mathbf{0}$, and
   $\lVert \hat{\boldsymbol{\beta}}^{(d)} \rVert \to 0$.
3. **Sequence II almost-sure Gram scaling and estimator shrinkage (`ae_tendsto_gram_seq2`,
   `ae_isBigO_gram_seq2`, `ae_shrinkage_estimatorSeq2`)**: almost surely as $n \to \infty$,
   $n^{-1} (\mathbf{X}^T \mathbf{X} + \mathbf{W}^T \mathbf{W}) \to \mathbf{I}_{d_0}$,
   $\mathbf{X}^T \mathbf{X} + \mathbf{W}^T \mathbf{W} = O(n)$,
   $\lVert \hat{\boldsymbol{\beta}}_{(n)} \rVert = O(n^{-1} n_0)$, and
   $\hat{\boldsymbol{\beta}}_{(n)} \to \mathbf{0}$.
4. **Kobak normalized-noise almost-sure ridge limits (`ae_tendsto_estimatorSeq1Signal_kobak`,
   `ae_tendsto_estimatorSeq2_kobak`)**: under $\tilde{\mathbf{Z}} =
   (\lambda_z / (d - d_0))^{1/2} \mathbf{Z}$ ($\lambda_z > 0$) and $\tilde{\mathbf{W}} =
   (\lambda_w / (n - n_0))^{1/2} \mathbf{W}$ ($\lambda_w > 0$), the estimators converge almost
   surely to the ridge regression estimators $\hat{\boldsymbol{\beta}}_{\lambda_z}$ and
   $\hat{\boldsymbol{\beta}}_{\lambda_w}$.

## Main declarations

* `Papers.«arxiv-2408.07914».ae_tendsto_smul_gram_infinitePi`.
* `Papers.«arxiv-2408.07914».ae_tendsto_gram_seq1`,
  `Papers.«arxiv-2408.07914».ae_isBigO_gram_seq1`,
  `Papers.«arxiv-2408.07914».ae_shrinkage_estimatorSeq1`.
* `Papers.«arxiv-2408.07914».ae_tendsto_gram_seq2`,
  `Papers.«arxiv-2408.07914».ae_isBigO_gram_seq2`,
  `Papers.«arxiv-2408.07914».ae_shrinkage_estimatorSeq2`.
* `Papers.«arxiv-2408.07914».ae_tendsto_estimatorSeq1Signal_kobak`,
  `Papers.«arxiv-2408.07914».ae_tendsto_estimatorSeq2_kobak`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.1 (line 445) and
  Section 3.5 (lines 665–668).
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory
open scoped Function InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Strong Law of Large Numbers for infinite Gaussian vector streams -/

section InfiniteGaussianGramSLLN

private lemma inner_toLp_single {p : ℕ} (j : Fin p) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪WithLp.toLp 2 (Pi.single j (1 : ℝ)), v⟫_ℝ = v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · simp

private lemma coord_mul_eq_polar {p : ℕ} (i k : Fin p) (v : EuclideanSpace ℝ (Fin p)) :
    let e : Fin p → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
    v i * v k = (1 / 2 : ℝ) * (⟪e i + e k, v⟫_ℝ ^ 2 - (⟪e i, v⟫_ℝ ^ 2 + ⟪e k, v⟫_ℝ ^ 2)) := by
  intro e
  rw [inner_add_left, inner_toLp_single, inner_toLp_single]
  ring

private lemma integrable_coord_mul_stdGaussian {p : ℕ} (i k : Fin p) :
    Integrable (fun v : EuclideanSpace ℝ (Fin p) ↦ v i * v k)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let e : Fin p → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have heq : (fun v : EuclideanSpace ℝ (Fin p) ↦ v i * v k) =
      fun v ↦ (1 / 2 : ℝ) * (⟪e i + e k, v⟫_ℝ ^ 2 - (⟪e i, v⟫_ℝ ^ 2 + ⟪e k, v⟫_ℝ ^ 2)) :=
    funext fun v ↦ coord_mul_eq_polar i k v
  rw [heq]
  exact ((integrable_inner_sq_stdGaussian (e i + e k)).sub
    ((integrable_inner_sq_stdGaussian (e i)).add
      (integrable_inner_sq_stdGaussian (e k)))).const_mul (1 / 2)

private lemma integral_coord_mul_stdGaussian {p : ℕ} (i k : Fin p) :
    ∫ v : EuclideanSpace ℝ (Fin p), v i * v k ∂stdGaussian (EuclideanSpace ℝ (Fin p)) =
      (1 : Matrix (Fin p) (Fin p) ℝ) i k := by
  let e : Fin p → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have heq : (fun v : EuclideanSpace ℝ (Fin p) ↦ v i * v k) =
      fun v ↦ (1 / 2 : ℝ) * (⟪e i + e k, v⟫_ℝ ^ 2 - (⟪e i, v⟫_ℝ ^ 2 + ⟪e k, v⟫_ℝ ^ 2)) :=
    funext fun v ↦ coord_mul_eq_polar i k v
  have hint_sum : Integrable (fun v ↦ ⟪e i, v⟫_ℝ ^ 2 + ⟪e k, v⟫_ℝ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    (integrable_inner_sq_stdGaussian (e i)).add (integrable_inner_sq_stdGaussian (e k))
  rw [heq, integral_const_mul, integral_sub (integrable_inner_sq_stdGaussian (e i + e k)) hint_sum,
    integral_add (integrable_inner_sq_stdGaussian (e i)) (integrable_inner_sq_stdGaussian (e k)),
    integral_inner_sq_stdGaussian, integral_inner_sq_stdGaussian, integral_inner_sq_stdGaussian]
  have hnorm : (1 / 2 : ℝ) * (‖e i + e k‖ ^ 2 - (‖e i‖ ^ 2 + ‖e k‖ ^ 2)) = ⟪e i, e k⟫_ℝ := by
    rw [norm_add_sq_real]
    ring
  rw [hnorm, inner_toLp_single]
  change (Pi.single k (1 : ℝ) : Fin p → ℝ) i = (1 : Matrix (Fin p) (Fin p) ℝ) i k
  simp [Pi.single_apply, Matrix.one_apply]

/-- **Strong Law of Large Numbers for infinite Gaussian vector streams**: for an independent
sequence `ξ : ℕ → EuclideanSpace ℝ (Fin p)` of `stdGaussian` vectors under `Measure.infinitePi`,
the normalized sample Gram matrix `m⁻¹ • ∑_{r < m} ξ_r ξ_rᵀ` converges almost surely to `1` as
`m → ∞`. -/
theorem ae_tendsto_smul_gram_infinitePi (p : ℕ) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin p))),
      Tendsto
        (fun m : ℕ ↦ ((m : ℝ))⁻¹ •
          Matrix.of fun i k : Fin p ↦ ∑ r ∈ Finset.range m, ξ r i * ξ r k)
        atTop (𝓝 (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  let μ := Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin p))
  have hentry : ∀ i k : Fin p, ∀ᵐ ξ ∂μ,
      Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ * ∑ r ∈ Finset.range m, ξ r i * ξ r k)
        atTop (𝓝 ((1 : Matrix (Fin p) (Fin p) ℝ) i k)) := fun i k ↦ by
    let g : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ v i * v k
    let f : ℕ → (ℕ → EuclideanSpace ℝ (Fin p)) → ℝ := fun r ξ ↦ g (ξ r)
    have hg_cont : Continuous g := (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ k)
    have hmp : ∀ r : ℕ,
        MeasurePreserving (Function.eval r) μ (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
      fun r ↦ measurePreserving_eval_infinitePi _ r
    have hint0 : Integrable (f 0) μ := by
      have hg_int : Integrable g (μ.map (Function.eval 0)) := by
        rw [(hmp 0).map_eq]
        exact integrable_coord_mul_stdGaussian i k
      exact (integrable_map_measure hg_cont.aestronglyMeasurable
        (hmp 0).measurable.aemeasurable).mp hg_int
    have hindep : Pairwise ((· ⟂ᵢ[μ] ·) on f) := by
      have hi := ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin p)))
        (X := fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
      exact fun r s hrs ↦ hi.indepFun hrs
    have hident : ∀ r : ℕ, IdentDistrib (f r) (f 0) μ μ := fun r ↦ by
      refine ⟨(hg_cont.measurable.comp (hmp r).measurable).aemeasurable,
        (hg_cont.measurable.comp (hmp 0).measurable).aemeasurable, ?_⟩
      change μ.map (g ∘ Function.eval r) = μ.map (g ∘ Function.eval 0)
      rw [← Measure.map_map hg_cont.measurable (hmp r).measurable,
        ← Measure.map_map hg_cont.measurable (hmp 0).measurable,
        (hmp r).map_eq, (hmp 0).map_eq]
    have hmean : ∫ ξ, f 0 ξ ∂μ = (1 : Matrix (Fin p) (Fin p) ℝ) i k := by
      change ∫ ξ, g (Function.eval 0 ξ) ∂μ = _
      rw [← integral_map (hmp 0).measurable.aemeasurable hg_cont.aestronglyMeasurable,
        (hmp 0).map_eq, integral_coord_mul_stdGaussian]
    filter_upwards [ProbabilityTheory.strong_law_ae_real f hint0 hindep hident] with ξ hξ
    rw [hmean] at hξ
    simpa [f, g, div_eq_inv_mul] using hξ
  have hall : ∀ᵐ ξ ∂μ, ∀ i k : Fin p,
      Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ * ∑ r ∈ Finset.range m, ξ r i * ξ r k)
        atTop (𝓝 ((1 : Matrix (Fin p) (Fin p) ℝ) i k)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hentry i k
  filter_upwards [hall] with ξ hξ
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using hξ i k

end InfiniteGaussianGramSLLN

/-! ### 2. Deterministic Gram-scaling, matrix-inverse, and Kobak-limit helpers -/

section DeterministicAsymptotics

private def streamGram {p : ℕ} (ξ : ℕ → EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i k ↦ ∑ r ∈ Finset.range m, ξ r i * ξ r k

private lemma seq1StreamZ_mul_transpose_eq {n₀ d₀ : ℕ} (ω : Seq1StreamSpace n₀ d₀) (d : ℕ) :
    seq1StreamZ ω d * (seq1StreamZ ω d)ᵀ = streamGram ω.2.2 (d - d₀) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, seq1StreamZ_apply, streamGram,
    Matrix.of_apply]
  exact Fin.sum_univ_eq_sum_range (fun r ↦ ω.2.2 r i * ω.2.2 r k) (d - d₀)

private lemma transpose_seq2StreamW_mul_eq {n₀ d₀ : ℕ} (ω : Seq2StreamSpace n₀ d₀) (n : ℕ) :
    (seq2StreamW ω n)ᵀ * seq2StreamW ω n = streamGram ω.2.2 (n - n₀) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, seq2StreamW_apply, streamGram,
    Matrix.of_apply]
  exact Fin.sum_univ_eq_sum_range (fun r ↦ ω.2.2 r j * ω.2.2 r k) (n - n₀)

private lemma tendsto_shifted_streamGram {p : ℕ} {ξ : ℕ → EuclideanSpace ℝ (Fin p)}
    (hξ : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ • streamGram ξ m) atTop (𝓝 1)) (k₀ : ℕ) :
    Tendsto (fun k : ℕ ↦ (((k - k₀ : ℕ) : ℝ))⁻¹ • streamGram ξ (k - k₀)) atTop (𝓝 1) :=
  hξ.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k₀, fun k hk ↦ by omega⟩)

private lemma tendsto_add_shifted_streamGram {p : ℕ} {ξ : ℕ → EuclideanSpace ℝ (Fin p)}
    (hξ : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ • streamGram ξ m) atTop (𝓝 1))
    (A : Matrix (Fin p) (Fin p) ℝ) (k₀ : ℕ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹ • (A + streamGram ξ (k - k₀))) atTop (𝓝 1) := by
  have hA : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹ • A) atTop (𝓝 (0 : Matrix (Fin p) (Fin p) ℝ)) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const A
  have hratio : Tendsto (fun k : ℕ ↦ ((k - k₀ : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have hr : Tendsto (fun k : ℕ ↦ 1 - (k₀ : ℝ) * (k : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k₀ : ℝ))
    refine hr.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (k₀ + 1)] with k hk
    rw [Set.mem_Ici] at hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : k₀ ≤ k := by omega
    rw [Nat.cast_sub hle, sub_div, div_self hk_ne, div_eq_mul_inv]
  have hG := hratio.smul (tendsto_shifted_streamGram hξ k₀)
  have hsum := hA.add hG
  rw [zero_add, one_smul] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (k₀ + 1)] with k hk
  rw [Set.mem_Ici] at hk
  have hsub_ne : ((k - k₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hsub_ne, one_mul, ← smul_add]

private lemma isBigO_of_tendsto_inv_smul {p : ℕ} {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hM : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹ • M k) atTop (𝓝 (1 : Matrix (Fin p) (Fin p) ℝ))) :
    M =O[atTop] (fun k : ℕ ↦ (k : ℝ)) := by
  have hev : ∀ᶠ k : ℕ in atTop, ‖((k : ℝ))⁻¹ • M k‖ < ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ + 1 :=
    (tendsto_order.mp hM.norm).2 (‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ + 1) (lt_add_one _)
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ + 1, ?_⟩
  filter_upwards [hev, Filter.Ici_mem_atTop 1] with k hk hk1
  rw [Set.mem_Ici] at hk1
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)] at hk
  have hmul := mul_le_mul_of_nonneg_right hk.le hk_pos.le
  rw [mul_right_comm, inv_mul_cancel₀ hk_pos.ne', one_mul] at hmul
  rwa [Real.norm_of_nonneg hk_pos.le]

private lemma matrix_inv_smul_eq {p : ℕ} {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin p) (Fin p) ℝ}
    (hdet : (c • M).det ≠ 0) :
    M⁻¹ = c • (c • M)⁻¹ := by
  have hM_ne : M.det ≠ 0 := by
    intro h0
    apply hdet
    simp [h0]
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_ne
  have hCM : IsUnit (c • M).det := isUnit_iff_ne_zero.mpr hdet
  have hprod : (c • M) * (c⁻¹ • M⁻¹) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, Matrix.mul_nonsing_inv _ hM, one_smul]
  have hinv : c⁻¹ • M⁻¹ = (c • M)⁻¹ := by
    calc c⁻¹ • M⁻¹ = (c • M)⁻¹ * ((c • M) * (c⁻¹ • M⁻¹)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hCM, Matrix.one_mul]
      _ = (c • M)⁻¹ := by rw [hprod, Matrix.mul_one]
  rw [← hinv, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma tendsto_inv_and_eventually_inv_eq {p : ℕ} {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hM : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹ • M k) atTop (𝓝 (1 : Matrix (Fin p) (Fin p) ℝ))) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ))⁻¹ • M k)⁻¹) atTop (𝓝 (1 : Matrix (Fin p) (Fin p) ℝ)) ∧
      ∀ᶠ k in atTop, (M k)⁻¹ = ((k : ℝ))⁻¹ • (((k : ℝ))⁻¹ • M k)⁻¹ := by
  have h1_det : (1 : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 := by simp
  have h1_inv : (1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ = 1 := by
    rw [← Matrix.mul_one (1 : Matrix (Fin p) (Fin p) ℝ)⁻¹, Matrix.nonsing_inv_mul 1 (by simp)]
  have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ))⁻¹ • M k)⁻¹)
      atTop (𝓝 (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    have hc := (continuous_id'.continuousAt.matrix_inv h1_det).tendsto.comp hM
    simpa only [Function.comp_def, h1_inv] using hc
  have hdet_tendsto : Tendsto (fun k : ℕ ↦ (((k : ℝ))⁻¹ • M k).det) atTop (𝓝 (1 : ℝ)) := by
    have hd := (continuous_id'.matrix_det.tendsto (1 : Matrix (Fin p) (Fin p) ℝ)).comp hM
    simpa only [Function.comp_def, Matrix.det_one] using hd
  refine ⟨hinv, ?_⟩
  filter_upwards [hdet_tendsto.eventually_ne one_ne_zero, Filter.Ici_mem_atTop 1] with k hdet hk1
  rw [Set.mem_Ici] at hk1
  exact matrix_inv_smul_eq (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) hdet

private lemma tendsto_matrix_mul {α l m n : Type*} {f : Filter α} [Fintype m]
    {A : α → Matrix l m ℝ} {B : α → Matrix m n ℝ}
    {A₀ : Matrix l m ℝ} {B₀ : Matrix m n ℝ}
    (hA : Tendsto A f (𝓝 A₀)) (hB : Tendsto B f (𝓝 B₀)) :
    Tendsto (fun x ↦ A x * B x) f (𝓝 (A₀ * B₀)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A₀, B₀)).comp (hA.prodMk_nhds hB)

private lemma tendsto_toEuclideanLin_apply {α : Type*} {m n : ℕ} {f : Filter α}
    {A : α → Matrix (Fin m) (Fin n) ℝ} {v : α → EuclideanSpace ℝ (Fin n)}
    {A₀ : Matrix (Fin m) (Fin n) ℝ} {v₀ : EuclideanSpace ℝ (Fin n)}
    (hA : Tendsto A f (𝓝 A₀)) (hv : Tendsto v f (𝓝 v₀)) :
    Tendsto (fun x ↦ (A x).toEuclideanLin (v x)) f (𝓝 (A₀.toEuclideanLin v₀)) := by
  have hsum : ∀ (i : Fin m) (s : Finset (Fin n)),
      Tendsto (fun x ↦ ∑ j ∈ s, A x i j * (v x) j) f (𝓝 (∑ j ∈ s, A₀ i j * v₀ j)) := by
    intro i s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((((continuous_apply_apply i j).tendsto A₀).comp hA).mul
        (((PiLp.continuous_apply 2 _ j).tendsto v₀).comp hv)).add ih
  have hpi : Tendsto (fun x (i : Fin m) ↦ ∑ j : Fin n, A x i j * (v x) j)
      f (𝓝 fun i : Fin m ↦ ∑ j : Fin n, A₀ i j * v₀ j) :=
    tendsto_pi_nhds.mpr fun i ↦ hsum i Finset.univ
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).tendsto _).comp hpi

private lemma tendsto_kobak_scaled_gram {p : ℕ} {ξ : ℕ → EuclideanSpace ℝ (Fin p)}
    (hξ : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ • streamGram ξ m) atTop (𝓝 1))
    {lam : ℝ} (hlam : 0 < lam) (k₀ : ℕ) :
    Tendsto
      (fun k : ℕ ↦ (Real.sqrt (lam / ((k - k₀ : ℕ) : ℝ)) ^ 2) • streamGram ξ (k - k₀))
      atTop (𝓝 (lam • (1 : Matrix (Fin p) (Fin p) ℝ))) := by
  have hlim := (tendsto_shifted_streamGram hξ k₀).const_smul lam
  refine hlim.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (k₀ + 1)] with k hk
  rw [Set.mem_Ici] at hk
  have hpos : 0 < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.sq_sqrt (div_nonneg hlam.le hpos.le), div_eq_mul_inv, smul_smul]

end DeterministicAsymptotics

/-! ### 3. Sequence I and II deterministic stream consequences -/

section DeterministicStreamShrinkage

private lemma tendsto_zero_and_isBigO_of_inv_smul {q : ℕ} {v w : ℕ → EuclideanSpace ℝ (Fin q)}
    {w₀ : EuclideanSpace ℝ (Fin q)} (hw : Tendsto w atTop (𝓝 w₀))
    (hev : ∀ᶠ k in atTop, v k = ((k : ℝ))⁻¹ • w k) :
    Tendsto v atTop (𝓝 0) ∧
      ∀ {c : ℝ}, 0 < c → (fun k : ℕ ↦ ‖v k‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹ * c) := by
  have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹ • w k) atTop (𝓝 ((0 : ℝ) • w₀)) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul hw
  rw [zero_smul] at h0
  refine ⟨h0.congr' (hev.mono fun k hk ↦ hk.symm), fun {c} hc ↦ ?_⟩
  have hev_bd : ∀ᶠ k in atTop, ‖w k‖ < ‖w₀‖ + 1 :=
    (tendsto_order.mp hw.norm).2 (‖w₀‖ + 1) (lt_add_one _)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(‖w₀‖ + 1) / c, ?_⟩
  filter_upwards [hev, hev_bd, Filter.Ici_mem_atTop 1] with k hk_eq hk_bd hk1
  rw [Set.mem_Ici] at hk1
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hrhs_nn : 0 ≤ (k : ℝ)⁻¹ * c := by positivity
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrhs_nn, hk_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  calc (k : ℝ)⁻¹ * ‖w k‖
      ≤ (k : ℝ)⁻¹ * (‖w₀‖ + 1) := mul_le_mul_of_nonneg_left hk_bd.le (inv_nonneg.mpr hk_pos.le)
    _ = ((‖w₀‖ + 1) / c) * ((k : ℝ)⁻¹ * c) := by field_simp [hc.ne']

private lemma deterministic_shrinkage_seq1 {n₀ d₀ : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀))
    (Z : ∀ d : ℕ, Matrix (Fin n₀) (Fin (d - d₀)) ℝ)
    (hgram : Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹ • (X * Xᵀ + Z d * (Z d)ᵀ)) atTop (𝓝 1))
    (hZ : Tendsto (fun d : ℕ ↦ (((d - d₀ : ℕ) : ℝ))⁻¹ • (Z d * (Z d)ᵀ)) atTop (𝓝 1)) :
    ((fun d : ℕ ↦ ‖estimatorSeq1Signal X (Z d) y‖) =O[atTop]
        (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.sqrt (d₀ : ℝ))) ∧
      ((fun d : ℕ ↦ ‖estimatorSeq1Noise X (Z d) y‖) =O[atTop]
        (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.sqrt ((d - d₀ : ℕ) : ℝ))) ∧
      Tendsto (fun d : ℕ ↦ estimatorSeq1Signal X (Z d) y) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ ‖estimatorSeq1 X (Z d) y‖) atTop (𝓝 0) := by
  let S : ℕ → Matrix (Fin n₀) (Fin n₀) ℝ := fun d ↦ ((d : ℝ))⁻¹ • (X * Xᵀ + Z d * (Z d)ᵀ)
  let T : ℕ → Matrix (Fin n₀) (Fin n₀) ℝ := fun d ↦ (((d - d₀ : ℕ) : ℝ))⁻¹ • (Z d * (Z d)ᵀ)
  obtain ⟨hS_inv, hev_inv⟩ := tendsto_inv_and_eventually_inv_eq hgram
  have hXSy : Tendsto (fun d : ℕ ↦ (Xᵀ * (S d)⁻¹).toEuclideanLin y)
      atTop (𝓝 (Xᵀ.toEuclideanLin y)) := by
    have hmul := tendsto_matrix_mul (tendsto_const_nhds (x := Xᵀ)) hS_inv
    rw [Matrix.mul_one] at hmul
    exact tendsto_toEuclideanLin_apply hmul tendsto_const_nhds
  have hev_sig : ∀ᶠ d in atTop,
      estimatorSeq1Signal X (Z d) y = ((d : ℝ))⁻¹ • (Xᵀ * (S d)⁻¹).toEuclideanLin y := by
    filter_upwards [hev_inv, Filter.Ioi_mem_atTop (max d₀ n₀)] with d hd_inv hd_gt
    rw [estimatorSeq1Signal_eq_of_gt X (Z d) y hd_gt, hd_inv, Matrix.mul_smul, map_smul,
      LinearMap.smul_apply]
  obtain ⟨hsig_tendsto, hsig_rate⟩ := tendsto_zero_and_isBigO_of_inv_smul hXSy hev_sig
  have hsig_bigO : (fun d : ℕ ↦ ‖estimatorSeq1Signal X (Z d) y‖) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.sqrt (d₀ : ℝ)) := by
    rcases Nat.eq_zero_or_pos d₀ with rfl | hd₀_pos
    · rw [Asymptotics.isBigO_iff]
      exact ⟨0, Eventually.of_forall fun d ↦ by simp [Subsingleton.elim
        (estimatorSeq1Signal X (Z d) y) 0]⟩
    · exact hsig_rate (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd₀_pos))
  let u : ℕ → EuclideanSpace ℝ (Fin n₀) := fun d ↦ (S d)⁻¹.toEuclideanLin y
  have h1y : (1 : Matrix (Fin n₀) (Fin n₀) ℝ).toEuclideanLin y = y := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hu : Tendsto u atTop (𝓝 y) := by
    have h := tendsto_toEuclideanLin_apply hS_inv (tendsto_const_nhds (x := y))
    rwa [h1y] at h
  have hTu : Tendsto (fun d : ℕ ↦ (T d).toEuclideanLin (u d)) atTop (𝓝 y) := by
    have h := tendsto_toEuclideanLin_apply hZ hu
    rwa [h1y] at h
  have hquad_tendsto : Tendsto (fun d : ℕ ↦ ⟪u d, (T d).toEuclideanLin (u d)⟫_ℝ)
      atTop (𝓝 (‖y‖ ^ 2)) := by
    have h := Filter.Tendsto.inner (𝕜 := ℝ) hu hTu
    rwa [real_inner_self_eq_norm_sq] at h
  have hev_noise_sq : ∀ᶠ d in atTop,
      ‖estimatorSeq1Noise X (Z d) y‖ ^ 2 =
        ((d : ℝ)⁻¹ ^ 2 * ((d - d₀ : ℕ) : ℝ)) * ⟪u d, (T d).toEuclideanLin (u d)⟫_ℝ := by
    filter_upwards [hev_inv, Filter.Ioi_mem_atTop (max d₀ n₀)] with d hd_inv hd_gt
    rw [Set.mem_Ioi] at hd_gt
    have hd₀_lt : d₀ < d := (le_max_left d₀ n₀).trans_lt hd_gt
    have hsub_ne : ((d - d₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have huv : (X * Xᵀ + Z d * (Z d)ᵀ)⁻¹.toEuclideanLin y = (d : ℝ)⁻¹ • u d := by
      rw [hd_inv, map_smul, LinearMap.smul_apply]
    have hZZ : Z d * (Z d)ᵀ = ((d - d₀ : ℕ) : ℝ) • T d := by
      simp [T, smul_smul, mul_inv_cancel₀ hsub_ne]
    have hTv : (Z d * (Z d)ᵀ).toEuclideanLin ((d : ℝ)⁻¹ • u d) =
        ((d : ℝ)⁻¹ * ((d - d₀ : ℕ) : ℝ)) • (T d).toEuclideanLin (u d) := by
      rw [map_smul, hZZ, map_smul, LinearMap.smul_apply, smul_smul]
    rw [norm_sq_estimatorSeq1Noise_eq X (Z d) y hd_gt, huv, hTv, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hnoise_bigO : (fun d : ℕ ↦ ‖estimatorSeq1Noise X (Z d) y‖) =O[atTop]
      (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.sqrt ((d - d₀ : ℕ) : ℝ)) := by
    have hev_qbd : ∀ᶠ d in atTop, ⟪u d, (T d).toEuclideanLin (u d)⟫_ℝ < ‖y‖ ^ 2 + 1 :=
      (tendsto_order.mp hquad_tendsto).2 (‖y‖ ^ 2 + 1) (lt_add_one _)
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (‖y‖ ^ 2 + 1), ?_⟩
    filter_upwards [hev_noise_sq, hev_qbd, Filter.Ici_mem_atTop 1] with d hd_sq hd_q hd1
    have hd_nn : 0 ≤ (d : ℝ)⁻¹ * Real.sqrt ((d - d₀ : ℕ) : ℝ) := by positivity
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hd_nn]
    have hsq_le : ‖estimatorSeq1Noise X (Z d) y‖ ^ 2 ≤
        (Real.sqrt (‖y‖ ^ 2 + 1) * ((d : ℝ)⁻¹ * Real.sqrt ((d - d₀ : ℕ) : ℝ))) ^ 2 := by
      rw [hd_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Nat.cast_nonneg _), mul_comm (‖y‖ ^ 2 + 1)]
      exact mul_le_mul_of_nonneg_left hd_q.le (by positivity)
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  have hnoise_sq_zero : Tendsto (fun d : ℕ ↦ ‖estimatorSeq1Noise X (Z d) y‖ ^ 2)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹ * |⟪u d, (T d).toEuclideanLin (u d)⟫_ℝ|)
        atTop (𝓝 (0 * |‖y‖ ^ 2|)) :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul hquad_tendsto.abs
    rw [zero_mul] at hdom
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hdom
    filter_upwards [hev_noise_sq, Filter.Ici_mem_atTop 1] with d hd_sq hd1
    rw [Set.mem_Ici] at hd1
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hcoef_le : (d : ℝ)⁻¹ ^ 2 * ((d - d₀ : ℕ) : ℝ) ≤ (d : ℝ)⁻¹ := by
      calc (d : ℝ)⁻¹ ^ 2 * ((d - d₀ : ℕ) : ℝ)
          ≤ (d : ℝ)⁻¹ ^ 2 * (d : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le d d₀)) (sq_nonneg _)
        _ = (d : ℝ)⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one]
    calc ‖estimatorSeq1Noise X (Z d) y‖ ^ 2
        ≤ ((d : ℝ)⁻¹ ^ 2 * ((d - d₀ : ℕ) : ℝ)) * |⟪u d, (T d).toEuclideanLin (u d)⟫_ℝ| := by
          rw [hd_sq]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (d : ℝ)⁻¹ * |⟪u d, (T d).toEuclideanLin (u d)⟫_ℝ| :=
          mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
  have hfull_tendsto : Tendsto (fun d : ℕ ↦ ‖estimatorSeq1 X (Z d) y‖) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun d : ℕ ↦ ‖estimatorSeq1 X (Z d) y‖ ^ 2) atTop (𝓝 0) := by
      have hsum := (hsig_tendsto.norm.pow 2).add hnoise_sq_zero
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.Ici_mem_atTop d₀] with d hd
      exact (norm_sq_estimatorSeq1_eq X (Z d) y hd).symm
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun d ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsig_bigO, hnoise_bigO, hsig_tendsto, hfull_tendsto⟩

private lemma deterministic_shrinkage_seq2 {n₀ d₀ : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀))
    (W : ∀ n : ℕ, Matrix (Fin (n - n₀)) (Fin d₀) ℝ)
    (hgram : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ • (Xᵀ * X + (W n)ᵀ * W n)) atTop (𝓝 1)) :
    ((fun n : ℕ ↦ ‖estimatorSeq2 X (W n) y‖) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * (n₀ : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ estimatorSeq2 X (W n) y) atTop (𝓝 0) := by
  let S : ℕ → Matrix (Fin d₀) (Fin d₀) ℝ := fun n ↦ ((n : ℝ))⁻¹ • (Xᵀ * X + (W n)ᵀ * W n)
  obtain ⟨hS_inv, hev_inv⟩ := tendsto_inv_and_eventually_inv_eq hgram
  have hSXy : Tendsto (fun n : ℕ ↦ ((S n)⁻¹ * Xᵀ).toEuclideanLin y)
      atTop (𝓝 (Xᵀ.toEuclideanLin y)) := by
    have hmul := tendsto_matrix_mul hS_inv (tendsto_const_nhds (x := Xᵀ))
    rw [Matrix.one_mul] at hmul
    exact tendsto_toEuclideanLin_apply hmul tendsto_const_nhds
  have hev_eq : ∀ᶠ n in atTop,
      estimatorSeq2 X (W n) y = ((n : ℝ))⁻¹ • ((S n)⁻¹ * Xᵀ).toEuclideanLin y := by
    filter_upwards [hev_inv, Filter.Ioi_mem_atTop (max n₀ d₀)] with n hn_inv hn_gt
    rw [Set.mem_Ioi] at hn_gt
    rw [estimatorSeq2_of_gt X (W n) y ((le_max_left n₀ d₀).trans hn_gt.le)
      ((le_max_right n₀ d₀).trans_lt hn_gt), hn_inv, Matrix.smul_mul, map_smul,
      LinearMap.smul_apply]
  obtain ⟨htendsto, hrate⟩ := tendsto_zero_and_isBigO_of_inv_smul hSXy hev_eq
  refine ⟨?_, htendsto⟩
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀_pos
  · rw [Asymptotics.isBigO_iff]
    exact ⟨0, Eventually.of_forall fun n ↦ by simp [Subsingleton.elim y 0, estimatorSeq2_def]⟩
  · exact hrate (Nat.cast_pos.mpr hn₀_pos)

private lemma tendsto_resolvent_diff_zero {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    {G : ℕ → Matrix (Fin p) (Fin p) ℝ} {lam : ℝ}
    (hG : Tendsto G atTop (𝓝 (lam • (1 : Matrix (Fin p) (Fin p) ℝ))))
    (hB_unit : IsUnit (B + lam • 1).det) :
    (∀ᶠ k in atTop, IsUnit (B + G k).det) ∧
      Tendsto (fun k ↦ (B + G k)⁻¹ * (lam • 1 - G k) * (B + lam • 1)⁻¹)
        atTop (𝓝 (0 : Matrix (Fin p) (Fin p) ℝ)) := by
  have hQ_lim : Tendsto (fun k ↦ B + G k) atTop (𝓝 (B + lam • 1)) :=
    tendsto_const_nhds.add hG
  have hQ_det_ne : (B + lam • 1).det ≠ 0 := isUnit_iff_ne_zero.mp hB_unit
  have hQ_inv : Tendsto (fun k ↦ (B + G k)⁻¹) atTop (𝓝 (B + lam • 1)⁻¹) :=
    (continuous_id'.continuousAt.matrix_inv hQ_det_ne).tendsto.comp hQ_lim
  have hev_unit : ∀ᶠ k in atTop, IsUnit (B + G k).det :=
    (((continuous_id'.matrix_det.tendsto _).comp hQ_lim).eventually_ne hQ_det_ne).mono
      fun _ hne ↦ isUnit_iff_ne_zero.mpr hne
  have hdiff_zero : Tendsto (fun k ↦ lam • 1 - G k)
      atTop (𝓝 (0 : Matrix (Fin p) (Fin p) ℝ)) := by
    have hsub := (tendsto_const_nhds (x := lam • (1 : Matrix (Fin p) (Fin p) ℝ))).sub hG
    rwa [sub_self] at hsub
  have hmul1 := tendsto_matrix_mul hQ_inv hdiff_zero
  rw [Matrix.mul_zero] at hmul1
  have hmul2 := tendsto_matrix_mul hmul1 (tendsto_const_nhds (x := (B + lam • 1)⁻¹))
  rw [Matrix.zero_mul] at hmul2
  exact ⟨hev_unit, hmul2⟩

private lemma deterministic_kobak_seq1 {n₀ d₀ : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀))
    {ξ : ℕ → EuclideanSpace ℝ (Fin n₀)}
    (hξ : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ • streamGram ξ m) atTop (𝓝 1))
    (Z : ∀ d : ℕ, Matrix (Fin n₀) (Fin (d - d₀)) ℝ)
    (hZ_eq : ∀ d : ℕ, Z d * (Z d)ᵀ = streamGram ξ (d - d₀))
    {lam_z : ℝ} (hlam : 0 < lam_z) :
    let Z_tilde := fun d : ℕ ↦ Real.sqrt (lam_z / ((d - d₀ : ℕ) : ℝ)) • Z d
    Tendsto (fun d : ℕ ↦ estimatorSeq1Signal X (Z_tilde d) y)
      atTop (𝓝 (ridgeEstimator X y lam_z)) := by
  intro Z_tilde
  have hZt_gram : Tendsto (fun d : ℕ ↦ Z_tilde d * (Z_tilde d)ᵀ)
      atTop (𝓝 (lam_z • (1 : Matrix (Fin n₀) (Fin n₀) ℝ))) :=
    (tendsto_kobak_scaled_gram hξ hlam d₀).congr fun d ↦ by
      dsimp only [Z_tilde]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hZ_eq d]
  have hQ_unit : IsUnit (X * Xᵀ + lam_z • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnit_self_mul_conjTranspose_add_smul_one X hlam
  obtain ⟨hev_unit, hL_zero⟩ := tendsto_resolvent_diff_zero (X * Xᵀ) hZt_gram hQ_unit
  have hXL := tendsto_matrix_mul (tendsto_const_nhds (x := Xᵀ))
    (hL_zero.congr fun d ↦ (resolventDiffSeq1_def X (Z_tilde d) lam_z).symm)
  rw [Matrix.mul_zero] at hXL
  have hv := tendsto_toEuclideanLin_apply hXL (tendsto_const_nhds (x := y))
  simp only [map_zero, LinearMap.zero_apply] at hv
  refine tendsto_sub_nhds_zero_iff.mp (hv.congr' ?_)
  filter_upwards [hev_unit, Filter.Ioi_mem_atTop (max d₀ n₀)] with d hunit hd_gt
  exact (estimatorSeq1Signal_sub_ridgeEstimator X (Z_tilde d) y hd_gt hlam hunit).symm

private lemma deterministic_kobak_seq2 {n₀ d₀ : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (y : EuclideanSpace ℝ (Fin n₀))
    {ξ : ℕ → EuclideanSpace ℝ (Fin d₀)}
    (hξ : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ • streamGram ξ m) atTop (𝓝 1))
    (W : ∀ n : ℕ, Matrix (Fin (n - n₀)) (Fin d₀) ℝ)
    (hW_eq : ∀ n : ℕ, (W n)ᵀ * W n = streamGram ξ (n - n₀))
    {lam_w : ℝ} (hlam : 0 < lam_w) :
    let W_tilde := fun n : ℕ ↦ Real.sqrt (lam_w / ((n - n₀ : ℕ) : ℝ)) • W n
    Tendsto (fun n : ℕ ↦ estimatorSeq2 X (W_tilde n) y)
      atTop (𝓝 (ridgeEstimator X y lam_w)) := by
  intro W_tilde
  have hWt_gram : Tendsto (fun n : ℕ ↦ (W_tilde n)ᵀ * W_tilde n)
      atTop (𝓝 (lam_w • (1 : Matrix (Fin d₀) (Fin d₀) ℝ))) :=
    (tendsto_kobak_scaled_gram hξ hlam n₀).congr fun n ↦ by
      dsimp only [W_tilde]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hW_eq n]
  have hQ_unit : IsUnit (Xᵀ * X + lam_w • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnit_conjTranspose_mul_self_add_smul_one X hlam
  obtain ⟨hev_unit, hL_zero⟩ := tendsto_resolvent_diff_zero (Xᵀ * X) hWt_gram hQ_unit
  have hLX := tendsto_matrix_mul
    (hL_zero.congr fun n ↦ (resolventDiffSeq2_def X (W_tilde n) lam_w).symm)
    (tendsto_const_nhds (x := Xᵀ))
  rw [Matrix.zero_mul] at hLX
  have hv := tendsto_toEuclideanLin_apply hLX (tendsto_const_nhds (x := y))
  simp only [map_zero, LinearMap.zero_apply] at hv
  refine tendsto_sub_nhds_zero_iff.mp (hv.congr' ?_)
  filter_upwards [hev_unit, Filter.Ioi_mem_atTop (max n₀ d₀)] with n hunit hn_gt
  exact (estimatorSeq2_sub_ridgeEstimator X (W_tilde n) y hn_gt hlam hunit).symm

end DeterministicStreamShrinkage

/-! ### 4. Sequence I and II almost-sure Gram scaling and estimator shrinkage -/

section AlmostSureShrinkage

private lemma ae_tendsto_streamGram_seq1 (n₀ d₀ : ℕ) (σ : ℝ) :
    ∀ᵐ ω ∂seq1StreamMeasure n₀ d₀ σ,
      Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ • streamGram ω.2.2 m)
        atTop (𝓝 (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) := by
  rw [seq1StreamMeasure_def]
  have hmp : MeasurePreserving (fun ω : Seq1StreamSpace n₀ d₀ ↦ ω.2.2)
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        ((noiseVecMeasure n₀ σ).prod
          (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₀)))))
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₀))) :=
    MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
  exact hmp.quasiMeasurePreserving.tendsto_ae.eventually (ae_tendsto_smul_gram_infinitePi n₀)

private lemma ae_tendsto_streamGram_seq2 (n₀ d₀ : ℕ) (σ : ℝ) :
    ∀ᵐ ω ∂seq2StreamMeasure n₀ d₀ σ,
      Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹ • streamGram ω.2.2 m)
        atTop (𝓝 (1 : Matrix (Fin d₀) (Fin d₀) ℝ)) := by
  rw [seq2StreamMeasure_def]
  have hmp : MeasurePreserving (fun ω : Seq2StreamSpace n₀ d₀ ↦ ω.2.2)
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        ((noiseVecMeasure n₀ σ).prod
          (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d₀)))))
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d₀))) :=
    MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
  exact hmp.quasiMeasurePreserving.tendsto_ae.eventually (ae_tendsto_smul_gram_infinitePi d₀)

/-- **Sequence I almost-sure Gram limit**: under `seq1StreamMeasure n₀ d₀ σ`, the rescaled row Gram
matrix `d⁻¹ • (X Xᵀ + Z Zᵀ)` converges almost surely to `1` as `d → ∞` (`JASA-v3.tex`, line 445). -/
theorem ae_tendsto_gram_seq1 (n₀ d₀ : ℕ) (σ : ℝ) :
    ∀ᵐ ω ∂seq1StreamMeasure n₀ d₀ σ,
      Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹ • (ω.1 * ω.1ᵀ + seq1StreamZ ω d * (seq1StreamZ ω d)ᵀ))
        atTop (𝓝 (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) := by
  filter_upwards [ae_tendsto_streamGram_seq1 n₀ d₀ σ] with ω hω
  exact (tendsto_add_shifted_streamGram hω (ω.1 * ω.1ᵀ) d₀).congr fun d ↦ by
    rw [seq1StreamZ_mul_transpose_eq]

/-- **Sequence I almost-sure Gram big-$O$ scaling**: under `seq1StreamMeasure n₀ d₀ σ`,
`X Xᵀ + Z Zᵀ = O(d)` almost surely as `d → ∞` with respect to the Euclidean operator norm
(`JASA-v3.tex`, line 445). -/
theorem ae_isBigO_gram_seq1 (n₀ d₀ : ℕ) (σ : ℝ) :
    ∀ᵐ ω ∂seq1StreamMeasure n₀ d₀ σ,
      (fun d : ℕ ↦ ω.1 * ω.1ᵀ + seq1StreamZ ω d * (seq1StreamZ ω d)ᵀ) =O[atTop]
        (fun d : ℕ ↦ (d : ℝ)) :=
  (ae_tendsto_gram_seq1 n₀ d₀ σ).mono fun _ hω ↦ isBigO_of_tendsto_inv_smul hω

/-- **Sequence I almost-sure estimator shrinkage**: under `seq1StreamMeasure n₀ d₀ σ` with
`y = responseVec X β₀ e`, almost surely as `d → ∞`, `‖β̂^{(d)}_{d₀}‖ = O(d⁻¹ d₀^{1/2})`,
`‖β̂^{(d)}_{-d₀}‖ = O(d⁻¹ (d - d₀)^{1/2})`, `β̂^{(d)}_{d₀} → 0`, and `‖β̂^{(d)}‖ → 0`
(`JASA-v3.tex`, line 445). -/
theorem ae_shrinkage_estimatorSeq1 (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    ∀ᵐ ω ∂seq1StreamMeasure n₀ d₀ σ,
      let y := responseVec ω.1 β₀ ω.2.1
      ((fun d : ℕ ↦ ‖estimatorSeq1Signal ω.1 (seq1StreamZ ω d) y‖) =O[atTop]
          (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.sqrt (d₀ : ℝ))) ∧
        ((fun d : ℕ ↦ ‖estimatorSeq1Noise ω.1 (seq1StreamZ ω d) y‖) =O[atTop]
          (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.sqrt ((d - d₀ : ℕ) : ℝ))) ∧
        Tendsto (fun d : ℕ ↦ estimatorSeq1Signal ω.1 (seq1StreamZ ω d) y) atTop (𝓝 0) ∧
        Tendsto (fun d : ℕ ↦ ‖estimatorSeq1 ω.1 (seq1StreamZ ω d) y‖) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_streamGram_seq1 n₀ d₀ σ] with ω hω
  refine deterministic_shrinkage_seq1 ω.1 (responseVec ω.1 β₀ ω.2.1) (seq1StreamZ ω) ?_ ?_
  · exact (tendsto_add_shifted_streamGram hω (ω.1 * ω.1ᵀ) d₀).congr fun d ↦ by
      rw [seq1StreamZ_mul_transpose_eq]
  · exact (tendsto_shifted_streamGram hω d₀).congr fun d ↦ by
      rw [seq1StreamZ_mul_transpose_eq]

/-- **Sequence II almost-sure Gram limit**: under `seq2StreamMeasure n₀ d₀ σ`, the rescaled column
Gram matrix `n⁻¹ • (Xᵀ X + Wᵀ W)` converges almost surely to `1` as `n → ∞`
(`JASA-v3.tex`, line 445). -/
theorem ae_tendsto_gram_seq2 (n₀ d₀ : ℕ) (σ : ℝ) :
    ∀ᵐ ω ∂seq2StreamMeasure n₀ d₀ σ,
      Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ • (ω.1ᵀ * ω.1 + (seq2StreamW ω n)ᵀ * seq2StreamW ω n))
        atTop (𝓝 (1 : Matrix (Fin d₀) (Fin d₀) ℝ)) := by
  filter_upwards [ae_tendsto_streamGram_seq2 n₀ d₀ σ] with ω hω
  exact (tendsto_add_shifted_streamGram hω (ω.1ᵀ * ω.1) n₀).congr fun n ↦ by
    rw [transpose_seq2StreamW_mul_eq]

/-- **Sequence II almost-sure Gram big-$O$ scaling**: under `seq2StreamMeasure n₀ d₀ σ`,
`Xᵀ X + Wᵀ W = O(n)` almost surely as `n → ∞` with respect to the Euclidean operator norm
(`JASA-v3.tex`, line 445). -/
theorem ae_isBigO_gram_seq2 (n₀ d₀ : ℕ) (σ : ℝ) :
    ∀ᵐ ω ∂seq2StreamMeasure n₀ d₀ σ,
      (fun n : ℕ ↦ ω.1ᵀ * ω.1 + (seq2StreamW ω n)ᵀ * seq2StreamW ω n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)) :=
  (ae_tendsto_gram_seq2 n₀ d₀ σ).mono fun _ hω ↦ isBigO_of_tendsto_inv_smul hω

/-- **Sequence II almost-sure estimator shrinkage**: under `seq2StreamMeasure n₀ d₀ σ` with
`y = responseVec X β₀ e`, almost surely as `n → ∞`, `‖β̂_{(n)}‖ = O(n⁻¹ n₀)` and `β̂_{(n)} → 0`
(`JASA-v3.tex`, line 445). -/
theorem ae_shrinkage_estimatorSeq2 (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    ∀ᵐ ω ∂seq2StreamMeasure n₀ d₀ σ,
      let y := responseVec ω.1 β₀ ω.2.1
      ((fun n : ℕ ↦ ‖estimatorSeq2 ω.1 (seq2StreamW ω n) y‖) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * (n₀ : ℝ))) ∧
        Tendsto (fun n : ℕ ↦ estimatorSeq2 ω.1 (seq2StreamW ω n) y) atTop (𝓝 0) :=
  (ae_tendsto_gram_seq2 n₀ d₀ σ).mono fun ω hω ↦
    deterministic_shrinkage_seq2 ω.1 (responseVec ω.1 β₀ ω.2.1) (seq2StreamW ω) hω

end AlmostSureShrinkage

/-! ### 5. Kobak normalized-noise almost-sure ridge limits -/

section KobakNormalizedNoise

/-- **Kobak normalized-noise almost-sure ridge limit (Sequence I)**: for `0 < lam_z`, replacing the
noise predictors `Z` by `Z̃_d = √(lam_z / (d - d₀)) • Z_d` causes the signal sub-vector
`estimatorSeq1Signal X Z̃_d y` to converge almost surely to `ridgeEstimator X y lam_z` as `d → ∞`
(`JASA-v3.tex`, line 666). -/
theorem ae_tendsto_estimatorSeq1Signal_kobak (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀))
    (σ : ℝ) {lam_z : ℝ} (hlam : 0 < lam_z) :
    ∀ᵐ ω ∂seq1StreamMeasure n₀ d₀ σ,
      let y := responseVec ω.1 β₀ ω.2.1
      let Z_tilde := fun d : ℕ ↦ Real.sqrt (lam_z / ((d - d₀ : ℕ) : ℝ)) • seq1StreamZ ω d
      Tendsto (fun d : ℕ ↦ estimatorSeq1Signal ω.1 (Z_tilde d) y)
        atTop (𝓝 (ridgeEstimator ω.1 y lam_z)) := by
  filter_upwards [ae_tendsto_streamGram_seq1 n₀ d₀ σ] with ω hω
  exact deterministic_kobak_seq1 ω.1 (responseVec ω.1 β₀ ω.2.1) hω (seq1StreamZ ω)
    (seq1StreamZ_mul_transpose_eq ω) hlam

/-- **Kobak normalized-noise almost-sure ridge limit (Sequence II)**: for `0 < lam_w`, replacing
the noise observations `W` by `W̃_n = √(lam_w / (n - n₀)) • W_n` causes `estimatorSeq2 X W̃_n y` to
converge almost surely to `ridgeEstimator X y lam_w` as `n → ∞` (`JASA-v3.tex`, lines 665–667). -/
theorem ae_tendsto_estimatorSeq2_kobak (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀))
    (σ : ℝ) {lam_w : ℝ} (hlam : 0 < lam_w) :
    ∀ᵐ ω ∂seq2StreamMeasure n₀ d₀ σ,
      let y := responseVec ω.1 β₀ ω.2.1
      let W_tilde := fun n : ℕ ↦ Real.sqrt (lam_w / ((n - n₀ : ℕ) : ℝ)) • seq2StreamW ω n
      Tendsto (fun n : ℕ ↦ estimatorSeq2 ω.1 (W_tilde n) y)
        atTop (𝓝 (ridgeEstimator ω.1 y lam_w)) := by
  filter_upwards [ae_tendsto_streamGram_seq2 n₀ d₀ σ] with ω hω
  exact deterministic_kobak_seq2 ω.1 (responseVec ω.1 β₀ ω.2.1) hω (seq2StreamW ω)
    (transpose_seq2StreamW_mul_eq ω) hlam

end KobakNormalizedNoise

end Papers.arxiv_2408_07914
