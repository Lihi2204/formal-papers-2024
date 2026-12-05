module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.ArchitecturesAndLSTM
public import Papers.arxiv_2404_06104.PoolingLayers
public import Papers.arxiv_2404_06104.ResidualBlocks
public import Papers.arxiv_2404_06104.JumpDiscontinuity
public import Papers.arxiv_2404_06104.MultiLayerReLUNetworks

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2404.06104`)

This module proves compiling Lean 4 counterexamples on genuine carriers satisfying all standing
and local hypotheses of Alessandro Benfenati and Alessio Marta, "A singular Riemannian Geometry
Approach to Deep Neural Networks III. Piecewise Differentiable Layers and Random Walks on
$n$-dimensional Classes" (`arXiv:2404.06104v1`), corresponding item-for-item to the formalization
notes in `Papers/arxiv_2404_06104/README.md` (`## Formalization Notes`), under standard Lean
axioms:

1. `erratum_relu_equivalence_classes_dim` and
   `erratum_relu_adjacent_chambers_equal_pullback_degenerate`: dimension-index transposition
   (`m ↔ n`) and degenerate-metric identical pullbacks across adjacent chambers
   (`prop:relu_equivalence_classes`, Remark 1 item 3).
2. `erratum_monotone_prop_proof_cubic`: `σ(x) = x^3` satisfies `σ'(0) = 0` with no zero-derivative
   neighborhood and a `(n - 1)`-dimensional fiber (`prop:1d-monotone-funct` proof).
3. `erratum_leaky_relu_nonmonotone`: negative slope `-0.1x` / `-0.01x` breaks monotonicity and
   connectedness of level sets (`example:leaky_pullback`, Sec. 6.1).
4. `erratum_residual_block_assumptions`: `(Id, Id)` fails submersion/surjectivity for `dim > 0`,
   and `x ↦ Λ(x) + x` fails submersion for `Λ(x) = -x` (`eq:residual_block`, Sec. 4.2).
5. `erratum_relu32_pullback_V2_V6`: diagonal entries in `h(V₂)` and `h(V₆)` (Sec. 5.3).
6. `erratum_jump_branch_condition`: repeated `x < a` third branch condition (`sec:jump`).
7. `erratum_maxPool2D_continuous`: Lipschitz continuity of `maxPool2DEuclid` (`remark:pooling`).
-/

public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal BigOperators

noncomputable section

section Erratum1_ReluDimAndDegeneratePullback

/-- Concrete full-rank `1 × 3` ReLU layer `L(x) = 3 * x₀` realizing `m = 3 > 1 = n`. -/
def erratumRelu31Layer : NeuralNetwork.AffineLayer 3 1 where
  weight := !![3, 0, 0]
  bias := 0

private lemma signVector_erratum31_of_neg {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 < 0) :
    HyperplaneArrangement.signVector (layerArrangement erratumRelu31Layer 0) x =
      fun _ : Fin 1 ↦ (-1 : SignType) := by
  ext j
  obtain rfl : j = 0 := Fin.eq_zero j
  have hev : erratumRelu31Layer.eval x.ofLp 0 = 3 * x 0 := by
    simp [erratumRelu31Layer, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero,
    sign_neg (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3) hx)]

/-- Counterexample to `prop:relu_equivalence_classes` (`manuscript.tex:848, 851`): for `m = 3`,
`n = 1` and full-rank `3 * x₀`, the inactive open chamber `F` has `3`-dimensional null kernel
exceeding `n = 1`; and for `m = 2, n = 3` (`relu32WitnessA`), there are `3 > 2 = m` rows. -/
theorem erratum_relu_equivalence_classes_dim :
    Function.Surjective erratumRelu31Layer.weight.mulVec ∧
    ∃ (F : HyperplaneArrangement.FaceOfDim (layerArrangement erratumRelu31Layer 0)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ F.1.1),
      Module.finrank ℝ ((layerChamberPullback erratumRelu31Layer 0 id contDiffOn_id
        (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0) F).nullSubspace ⟨p, hp⟩) = 3 ∧
      ¬ (Module.finrank ℝ ((layerChamberPullback erratumRelu31Layer 0 id contDiffOn_id
        (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0) F).nullSubspace ⟨p, hp⟩) ≤ 1) ∧
      (∀ j : Fin 3, (∃ i : Fin 2, relu32WitnessA j i ≠ 0)) := by
  have hsurj : Function.Surjective erratumRelu31Layer.weight.mulVec := fun y ↦
    ⟨![y 0 / 3, 0, 0], by
      ext j; fin_cases j
      simp [erratumRelu31Layer, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring⟩
  let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-1)
  let F₀ : HyperplaneArrangement.Face (layerArrangement erratumRelu31Layer 0) :=
    HyperplaneArrangement.faceAt (layerArrangement erratumRelu31Layer 0) p₀
  have hp₀_mem : p₀ ∈ F₀.1 := HyperplaneArrangement.self_mem_faceOfPoint _ p₀
  have hball_sub : Metric.ball p₀ (1 / 2 : ℝ) ⊆ F₀.1 := fun y hy ↦ by
    have hy0 : |y 0 - (-1)| < 1 / 2 := by
      have := (PiLp.norm_apply_le (y - p₀) 0).trans_lt (Metric.mem_ball.1 hy)
      simpa [p₀, Real.norm_eq_abs, PiLp.sub_apply] using this
    have hlt0 : y 0 < 0 := by linarith [(abs_lt.1 hy0).2]
    rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
      signVector_erratum31_of_neg hlt0,
      signVector_erratum31_of_neg (by simp [p₀] : p₀ 0 < 0)]
  have hspan_top : vectorSpan ℝ F₀.1 = ⊤ := eq_top_iff.2 fun v _ ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · exact Submodule.zero_mem _
    · have hv_mem : p₀ + ((1 / 4 : ℝ) / ‖v‖) • v ∈ Metric.ball p₀ (1 / 2 : ℝ) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_div, abs_of_nonneg (by norm_num), abs_norm,
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
        norm_num
      have hsub : (p₀ + ((1 / 4 : ℝ) / ‖v‖) • v) -ᵥ p₀ ∈ vectorSpan ℝ F₀.1 :=
        vsub_mem_vectorSpan ℝ (hball_sub hv_mem) hp₀_mem
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub
      have hc : ((1 / 4 : ℝ) / ‖v‖) ≠ 0 := div_ne_zero (by norm_num) (norm_ne_zero_iff.2 hv)
      have hsm := (vectorSpan ℝ F₀.1).smul_mem (((1 / 4 : ℝ) / ‖v‖)⁻¹) hsub
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
  let F : HyperplaneArrangement.FaceOfDim (layerArrangement erratumRelu31Layer 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨F₀, by change Module.finrank ℝ (vectorSpan ℝ F₀.1) = _; rw [hspan_top, finrank_top]⟩
  have hact_off : ∀ j : Fin 1,
      HyperplaneArrangement.signOfFace (layerArrangement erratumRelu31Layer 0) F.1 j ≠ 1 := by
    intro j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [HyperplaneArrangement.signOfFace_eq_signVector hp₀_mem,
      signVector_erratum31_of_neg (by simp [p₀] : p₀ 0 < 0)]
    decide
  have hrk := finrank_ker_pullback_chamber_eq_of_isPosDef erratumRelu31Layer 0 id
    contDiffOn_id (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0)
    (isPosDef_ofEuclidean 0) F ⟨p₀, hp₀_mem⟩
  have hnhds : layerMap erratumRelu31Layer (halfZeroAct 0 id) =ᶠ[𝓝 p₀] (fun _ ↦ 0) := by
    filter_upwards [(faceOfDim_layerArrangement_isOpen_and_subset _ _ F).1.mem_nhds hp₀_mem]
      with y hy
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    have hsy := congrFun (HyperplaneArrangement.signOfFace_eq_signVector hy) 0
    have hy0 : erratumRelu31Layer.eval y.ofLp 0 ≤ 0 := by
      rcases lt_or_ge 0 (erratumRelu31Layer.eval y.ofLp 0) with hpos | hle
      · exact absurd (hsy.trans (by
          rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, sub_zero,
            sign_pos hpos])) (hact_off 0)
      · exact hle
    rw [layerMap_apply, halfZeroAct_of_le hy0]; rfl
  have hfd0 : fderiv ℝ (layerMap erratumRelu31Layer (halfZeroAct 0 id)) p₀ = 0 := by
    rw [hnhds.fderiv_eq, fderiv_const_apply]
  have hdim3 : Module.finrank ℝ ((layerChamberPullback erratumRelu31Layer 0 id contDiffOn_id
      (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0) F).nullSubspace ⟨p₀, hp₀_mem⟩) = 3 := by
    change Module.finrank ℝ ((layerChamberPullback erratumRelu31Layer 0 id contDiffOn_id
      (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0) F).nullSubspace ⟨p₀, hp₀_mem⟩) +
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (layerMap erratumRelu31Layer (halfZeroAct 0 id))
        p₀).toLinearMap) = 3 at hrk
    rw [hfd0] at hrk
    have hbot : LinearMap.range (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 1)).toLinearMap = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun y hy ↦ by obtain ⟨v, rfl⟩ := hy; rfl
    rw [hbot, finrank_bot, add_zero] at hrk
    exact hrk
  refine ⟨hsurj, F, p₀, hp₀_mem, hdim3, by omega, fun j ↦ ?_⟩
  rw [relu32WitnessA_def]
  fin_cases j
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- Smooth degenerate Riemannian metric `diag(0, 1)` on `ℝ²` (`prop:relu_equivalence_classes`
explicitly allows degenerate metrics). -/
def degenerateDiag01Metric :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
      (EuclideanSpace ℝ (Fin 2)) :=
  Manifold.SingularRiemannianMetric.ofSimplified
    (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    (fun _ v w ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
        smul_apply, smul_eq_mul]
      exact mul_comm _ _)
    (fun _ v ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
        smul_apply, smul_eq_mul]
      exact mul_self_nonneg (v 1))
    contDiff_const

private lemma fullDim_quadrant_face (x₀ : EuclideanSpace ℝ (Fin 2)) (hx0 : x₀ 0 ≠ 0)
    (hx1 : x₀ 1 ≠ 0) :
    ∃ F : HyperplaneArrangement.FaceOfDim
        (layerArrangement (⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 0⟩ :
          NeuralNetwork.AffineLayer 2 2) 0)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
      x₀ ∈ F.1.1 := by
  let L : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
  let F₀ := HyperplaneArrangement.faceAt (layerArrangement L 0) x₀
  have hx₀ : x₀ ∈ F₀.1 := HyperplaneArrangement.self_mem_faceOfPoint _ x₀
  let r : ℝ := min |x₀ 0| |x₀ 1| / 2
  have hr : 0 < r := half_pos (lt_min (abs_pos.2 hx0) (abs_pos.2 hx1))
  have hball : Metric.ball x₀ r ⊆ F₀.1 := fun y hy ↦ by
    have hs : ∀ j : Fin 2, SignType.sign (y j) = SignType.sign (x₀ j) := fun j ↦ by
      have hdist : |y j - x₀ j| < r :=
        (PiLp.norm_apply_le (y - x₀) j).trans_lt (Metric.mem_ball.1 hy)
      have hjne : x₀ j ≠ 0 := by fin_cases j <;> assumption
      have hjr : r < |x₀ j| :=
        (half_lt_self (lt_min (abs_pos.2 hx0) (abs_pos.2 hx1))).trans_le
          (by fin_cases j; exacts [min_le_left _ _, min_le_right _ _])
      rcases lt_or_gt_of_ne hjne with hneg | hpos
      · have hy_neg : y j < 0 := by
          have h := (abs_lt.1 (hdist.trans hjr)).2
          rw [abs_of_neg hneg] at h; linarith
        rw [sign_neg hy_neg, sign_neg hneg]
      · have hy_pos : 0 < y j := by
          have h := (abs_lt.1 (hdist.trans hjr)).1
          rw [abs_of_pos hpos] at h; linarith
        rw [sign_pos hy_pos, sign_pos hpos]
    rw [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff]
    ext j
    simp only [HyperplaneArrangement.signVector_apply, eval_layerArrangement,
      NeuralNetwork.AffineLayer.eval_apply, L, Matrix.one_mulVec, Pi.zero_apply, add_zero, sub_zero]
    exact hs j
  have hspan : vectorSpan ℝ F₀.1 = ⊤ := eq_top_iff.2 fun v _ ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · exact Submodule.zero_mem _
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hc : r / (2 * ‖v‖) ≠ 0 := div_ne_zero hr.ne' (mul_ne_zero two_ne_zero hv_pos.ne')
      have hm : x₀ + (r / (2 * ‖v‖)) • v ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr (mul_pos two_pos hv_pos)),
          show r / (2 * ‖v‖) * ‖v‖ = r / 2 by field_simp [hv_pos.ne']]
        exact half_lt_self hr
      have hsub := vsub_mem_vectorSpan ℝ (hball hm) hx₀
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub
      have hsm := (vectorSpan ℝ F₀.1).smul_mem ((r / (2 * ‖v‖))⁻¹) hsub
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
  exact ⟨⟨F₀, by change Module.finrank ℝ (vectorSpan ℝ F₀.1) = _; rw [hspan, finrank_top]⟩, hx₀⟩

/-- Counterexample to `manuscript.tex:846` and Remark 1 item 3 (`manuscript.tex:857`): for the
degenerate metric `g = diag(0, 1)` on `ℝ²` and full-rank `L = I₂`, two adjacent chambers sharing
the boundary `{x₀ = 0, x₁ > 0}` have identical pullback metric matrices `diag(0, 1)`. -/
theorem erratum_relu_adjacent_chambers_equal_pullback_degenerate :
    let L : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    ∃ F₁ F₂ : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
      p₁ ∈ F₁.1.1 ∧ p₂ ∈ F₂.1.1 ∧
      (HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 0 ≠
        HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 0) ∧
      (HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 1 =
        HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 1) ∧
      (WithLp.toLp 2 ![0, 1] ∈ closure F₁.1.1 ∩ closure F₂.1.1) ∧
      (∀ (hp₁' : p₁ ∈ layerChamberOpens L 0 F₁) (hp₂' : p₂ ∈ layerChamberOpens L 0 F₂),
        toMatrix (layerChamberPullback L 0 id contDiffOn_id degenerateDiag01Metric F₁) ⟨p₁, hp₁'⟩ =
          toMatrix (layerChamberPullback L 0 id contDiffOn_id degenerateDiag01Metric F₂)
            ⟨p₂, hp₂'⟩) := by
  intro L p₁ p₂
  obtain ⟨F₁, hp₁⟩ := fullDim_quadrant_face p₁ (by simp [p₁]) (by simp [p₁])
  obtain ⟨F₂, hp₂⟩ := fullDim_quadrant_face p₂ (by simp [p₂]) (by simp [p₂])
  have hL : ∀ (p : EuclideanSpace ℝ (Fin 2)) (j : Fin 2), L.eval p.ofLp j = p j := fun p j ↦ by
    simp [L, NeuralNetwork.AffineLayer.eval_apply]
  have hs₁ := congrFun (HyperplaneArrangement.signOfFace_eq_signVector hp₁)
  have hs₂ := congrFun (HyperplaneArrangement.signOfFace_eq_signVector hp₂)
  have hdiff0 : HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 0 ≠
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 0 := by
    rw [hs₁ 0, hs₂ 0]; simp [HyperplaneArrangement.signVector_apply, p₁, p₂]
  have heq1 : HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 1 =
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 1 := by
    rw [hs₁ 1, hs₂ 1]; simp [HyperplaneArrangement.signVector_apply, p₁, p₂]
  have hcl : WithLp.toLp 2 ![0, 1] ∈ closure F₁.1.1 ∩ closure F₂.1.1 := by
    have hmem_F1 : ∀ ε > 0, ε < 1 → WithLp.toLp 2 ![ε, 1] ∈ F₁.1.1 := fun ε hε _ ↦ by
      have hsub := HyperplaneArrangement.faceOfSign_signOfFace (layerArrangement L 0) F₁.1
      rw [← hsub, HyperplaneArrangement.mem_faceOfSign_iff]
      ext j
      rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, hL, hs₁ j,
        HyperplaneArrangement.signVector_apply, eval_layerArrangement, hL]
      fin_cases j <;> simp [p₁, sign_pos hε]
    have hmem_F2 : ∀ ε > 0, ε < 1 → WithLp.toLp 2 ![-ε, 1] ∈ F₂.1.1 := fun ε hε _ ↦ by
      have hsub := HyperplaneArrangement.faceOfSign_signOfFace (layerArrangement L 0) F₂.1
      rw [← hsub, HyperplaneArrangement.mem_faceOfSign_iff]
      ext j
      rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, hL, hs₂ j,
        HyperplaneArrangement.signVector_apply, eval_layerArrangement, hL]
      fin_cases j <;> simp [p₂, sign_neg (neg_lt_zero.2 hε)]
    refine ⟨Metric.mem_closure_iff.2 fun δ hδ ↦ ?_, Metric.mem_closure_iff.2 fun δ hδ ↦ ?_⟩
    · refine ⟨WithLp.toLp 2 ![min (δ / 2) (1 / 2), 1],
        hmem_F1 _ (lt_min (half_pos hδ) (by norm_num)) (by linarith [min_le_right (δ / 2) (1 / 2)]),
        ?_⟩
      rw [dist_eq_norm]
      have hsub : WithLp.toLp 2 ![0, 1] - WithLp.toLp 2 ![min (δ / 2) (1 / 2), 1] =
          -(min (δ / 2) (1 / 2) • EuclideanSpace.single (0 : Fin 2) 1) := by
        ext j; fin_cases j <;> simp
      rw [hsub, norm_neg, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · refine ⟨WithLp.toLp 2 ![-(min (δ / 2) (1 / 2)), 1],
        hmem_F2 _ (lt_min (half_pos hδ) (by norm_num)) (by linarith [min_le_right (δ / 2) (1 / 2)]),
        ?_⟩
      rw [dist_eq_norm]
      have hsub : WithLp.toLp 2 ![0, 1] - WithLp.toLp 2 ![-(min (δ / 2) (1 / 2)), 1] =
          min (δ / 2) (1 / 2) • EuclideanSpace.single (0 : Fin 2) 1 := by
        ext j; fin_cases j <;> simp
      rw [hsub, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hfd₁ : fderiv ℝ (layerMap L (halfZeroAct 0 id)) p₁ = ContinuousLinearMap.id ℝ _ := by
    have hnhds : layerMap L (halfZeroAct 0 id) =ᶠ[𝓝 p₁] id := by
      filter_upwards [(faceOfDim_layerArrangement_isOpen_and_subset L 0 F₁).1.mem_nhds hp₁]
        with y hy
      ext j
      have hyj : 0 < y j := by
        have hsy := congrFun (HyperplaneArrangement.signOfFace_eq_signVector hy) j
        rw [hs₁ j, HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
          eval_layerArrangement, eval_layerArrangement, hL, hL, sub_zero, sub_zero] at hsy
        have hpj : SignType.sign (p₁ j) = 1 := by fin_cases j <;> simp [p₁]
        exact sign_eq_one_iff.1 (hsy.symm.trans hpj)
      rw [layerMap_apply, hL, halfZeroAct_of_gt hyj]; rfl
    rw [hnhds.fderiv_eq, fderiv_id]
  have hfd₂ : fderiv ℝ (layerMap L (halfZeroAct 0 id)) p₂ =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    have hnhds : layerMap L (halfZeroAct 0 id) =ᶠ[𝓝 p₂]
        fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      filter_upwards [(faceOfDim_layerArrangement_isOpen_and_subset L 0 F₂).1.mem_nhds hp₂]
        with y hy
      have hy0 : y 0 < 0 := by
        have hsy := congrFun (HyperplaneArrangement.signOfFace_eq_signVector hy) 0
        rw [hs₂ 0, HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
          eval_layerArrangement, eval_layerArrangement, hL, hL, sub_zero, sub_zero] at hsy
        have hp20 : SignType.sign (p₂ 0) = -1 := by simp [p₂]
        exact sign_eq_neg_one_iff.1 (hsy.symm.trans hp20)
      have hy1 : 0 < y 1 := by
        have hsy := congrFun (HyperplaneArrangement.signOfFace_eq_signVector hy) 1
        rw [hs₂ 1, HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
          eval_layerArrangement, eval_layerArrangement, hL, hL, sub_zero, sub_zero] at hsy
        have hp21 : SignType.sign (p₂ 1) = 1 := by simp [p₂]
        exact sign_eq_one_iff.1 (hsy.symm.trans hp21)
      ext j
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hj with rfl | rfl
      · rw [layerMap_apply, hL, halfZeroAct_of_le hy0.le]; simp
      · rw [layerMap_apply, hL, halfZeroAct_of_gt hy1]; simp
    have hclm : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := rfl
    rw [hnhds.fderiv_eq, hclm, ContinuousLinearMap.fderiv]
  refine ⟨F₁, F₂, hp₁, hp₂, hdiff0, heq1, hcl, fun hp₁' hp₂' ↦ ?_⟩
  ext i j
  rw [toMatrix_apply, toMatrix_apply, layerChamberPullback_form, layerChamberPullback_form,
    hfd₁, hfd₂]
  dsimp only [degenerateDiag01Metric]
  rw [Manifold.SingularRiemannianMetric.ofSimplified_form,
    Manifold.SingularRiemannianMetric.ofSimplified_form]
  change (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      ((EuclideanSpace.single i (1 : ℝ)) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((EuclideanSpace.single j (1 : ℝ)) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  fin_cases i <;> fin_cases j <;> simp

end Erratum1_ReluDimAndDegeneratePullback

section Erratum2_MonotoneCubicProof

/-- Counterexample to the proof step of `prop:1d-monotone-funct` (`manuscript.tex:592`):
`σ(x) = x^3` is smooth and strictly monotone (`Monotone`), `A x = x₀` is nonzero on `ℝ²`,
`σ'(A 0) = 0`, yet `σ'` vanishes on no neighborhood of `0` and the fiber `{q | σ(A q) = σ(A 0)}`
equals `Ker(A)` of dimension `1 = 2 - 1` (containing no open ball). -/
theorem erratum_monotone_prop_proof_cubic :
    let σ : ℝ → ℝ := fun x ↦ x ^ 3
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    ContDiff ℝ ⊤ σ ∧ Monotone σ ∧ A ≠ 0 ∧ deriv σ (A 0) = 0 ∧
      (∀ ε > 0, ∃ y ∈ Metric.ball (A 0) ε, deriv σ y ≠ 0) ∧
      ((σ ∘ A) ⁻¹' {(σ ∘ A) 0} = (LinearMap.ker A : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Module.finrank ℝ (LinearMap.ker A) = 1 ∧
        ¬ ∃ (q : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
          0 < r ∧ Metric.ball q r ⊆ (σ ∘ A) ⁻¹' {(σ ∘ A) 0}) := by
  intro σ A
  have hcd : ContDiff ℝ ⊤ σ := contDiff_id.pow 3
  have hmono : Monotone σ := fun x y hxy ↦ by
    change x ^ 3 ≤ y ^ 3
    exact (Odd.pow_le_pow (by decide : Odd 3)).2 hxy
  have hA : A ≠ 0 := fun h ↦ by
    have h1 := LinearMap.congr_fun h (EuclideanSpace.single 0 1); simp [A] at h1
  have hderiv : ∀ x : ℝ, deriv σ x = 3 * x ^ 2 := fun x ↦ by
    simp [σ]
  have hfib : (σ ∘ A) ⁻¹' {(σ ∘ A) 0} = (LinearMap.ker A : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext q
    simp [σ, A, pow_eq_zero_iff]
  have hker : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    simpa using finrank_ker_eq_sub_one hA
  refine ⟨hcd, hmono, hA, by simp [A, hderiv], fun ε hε ↦ ⟨ε / 2, ?_, ?_⟩, hfib, hker, ?_⟩
  · simp only [A, map_zero, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · rw [hderiv]; positivity
  · rintro ⟨q, r, hr, hsub⟩
    have hq : q + (r / 2) • EuclideanSpace.single (0 : Fin 2) 1 ∈ Metric.ball q r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
        norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hq0 : q ∈ Metric.ball q r := Metric.mem_ball_self hr
    have h1 := hsub hq; have h2 := hsub hq0
    rw [hfib, SetLike.mem_coe, LinearMap.mem_ker] at h1 h2
    have h3 : A (q + (r / 2) • EuclideanSpace.single (0 : Fin 2) 1) - A q = 0 := by
      rw [h1, h2, sub_self]
    simp [A] at h3
    linarith

end Erratum2_MonotoneCubicProof

section Erratum3_LeakyReluNonMonotone

/-- Counterexample to `example:leaky_pullback` (`manuscript.tex:634`) and Sec. 6.1
(`manuscript.tex:1032, 1062`): negative slope `-0.1` (`leakyReluEx`) and `-0.01` violate
monotonicity, equate `(-10, 0, 0)` and `(1, 0, 0)` in the fiber `f = 1`, yet no continuous path in
the fiber connects them and their pullback matrices differ (`0.01 ≠ 1`). -/
theorem erratum_leaky_relu_nonmonotone :
    ¬ Monotone leakyReluEx ∧ ¬ Antitone leakyReluEx ∧
    ¬ Monotone (leakyRelu (-0.01)) ∧
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-10, 0, 0]
    let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    p ∈ leakyExNegRegion ∧ q ∈ leakyExPosRegion ∧
    (leakyReluEx ∘ leakyExLinear) p = 1 ∧ (leakyReluEx ∘ leakyExLinear) q = 1 ∧
    (¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (leakyReluEx ∘ leakyExLinear) (γ s) = 1) ∧
    (∀ (hp : p ∈ leakyExNegRegion) (hq : q ∈ leakyExPosRegion),
      toMatrix leakyExPullbackNeg ⟨p, hp⟩ ≠ toMatrix leakyExPullbackPos ⟨q, hq⟩) := by
  refine ⟨fun hm ↦ ?_, fun ha ↦ ?_, fun hm2 ↦ ?_, ?_⟩
  · have h := hm (show (-10 : ℝ) ≤ 0 by norm_num)
    rw [leakyReluEx_def, leakyReluEx_def] at h
    norm_num at h
  · have h := ha (show (0 : ℝ) ≤ 1 by norm_num)
    rw [leakyReluEx_def, leakyReluEx_def] at h
    norm_num at h
  · have h := hm2 (show (-100 : ℝ) ≤ 0 by norm_num)
    rw [leakyRelu_def, leakyRelu_def] at h
    norm_num at h
  · intro p q
    have hp_lin_val : leakyExLinear p = -10 := by
      rw [leakyExLinear_apply]; simp [p]
    have hq_lin_val : leakyExLinear q = 1 := by
      rw [leakyExLinear_apply]; simp [q]
    have hp_neg : p ∈ leakyExNegRegion := by
      rw [mem_leakyExNegRegion_iff, hp_lin_val]; norm_num
    have hq_pos : q ∈ leakyExPosRegion := by
      rw [mem_leakyExPosRegion_iff, hq_lin_val]; norm_num
    have hp_val : (leakyReluEx ∘ leakyExLinear) p = 1 := by
      change leakyReluEx (leakyExLinear p) = 1
      rw [hp_lin_val, leakyReluEx_def]; norm_num
    have hq_val : (leakyReluEx ∘ leakyExLinear) q = 1 := by
      change leakyReluEx (leakyExLinear q) = 1
      rw [hq_lin_val, leakyReluEx_def]; norm_num
    have hno_path : ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (leakyReluEx ∘ leakyExLinear) (γ s) = 1 := by
      rintro ⟨γ, hγ_cont, h0, h1, hconst⟩
      have hψ : ContinuousOn (leakyExLinear ∘ γ) (Icc 0 1) :=
        leakyExLinear.toContinuousLinearMap.continuous.comp_continuousOn hγ_cont
      have hp_lin : (leakyExLinear ∘ γ) 0 = -10 := by
        change leakyExLinear (γ 0) = -10; rw [h0, hp_lin_val]
      have hq_lin : (leakyExLinear ∘ γ) 1 = 1 := by
        change leakyExLinear (γ 1) = 1; rw [h1, hq_lin_val]
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one hψ
        (show (0 : ℝ) ∈ Icc ((leakyExLinear ∘ γ) 0) ((leakyExLinear ∘ γ) 1) from
          ⟨by rw [hp_lin]; norm_num, by rw [hq_lin]; norm_num⟩)
      have hv := hconst s hs
      change leakyReluEx ((leakyExLinear ∘ γ) s) = 1 at hv
      rw [hs0, leakyReluEx_def] at hv
      norm_num at hv
    have hmat_ne : ∀ (hp : p ∈ leakyExNegRegion) (hq : q ∈ leakyExPosRegion),
        toMatrix leakyExPullbackNeg ⟨p, hp⟩ ≠ toMatrix leakyExPullbackPos ⟨q, hq⟩ := fun hp hq ↦ by
      rw [(leakyExPullbackNeg_toMatrix hp).1, (leakyExPullbackPos_toMatrix hq).1]
      intro h0
      have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h0
      norm_num at h00
    exact ⟨hp_neg, hq_pos, hp_val, hq_val, hno_path, hmat_ne⟩

end Erratum3_LeakyReluNonMonotone

section Erratum4_ResidualBlockAssumptions

/-- Concrete 1-layer residual block `x ↦ (-x) + x` on `ℝ`, whose inner map `x ↦ -x` is a `C^∞`
diffeomorphism/submersion onto `ℝ` satisfying all Assumptions 1–2. -/
def erratumNegIdResBlock : ResidualBlock ℝ where
  dom := Set.univ
  outDom := Set.univ
  branch := .single isOpen_univ isOpen_univ (fun x : ℝ ↦ -x) contDiff_neg.contDiffOn
    (mapsTo_univ _ _)

/-- Counterexample to Section 4.2 (`eq:residual_block`, `manuscript.tex:465–470`): `(Id, Id)` is
neither a submersion nor surjective onto `ℝ × ℝ`, and `erratumNegIdResBlock` has inner map `-id`
satisfying Assumptions 1–2 while its residual sum `(-id) + id = 0` is neither a submersion nor
surjective onto `ℝ`. -/
theorem erratum_residual_block_assumptions :
    ¬ IsSubmersionOnOpen Set.univ (dupDiag : ℝ → ℝ × ℝ) ∧
    (dupDiag : ℝ → ℝ × ℝ) '' Set.univ ≠ Set.univ ∧
    IsSubmersionOnOpen Set.univ (fun x : ℝ ↦ -x) ∧
    (fun x : ℝ ↦ -x) '' Set.univ = Set.univ ∧
    ¬ IsSubmersionOnOpen Set.univ erratumNegIdResBlock.eval ∧
    erratumNegIdResBlock.eval '' Set.univ ≠ Set.univ := by
  have hdup_not_sub : ¬ IsSubmersionOnOpen Set.univ (dupDiag : ℝ → ℝ × ℝ) := fun h ↦ by
    obtain ⟨v, hv⟩ :=
      ((isSubmersionOnOpen_iff_surjective_fderiv (dupDiag : ℝ → ℝ × ℝ)).1 h).2 0 (mem_univ 0)
        (0, 1)
    have hfd : fderiv ℝ (dupDiag : ℝ → ℝ × ℝ) 0 =
        (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.prodMk (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
        |>.fderiv
    rw [hfd] at hv
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    simp at h1 h2; linarith
  have hdup_not_img : (dupDiag : ℝ → ℝ × ℝ) '' Set.univ ≠ Set.univ := fun h ↦ by
    have hmem : (0, 1) ∈ (dupDiag : ℝ → ℝ × ℝ) '' Set.univ := by rw [h]; exact mem_univ _
    obtain ⟨x, -, hx⟩ := hmem
    have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
    rw [dupDiag_def] at h1 h2; linarith
  have hneg_sub : IsSubmersionOnOpen Set.univ (fun x : ℝ ↦ -x) :=
    (isSubmersionOnOpen_iff_surjective_fderiv (fun x : ℝ ↦ -x)).2
      ⟨contDiff_neg.contDiffOn, fun x _ y ↦ by
        have hfd : fderiv ℝ (fun z : ℝ ↦ -z) x = -ContinuousLinearMap.id ℝ ℝ :=
          (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.neg.fderiv
        rw [hfd]
        exact ⟨-y, by simp⟩⟩
  have hneg_img : (fun x : ℝ ↦ -x) '' Set.univ = Set.univ :=
    image_univ_of_surjective neg_surjective
  have heval0 : erratumNegIdResBlock.eval = (0 : ℝ → ℝ) := funext fun x ↦ by
    rw [ResidualBlock.eval_def, ResidualBlock.branchEval_def]
    change (SmoothBranchChain.single isOpen_univ isOpen_univ (fun z : ℝ ↦ -z)
      contDiff_neg.contDiffOn (mapsTo_univ _ _)).eval x + x = 0
    rw [SmoothBranchChain.eval_single]
    exact neg_add_cancel x
  have heval_not_sub : ¬ IsSubmersionOnOpen Set.univ erratumNegIdResBlock.eval := fun h ↦ by
    obtain ⟨v, hv⟩ :=
      ((isSubmersionOnOpen_iff_surjective_fderiv erratumNegIdResBlock.eval).1 h).2 0
        (mem_univ 0) 1
    rw [heval0] at hv
    simp at hv
  have heval_not_img : erratumNegIdResBlock.eval '' Set.univ ≠ Set.univ := fun h ↦ by
    have hmem : (1 : ℝ) ∈ erratumNegIdResBlock.eval '' Set.univ := by rw [h]; exact mem_univ _
    obtain ⟨x, -, hx⟩ := hmem
    rw [heval0] at hx; simp at hx
  exact ⟨hdup_not_sub, hdup_not_img, hneg_sub, hneg_img, heval_not_sub, heval_not_img⟩

end Erratum4_ResidualBlockAssumptions

section Erratum5_Relu32Matrices

/-- Literal `h(V₂)` matrix printed in `manuscript.tex:808–812`. -/
def paperPrintedHV2 (A : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A 1 0 ^ 2 + A 1 1 ^ 2, A 1 0 * A 1 1 + A 2 0 * A 2 1;
     A 1 0 * A 1 1 + A 2 0 * A 2 1, A 2 0 ^ 2 + A 2 1 ^ 2]

/-- Literal `h(V₆)` matrix printed in `manuscript.tex:834–838`. -/
def paperPrintedHV6 (A : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A 0 0 ^ 2 + A 0 1 ^ 2, A 0 0 * A 0 1 + A 1 0 * A 1 1;
     A 0 0 * A 0 1 + A 1 0 * A 1 1, A 1 0 ^ 2 + A 1 1 ^ 2]

/-- Counterexample to Section 5.3 (`manuscript.tex:808–812, 834–838`): full-rank `3 × 2` matrix
`A₀` and bias `b₀` witnessing nonempty `V₂` and `V₆` where the true pullback matrices
`relu32Pullback` disagree with `paperPrintedHV2` and `paperPrintedHV6` on both diagonal entries. -/
theorem erratum_relu32_pullback_V2_V6 :
    let A₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 2; 0, 1; 3, 0]
    let b₀ : Fin 3 → ℝ := ![-10, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p₆ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 10]
    Function.Injective A₀.mulVec ∧
    ∃ (hp₂ : p₂ ∈ relu32Region2 A₀ b₀) (hp₆ : p₆ ∈ relu32Region6 A₀ b₀),
      toMatrix (relu32Pullback A₀ b₀ ![false, true, true]) ⟨p₂, hp₂⟩ ≠ paperPrintedHV2 A₀ ∧
      toMatrix (relu32Pullback A₀ b₀ ![true, true, false]) ⟨p₆, hp₆⟩ ≠ paperPrintedHV6 A₀ := by
  intro A₀ b₀ p₂ p₆
  have hinj : Function.Injective A₀.mulVec := fun u v huv ↦ by
    have h1 : u 1 = v 1 := by
      simpa [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 1
    have h2 : 3 * u 0 = 3 * v 0 := by
      simpa [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun huv 2
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · linarith
    · exact h1
  have hp₂ : p₂ ∈ relu32Region2 A₀ b₀ := fun j ↦ by
    fin_cases j <;> first | (simp [A₀, b₀, p₂]; done) | (simp [A₀, b₀, p₂]; norm_num)
  have hp₆ : p₆ ∈ relu32Region6 A₀ b₀ := fun j ↦ by
    fin_cases j <;> first | (simp [A₀, b₀, p₆]; done) | (simp [A₀, b₀, p₆]; norm_num)
  have hV2_ne :
      toMatrix (relu32Pullback A₀ b₀ ![false, true, true]) ⟨p₂, hp₂⟩ ≠ paperPrintedHV2 A₀ := by
    rw [(relu32Pullback_toMatrix_regions A₀ b₀ p₂).2.1 hp₂]
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [A₀, paperPrintedHV2] at h00; norm_num at h00
  have hV6_ne :
      toMatrix (relu32Pullback A₀ b₀ ![true, true, false]) ⟨p₆, hp₆⟩ ≠ paperPrintedHV6 A₀ := by
    rw [(relu32Pullback_toMatrix_regions A₀ b₀ p₆).2.2.2.2.2.1 hp₆]
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [A₀, paperPrintedHV6] at h00
  exact ⟨hinj, hp₂, hp₆, hV2_ne, hV6_ne⟩

end Erratum5_Relu32Matrices

section Erratum6_JumpBranchCondition

/-- Counterexample to `sec:jump` (`manuscript.tex:949–956`): the literal piecewise formula with
third branch `x < a` admits no satisfying function `σ : ℝ → ℝ` whenever `α ≠ β`, whereas the
repaired `jumpAct` (`if x < a then α else if x ≤ b then h₁ x else β`) is well-defined and
monotone. -/
theorem erratum_jump_branch_condition :
    ¬ (∃ σ : ℝ → ℝ, (∀ x < (0 : ℝ), σ x = 0) ∧ (∀ x ∈ Icc (0 : ℝ) 1, σ x = x) ∧
      (∀ x < (0 : ℝ), σ x = 1)) ∧
    (Monotone (jumpAct 0 1 0 1 id) ∧ jumpAct 0 1 0 1 id (-1) = 0 ∧
      jumpAct 0 1 0 1 id (1 / 2) = 1 / 2 ∧ jumpAct 0 1 0 1 id 2 = 1) := by
  refine ⟨?_, (monotone_jumpAct zero_lt_one le_rfl le_rfl
      (strictMono_id.strictMonoOn _)).1, ?_, ?_, ?_⟩
  · rintro ⟨σ, h1, _, h3⟩
    have ha := h1 (-1) (by norm_num)
    have hb := h3 (-1) (by norm_num)
    linarith
  · exact jumpAct_of_lt (by norm_num)
  · exact jumpAct_of_mem_Icc ⟨by norm_num, by norm_num⟩
  · exact jumpAct_of_gt zero_le_one (by norm_num)

end Erratum6_JumpBranchCondition

section Erratum7_MaxPoolingContinuity

lemma erratum_maxPool2D_hR : ∀ α : Fin 1, α.1 * 2 + 2 ≤ 2 := by intro α; fin_cases α; decide
lemma erratum_maxPool2D_hC : ∀ β : Fin 1, β.1 * 2 + 2 ≤ 2 := by intro β; fin_cases β; decide

/-- Counterexample to `remark:pooling` (`manuscript.tex:441`): 2D max pooling is globally
Lipschitz continuous everywhere on Euclidean space (instantiated on `2 × 2 → 1 × 1`), though it
fails Fréchet differentiability at `0` along tie diagonals. -/
theorem erratum_maxPool2D_continuous :
    Continuous (maxPool2D erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two) ∧
    Continuous (maxPool2DEuclid erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two) ∧
    LipschitzWith 1
      (maxPool2DEuclid erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two) ∧
    ¬ DifferentiableAt ℝ
      (maxPool2DEuclid erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two) 0 := by
  have hlip : LipschitzWith 1
      (maxPool2DEuclid erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two) := by
    simpa using lipschitzWith_maxPool2DEuclid
      erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two
  refine ⟨continuous_maxPool2D _ _ zero_lt_two zero_lt_two,
    continuous_maxPool2DEuclid _ _ zero_lt_two zero_lt_two, hlip, fun hd ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦
    maxPool2DEuclid erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two
      (t • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ)) 0
  have hf_eq : f = fun t : ℝ ↦ max t 0 := funext fun t ↦ by
    dsimp [f]
    rw [maxPool2DEuclid_def]
    have hidx : (0 : Fin (1 * 1)) = flattenIndex 1 1 (0, 0) := Fin.ext rfl
    rw [hidx, flattenMatrixEquiv_apply, maxPool2D_apply]
    have hidx2 : ∀ i j : Fin 2, flattenIndex 2 2 (i, j) = (0 : Fin (2 * 2)) ↔ i = 0 ∧ j = 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    have hmem : ∀ i j : Fin 2,
        (flattenMatrixEquiv 2 2).symm
            (t • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ)) i j =
          if i = 0 ∧ j = 0 then t else 0 := fun i j ↦ by
      rw [flattenMatrixEquiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [PiLp.single_apply, hidx2]; split_ifs <;> simp
    refine le_antisymm (Finset.sup'_le _ _ fun ij _ ↦ ?_) (max_le ?_ ?_)
    · rw [hmem]; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have ht0 : t = (flattenMatrixEquiv 2 2).symm
          (t • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ)) 0 0 := by rw [hmem]; simp
      refine (le_of_eq ht0).trans ?_
      exact Finset.le_sup'
        (fun ij : Fin 2 × Fin 2 ↦ (flattenMatrixEquiv 2 2).symm
          (t • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ))
          ⟨(0 : Fin 1).1 * 2 + ij.1.1, by omega⟩
          ⟨(0 : Fin 1).1 * 2 + ij.2.1, by omega⟩)
        (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))
    · have hz0 : (0 : ℝ) = (flattenMatrixEquiv 2 2).symm
          (t • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ)) 0 1 := by rw [hmem]; simp
      refine (le_of_eq hz0).trans ?_
      exact Finset.le_sup'
        (fun ij : Fin 2 × Fin 2 ↦ (flattenMatrixEquiv 2 2).symm
          (t • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ))
          ⟨(0 : Fin 1).1 * 2 + ij.1.1, by omega⟩
          ⟨(0 : Fin 1).1 * 2 + ij.2.1, by omega⟩)
        (Finset.mem_univ ((0, 1) : Fin 2 × Fin 2))
  have hd0 : DifferentiableAt ℝ
      (maxPool2DEuclid erratum_maxPool2D_hR erratum_maxPool2D_hC zero_lt_two zero_lt_two)
      ((0 : ℝ) • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ)) := by
    simpa [zero_smul] using hd
  have hline : DifferentiableAt ℝ
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin (2 * 2)) (1 : ℝ)) 0 :=
    (differentiableAt_id (𝕜 := ℝ)).smul_const _
  have hcomp := hd0.comp (0 : ℝ) hline
  have hfd : DifferentiableAt ℝ f 0 := by
    simpa [f, Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (1 * 1))).differentiableAt.comp (0 : ℝ) hcomp
  rw [hf_eq] at hfd
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ max t 0) 1 (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ max_eq_left ht)
      (mem_Ici.2 le_rfl)
  have h0 : HasDerivWithinAt (fun t : ℝ ↦ max t 0) 0 (Iic (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ max_eq_right ht)
      (mem_Iic.2 le_rfl)
  have hc1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hfd.hasDerivAt.hasDerivWithinAt h1
  have hc0 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Iic 0) hfd.hasDerivAt.hasDerivWithinAt h0
  linarith

end Erratum7_MaxPoolingContinuity

end

end Papers.arxiv_2404_06104
