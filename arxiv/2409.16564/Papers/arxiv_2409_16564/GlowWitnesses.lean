module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.WaveAndMapDefs
public import Papers.arxiv_2409_16564.GlowModel

/-!
# Concrete Coercive and Non-Coercive ReLU Glow Witnesses

Establishes closed-form regularizer formulas, continuity, and coercivity or non-coercivity
properties for concrete ReLU Glow normalizing flows on `EuclideanSpace ℝ (Fin 2)` from Chao Wang
and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic tomography*
(`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`, Sections `sec:glow`, `sec:3.2`,
`sec:3.3`):

1. **Coercive unit-shift witness**: closed-form regularizer, continuity, and global coercivity of
   `GlowFlow.coerciveExample`.
2. **Non-coercive two-step ReLU witness**: ray formula along `t ↦ (log t * exp (-t), t)`,
   divergence to `-∞` as `t → +∞`, failure of boundedness below, and failure of coercivity for
   `GlowFlow.nonCoerciveExample`.
3. **Positively bounded coercive scaling witness**: `posScaledGlowFlow`, whose ReLU regularizer
   equals `(1 / 8) * ‖x‖^2 + 2 * log 2 ≥ 2 * log 2 > 0`, is continuous, and is coercive.

## Main declarations

* `Papers.arxiv_2409_16564.GlowFlow.coerciveExample_regularizer`,
  `Papers.arxiv_2409_16564.GlowFlow.continuous_coerciveExample_regularizer`,
  `Papers.arxiv_2409_16564.GlowFlow.isCoercive_coerciveExample_regularizer`,
  `Papers.arxiv_2409_16564.GlowFlow.nonCoerciveExample_regularizer_ray`,
  `Papers.arxiv_2409_16564.GlowFlow.tendsto_nonCoerciveExample_regularizer_ray`,
  `Papers.arxiv_2409_16564.GlowFlow.not_bddBelow_nonCoerciveExample_regularizer`,
  `Papers.arxiv_2409_16564.GlowFlow.not_isCoercive_nonCoerciveExample_regularizer`.
* `Papers.arxiv_2409_16564.posScaledActNorm`,
  `Papers.arxiv_2409_16564.posScaledActNorm_def`,
  `Papers.arxiv_2409_16564.zeroCouplingNet`,
  `Papers.arxiv_2409_16564.zeroCouplingNet_def`,
  `Papers.arxiv_2409_16564.posScaledStep`,
  `Papers.arxiv_2409_16564.posScaledStep_def`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow_def`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow_toHomeomorph`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow_logDet`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow_regularizer`,
  `Papers.arxiv_2409_16564.continuous_posScaledGlowFlow_regularizer`,
  `Papers.arxiv_2409_16564.isCoercive_posScaledGlowFlow_regularizer`,
  `Papers.arxiv_2409_16564.posScaledGlowFlow_regularizer_ge`.

## Source correspondence

* `sec:glow`, `eq:NF-consist-of`, `eq:step-flow`: concrete instantiations of the multi-step ReLU
  Glow normalizing flow architecture.
* `sec:3.2`, `sec:3.3`: concrete Glow witnesses instantiating coercive regularizers for
  well-posedness and positively lower-bounded coercive regularizers for parameter selection.

## Formalization notes

Although `sec:3.2` of `glow_3rd_clean.tex` treats Glow regularizers as coercive and tending to
`+∞`, `GlowFlow.nonCoerciveExample` (formalized in
`GlowFlow.not_isCoercive_nonCoerciveExample_regularizer` and
`GlowFlow.not_bddBelow_nonCoerciveExample_regularizer`) demonstrates that a two-step ReLU Glow
flow need not be coercive or bounded below (`Papers/arxiv_2409_16564/README.md`).
-/

public section

namespace Papers.arxiv_2409_16564

open Filter Metric PaperLib Set
open scoped Real Topology

section GlowWitnesses

namespace GlowFlow

/-- Exact regularizer formula for `GlowFlow.coerciveExample`:
`coerciveExample.regularizer continuous_relu x = 1 / 2 * ((x 0 + 1) ^ 2 + (x 1) ^ 2)`. -/
theorem coerciveExample_regularizer (x : EuclideanSpace ℝ (Fin 2)) :
    coerciveExample.regularizer NeuralNetwork.continuous_relu x =
      (1 / 2 : ℝ) * ((x 0 + 1) ^ 2 + (x 1) ^ 2) := by
  rw [regularizer_def, coerciveExample_toHomeomorph, coerciveExample_logDet, sub_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Continuity of `coerciveExample.regularizer NeuralNetwork.continuous_relu`. -/
theorem continuous_coerciveExample_regularizer :
    Continuous (coerciveExample.regularizer NeuralNetwork.continuous_relu) := by
  have hfun : coerciveExample.regularizer NeuralNetwork.continuous_relu =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((x 0 + 1) ^ 2 + (x 1) ^ 2) :=
    funext coerciveExample_regularizer
  rw [hfun]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  exact continuous_const.mul (((h0.add continuous_const).pow 2).add (h1.pow 2))

/-- Global coercivity of `coerciveExample.regularizer NeuralNetwork.continuous_relu` along the
cocompact filter. -/
theorem isCoercive_coerciveExample_regularizer :
    IsCoercive (coerciveExample.regularizer NeuralNetwork.continuous_relu) := by
  rw [isCoercive_iff]
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [e0]
  have hlower : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖x‖ →
      (1 / 2 : ℝ) * (‖x‖ - 1) ^ 2 ≤
        coerciveExample.regularizer NeuralNetwork.continuous_relu x := by
    intro x hx
    have hvec : WithLp.toLp 2 ![x 0 + 1, x 1] = x + e0 := by
      ext i
      fin_cases i <;> simp [e0]
    have htri : ‖x‖ - 1 ≤ ‖WithLp.toLp 2 ![x 0 + 1, x 1]‖ := by
      rw [hvec, ← he0_norm]
      have hsub := norm_sub_le (x + e0) e0
      rw [add_sub_cancel_right] at hsub
      linarith
    have hsq : (‖x‖ - 1) ^ 2 ≤ ‖WithLp.toLp 2 ![x 0 + 1, x 1]‖ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx) htri 2
    rw [coerciveExample_regularizer]
    have hnorm : ‖WithLp.toLp 2 ![x 0 + 1, x 1]‖ ^ 2 = (x 0 + 1) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    rw [← hnorm]
    linarith
  have hquad : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - 1) ^ 2) atTop atTop := by
    have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hsq : Tendsto (fun r : ℝ ↦ (r - 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
    exact hsq.const_mul_atTop (by norm_num)
  have hnorm_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (‖x‖ - 1) ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    hquad.comp tendsto_norm_cocompact_atTop
  refine tendsto_atTop_mono' _ ?_ hnorm_tend
  have hev :=
    (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))).eventually
      (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hev] with x hx
  exact hlower x hx

/-- Exact regularizer formula for `GlowFlow.nonCoerciveExample` along the ray
`t ↦ (log t * exp (-t), t)` for `1 ≤ t`. -/
theorem nonCoerciveExample_regularizer_ray {t : ℝ} (ht : 1 ≤ t) :
    nonCoerciveExample.regularizer NeuralNetwork.continuous_relu
        (WithLp.toLp 2 ![Real.log t * Real.exp (-t), t]) =
      (1 / 2 : ℝ) * (1 + (Real.log t) ^ 2) - (t - Real.log t) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log t * Real.exp (-t), t]
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hx0 : x 0 = Real.log t * Real.exp (-t) := rfl
  have hx1 : x 1 = t := rfl
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hinner : Real.exp |x 1| * x 0 = Real.log t := by
    rw [hx0, hx1, abs_of_nonneg ht0.le]
    calc
      Real.exp t * (Real.log t * Real.exp (-t))
          = Real.log t * (Real.exp t * Real.exp (-t)) := by ring
      _ = Real.log t * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = Real.log t := mul_one _
  have hfst : Real.exp (-|Real.exp |x 1| * x 0|) * x 1 = 1 := by
    rw [hinner, abs_of_nonneg hlog_nn, Real.exp_neg, Real.exp_log ht0, hx1,
      inv_mul_cancel₀ ht0.ne']
  rw [regularizer_def, nonCoerciveExample_toHomeomorph, nonCoerciveExample_logDet]
  change (1 / 2 : ℝ) *
      ‖WithLp.toLp 2 ![Real.exp (-|Real.exp |x 1| * x 0|) * x 1, Real.exp |x 1| * x 0]‖ ^ 2 -
      (|x 1| - |Real.exp |x 1| * x 0|) = _
  rw [hfst, hinner, abs_of_nonneg hlog_nn, hx1, abs_of_nonneg ht0.le,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Along the ray `t ↦ (log t * exp (-t), t)`, the regularizer of `GlowFlow.nonCoerciveExample`
diverges to `-∞` as `t → +∞`. -/
theorem tendsto_nonCoerciveExample_regularizer_ray :
    Tendsto (fun t : ℝ ↦
        nonCoerciveExample.regularizer NeuralNetwork.continuous_relu
          (WithLp.toLp 2 ![Real.log t * Real.exp (-t), t]))
      atTop atBot := by
  have hbound : ∀ t : ℝ, 256 ≤ t →
      nonCoerciveExample.regularizer NeuralNetwork.continuous_relu
          (WithLp.toLp 2 ![Real.log t * Real.exp (-t), t]) ≤
        (1 / 2 : ℝ) - 7 * √t := by
    intro t ht256
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 ≤ t := by linarith
    set u : ℝ := √(√t)
    have hu4_eq : u ^ 4 = t := by
      have hsq : u ^ 2 = √t := Real.sq_sqrt (Real.sqrt_nonneg t)
      calc
        u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (√t) ^ 2 := by rw [hsq]
        _ = t := Real.sq_sqrt ht0
    have hu2 : 16 ≤ u ^ 2 := by
      have hle : (16 : ℝ) ^ 2 ≤ (u ^ 2) ^ 2 := by
        calc
          (16 : ℝ) ^ 2 = 256 := by norm_num
          _ ≤ t := ht256
          _ = u ^ 4 := hu4_eq.symm
          _ = (u ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg u]
    have hu4 : 4 ≤ u := by nlinarith [Real.sqrt_nonneg (√t)]
    have hu0 : 0 < u := by linarith
    have hlog_le : Real.log t ≤ 4 * u := by
      have h1 : Real.log t = 4 * Real.log u := by
        rw [← hu4_eq, Real.log_pow]
        norm_num
      have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
      linarith
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_sq : (Real.log t) ^ 2 ≤ 16 * u ^ 2 := by
      have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
      linarith
    have hu_sq : u ^ 2 = √t := Real.sq_sqrt (Real.sqrt_nonneg t)
    have hpoly : (1 / 2 : ℝ) * (1 + (Real.log t) ^ 2) - (t - Real.log t) ≤
        (1 / 2 : ℝ) - 7 * √t := by
      have hsub1 : (1 / 2 : ℝ) * (1 + (Real.log t) ^ 2) - (t - Real.log t) ≤
          (1 / 2 : ℝ) * (1 + 16 * u ^ 2) - (u ^ 4 - 4 * u) := by
        linarith [hlog_sq, hlog_le, hu4_eq]
      have hsub2 : (1 / 2 : ℝ) * (1 + 16 * u ^ 2) - (u ^ 4 - 4 * u) ≤
          (1 / 2 : ℝ) - 7 * u ^ 2 := by
        have hdiff : u ^ 4 - 15 * u ^ 2 - 4 * u ≥ 0 := by
          have h1 : u ^ 2 * (u ^ 2 - 16) ≥ 0 := mul_nonneg (sq_nonneg u) (by linarith)
          have h2 : u ^ 2 - 4 * u ≥ 0 := by nlinarith
          linarith
        linarith
      rw [← hu_sq]
      exact hsub1.trans hsub2
    exact (nonCoerciveExample_regularizer_ray ht1).le.trans hpoly
  have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) - 7 * √t) atTop atBot := by
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun t ht ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le ht)⟩
    have hmul : Tendsto (fun t : ℝ ↦ -(7 * √t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hsqrt.const_mul_atTop (by norm_num))
    simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hmul
  exact tendsto_atBot_mono' _ (eventually_ge_atTop (256 : ℝ) |>.mono hbound) hlim

/-- The regularizer of `GlowFlow.nonCoerciveExample` is unbounded below on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_bddBelow_nonCoerciveExample_regularizer :
    ¬ BddBelow (Set.range (nonCoerciveExample.regularizer NeuralNetwork.continuous_relu)) := by
  rintro ⟨m, hm⟩
  obtain ⟨t, ht⟩ :=
    (tendsto_nonCoerciveExample_regularizer_ray.eventually (eventually_lt_atBot m)).exists
  have hmem : nonCoerciveExample.regularizer NeuralNetwork.continuous_relu
      (WithLp.toLp 2 ![Real.log t * Real.exp (-t), t]) ∈
      Set.range (nonCoerciveExample.regularizer NeuralNetwork.continuous_relu) :=
    Set.mem_range_self _
  exact absurd (hm hmem) (not_le.mpr ht)

/-- `GlowFlow.nonCoerciveExample` is not coercive despite being a genuine 2-step ReLU Glow flow
on `ℝ^2`. -/
theorem not_isCoercive_nonCoerciveExample_regularizer :
    ¬ IsCoercive (nonCoerciveExample.regularizer NeuralNetwork.continuous_relu) := by
  intro hcoerc
  rw [isCoercive_iff] at hcoerc
  let ray : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![Real.log t * Real.exp (-t), t]
  have hnorm_ge : ∀ t : ℝ, 0 ≤ t → t ≤ ‖ray t‖ := fun t ht ↦ by
    have hsq : t ^ 2 ≤ ‖ray t‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h1 : ray t 1 = t := rfl
      rw [h1]
      linarith [sq_nonneg (ray t 0)]
    nlinarith [norm_nonneg (ray t)]
  have hray_cocompact : Tendsto ray atTop (cocompact (EuclideanSpace ℝ (Fin 2))) := by
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    filter_upwards [eventually_gt_atTop (max R 0)] with t ht
    apply hKs
    intro hmem
    have hball := hR hmem
    rw [mem_closedBall_zero_iff] at hball
    have ht0 : 0 ≤ t := (le_max_right R 0).trans ht.le
    have hRlt : R < t := (le_max_left R 0).trans_lt ht
    linarith [hnorm_ge t ht0]
  have htop : Tendsto (fun t ↦
      nonCoerciveExample.regularizer NeuralNetwork.continuous_relu (ray t)) atTop atTop :=
    hcoerc.comp hray_cocompact
  obtain ⟨t, ht_neg, ht_pos⟩ :=
    ((tendsto_nonCoerciveExample_regularizer_ray.eventually (eventually_lt_atBot 0)).and
      (htop.eventually (eventually_gt_atTop 0))).exists
  linarith

end GlowFlow

/-- Diagonal `ActNormLayer 2` with scale `1 / 2` and zero bias (`logDet = -2 * log 2`). -/
noncomputable def posScaledActNorm : ActNormLayer 2 where
  scale := fun _ ↦ (1 / 2 : ℝ)
  scale_ne_zero := fun _ ↦ by norm_num
  bias := fun _ ↦ 0

theorem posScaledActNorm_def :
    posScaledActNorm =
      { scale := fun _ ↦ (1 / 2 : ℝ)
        scale_ne_zero := fun _ ↦ by norm_num
        bias := fun _ ↦ 0 } := by rfl

/-- Three-layer coupling network with zero weights and biases, realizing `(0, 0)` on `Fin 1 → ℝ`.
-/
def zeroCouplingNet : ThreeLayerNet 1 1 1 where
  layer1 := ⟨0, 0⟩
  layer2 := ⟨0, 0⟩
  layer3 := ⟨0, 0⟩

theorem zeroCouplingNet_def :
    zeroCouplingNet = { layer1 := ⟨0, 0⟩, layer2 := ⟨0, 0⟩, layer3 := ⟨0, 0⟩ } := by rfl

/-- Single Glow step with `posScaledActNorm`, identity `1 × 1` convolution, and zero coupling. -/
noncomputable def posScaledStep : GlowStep 1 1 where
  h1 := 1
  h2 := 1
  squeeze := 1
  actNorm := posScaledActNorm
  invConv := InvConvLayer.idLayer 1 1
  coupling := ⟨zeroCouplingNet⟩
  splitPerm := 1

theorem posScaledStep_def :
    posScaledStep =
      { h1 := 1
        h2 := 1
        squeeze := 1
        actNorm := posScaledActNorm
        invConv := InvConvLayer.idLayer 1 1
        coupling := ⟨zeroCouplingNet⟩
        splitPerm := 1 } := by rfl

/-- Concrete 1-step `GlowFlow` on `EuclideanSpace ℝ (Fin 2)` realizing `x ↦ (1 / 2) • x`, whose
regularizer equals `(1 / 8 : ℝ) * ‖x‖ ^ 2 + 2 * Real.log 2`. -/
noncomputable def posScaledGlowFlow : GlowFlow 1 1 where
  steps := [posScaledStep]

theorem posScaledGlowFlow_def :
    posScaledGlowFlow = { steps := [posScaledStep] } := by rfl

private lemma zeroCouplingNet_eval (u : Fin 1 → ℝ) :
    (zeroCouplingNet.eval NeuralNetwork.relu u).1 0 = 0 ∧
      (zeroCouplingNet.eval NeuralNetwork.relu u).2 0 = 0 := by
  have h1 : zeroCouplingNet.layer1.eval u = 0 := by
    ext i; rw [NeuralNetwork.AffineLayer.eval_def]; simp [zeroCouplingNet]
  have h2 : NeuralNetwork.multidimAct NeuralNetwork.relu (0 : Fin 1 → ℝ) = 0 := by
    ext i; rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def]; simp
  have h3 : zeroCouplingNet.layer2.eval (0 : Fin 1 → ℝ) = 0 := by
    ext i; rw [NeuralNetwork.AffineLayer.eval_def]; simp [zeroCouplingNet]
  have h4 : zeroCouplingNet.layer3.eval (0 : Fin 1 → ℝ) = 0 := by
    ext i; rw [NeuralNetwork.AffineLayer.eval_def]; simp [zeroCouplingNet]
  have hreal : zeroCouplingNet.toANNChain.realize NeuralNetwork.relu u = 0 := by
    rw [ThreeLayerNet.toANNChain_def, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      h1, h2, h3, h2, h4]
  constructor
  · rw [ThreeLayerNet.eval_def]
    dsimp only
    rw [hreal]
    rfl
  · rw [ThreeLayerNet.eval_def]
    dsimp only
    rw [hreal]
    rfl

/-- Closed-form forward evaluation of `posScaledGlowFlow`: `x ↦ (1 / 2 : ℝ) • x`. -/
theorem posScaledGlowFlow_toHomeomorph (x : EuclideanSpace ℝ (Fin 2)) :
    posScaledGlowFlow.toHomeomorph NeuralNetwork.continuous_relu x = (1 / 2 : ℝ) • x := by
  rw [show posScaledGlowFlow = ⟨[posScaledStep]⟩ from rfl, GlowFlow.toHomeomorph_cons,
    Homeomorph.trans_apply, GlowFlow.toHomeomorph_nil, Homeomorph.refl_apply,
    GlowStep.toHomeomorph_apply, GlowStep.toCoordHomeomorph_apply,
    show posScaledStep.squeeze = 1 from rfl, show posScaledStep.splitPerm = 1 from rfl,
    show posScaledStep.actNorm = posScaledActNorm from rfl,
    show posScaledStep.invConv = InvConvLayer.idLayer 1 1 from rfl,
    show posScaledStep.coupling = ⟨zeroCouplingNet⟩ from rfl]
  ext i
  have hperm1 : ∀ v : Fin 2 → ℝ, Analysis.permLayerFun (1 : Equiv.Perm (Fin 2)) v = v :=
    fun v ↦ funext fun k ↦ Analysis.permLayerFun_def 1 v k
  rw [hperm1, InvConvLayer.idLayer_forward, hperm1]
  let y : Fin 2 → ℝ := posScaledActNorm.forward x.ofLp
  have hy0 : y 0 = (1 / 2 : ℝ) * x 0 := by
    dsimp only [y]; rw [ActNormLayer.forward_apply]; simp [posScaledActNorm]
  have hy1 : y 1 = (1 / 2 : ℝ) * x 1 := by
    dsimp only [y]; rw [ActNormLayer.forward_apply]; simp [posScaledActNorm]
  have hev := zeroCouplingNet_eval (splitSecond (halfC := 1) (spatial := 1) y)
  fin_cases i
  · change ({ net := zeroCouplingNet } : GlowCoupling 1 1 1 1).forward
        NeuralNetwork.relu y 0 = ((1 / 2 : ℝ) • x) 0
    rw [GlowCoupling.forward_def, joinHalves_of_lt _ _ (by decide : (0 : Fin 2).val < 1 * 1),
      splitFirst_apply]
    change Real.exp ((zeroCouplingNet.eval NeuralNetwork.relu
        (splitSecond (halfC := 1) (spatial := 1) y)).1 0) * y (Fin.castAdd (1 * 1) 0) +
      (zeroCouplingNet.eval NeuralNetwork.relu
        (splitSecond (halfC := 1) (spatial := 1) y)).2 0 = (1 / 2 : ℝ) * x 0
    rw [hev.1, hev.2, Real.exp_zero, one_mul, add_zero]; exact hy0
  · change ({ net := zeroCouplingNet } : GlowCoupling 1 1 1 1).forward
        NeuralNetwork.relu y 1 = ((1 / 2 : ℝ) • x) 1
    have hsplit2 : splitSecond (halfC := 1) (spatial := 1) y = fun _ ↦ y 1 := by
      ext j; fin_cases j; exact splitSecond_apply (halfC := 1) (spatial := 1) y 0
    rw [GlowCoupling.forward_def, joinHalves_of_le _ _ (by decide : 1 * 1 ≤ (1 : Fin 2).val),
      hsplit2]
    exact hy1

/-- Exact constant log-determinant `-2 * Real.log 2` of `posScaledGlowFlow`. -/
theorem posScaledGlowFlow_logDet (x : EuclideanSpace ℝ (Fin 2)) :
    posScaledGlowFlow.logDet NeuralNetwork.continuous_relu x = -2 * Real.log 2 := by
  rw [show posScaledGlowFlow = ⟨[posScaledStep]⟩ from rfl, GlowFlow.logDet_cons,
    GlowFlow.logDet_nil, add_zero, GlowStep.stepLogDet_def,
    show posScaledStep.squeeze = 1 from rfl,
    show posScaledStep.actNorm = posScaledActNorm from rfl,
    show posScaledStep.invConv = InvConvLayer.idLayer 1 1 from rfl, InvConvLayer.idLayer_logDet,
    add_zero]
  have hanLog : posScaledActNorm.logDet = -2 * Real.log 2 := by
    rw [ActNormLayer.logDet_def, Fin.sum_univ_two]
    have hlogHalf : Real.log |(1 / 2 : ℝ)| = -Real.log 2 := by
      rw [abs_of_pos (by norm_num), one_div, Real.log_inv]
    simp only [posScaledActNorm, hlogHalf]; ring
  have hcLog : posScaledStep.coupling.logDet NeuralNetwork.relu
      ((InvConvLayer.idLayer 1 1).forward
        (posScaledActNorm.forward (Analysis.permLayerFun 1 x.ofLp))) = 0 := by
    rw [GlowCoupling.logDet_def, Fin.sum_univ_one]; exact (zeroCouplingNet_eval _).1
  rw [hanLog, hcLog, add_zero]

/-- Exact closed-form regularizer of `posScaledGlowFlow`:
`(1 / 8 : ℝ) * ‖x‖ ^ 2 + 2 * Real.log 2`. -/
theorem posScaledGlowFlow_regularizer (x : EuclideanSpace ℝ (Fin 2)) :
    posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu x =
      (1 / 8 : ℝ) * ‖x‖ ^ 2 + 2 * Real.log 2 := by
  rw [GlowFlow.regularizer_def, posScaledGlowFlow_toHomeomorph, posScaledGlowFlow_logDet,
    norm_smul, Real.norm_of_nonneg (by norm_num)]; ring

/-- Continuity of `posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu`. -/
theorem continuous_posScaledGlowFlow_regularizer :
    Continuous (posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu) := by
  rw [show posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu =
    fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 8 : ℝ) * ‖x‖ ^ 2 + 2 * Real.log 2 from
      funext posScaledGlowFlow_regularizer]; fun_prop

/-- Coercivity of `posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu`. -/
theorem isCoercive_posScaledGlowFlow_regularizer :
    IsCoercive (posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu) := by
  rw [isCoercive_iff]
  have hfun : posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 8 : ℝ) * ‖x‖ ^ 2 + 2 * Real.log 2 :=
    funext posScaledGlowFlow_regularizer
  rw [hfun]
  have hquad : Tendsto (fun r : ℝ ↦ (1 / 8 : ℝ) * r ^ 2 + 2 * Real.log 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
  exact hquad.comp tendsto_norm_cocompact_atTop

/-- Strict positive lower bound `2 * Real.log 2 > 0` for `posScaledGlowFlow.regularizer`. -/
theorem posScaledGlowFlow_regularizer_ge (x : EuclideanSpace ℝ (Fin 2)) :
    2 * Real.log 2 ≤ posScaledGlowFlow.regularizer NeuralNetwork.continuous_relu x := by
  rw [posScaledGlowFlow_regularizer]; linarith [sq_nonneg ‖x‖]

end GlowWitnesses

end Papers.arxiv_2409_16564
