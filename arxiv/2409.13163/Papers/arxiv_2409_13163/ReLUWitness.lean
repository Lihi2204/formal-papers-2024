module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Leblanc, Aiky Rasolomanana, Marco
   Armenta, "Hidden Activations Are Not Enough: A General Approach to Neural Network
   Predictions", arXiv:2409.13163 (v1), https://arxiv.org/abs/2409.13163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13163.ReLUNetwork
public import Papers.arxiv_2409_13163.DecisionRegions
public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Positive-Scale ReLU Isomorphism Witness and `ValidInput` Sharpness

This module formalizes the Dinh et al. positive-scale ReLU isomorphism witness, joint
intended-domain non-vacuity check, and `ValidInput` sharpness counterexamples for
Leblanc, Rasolomanana, and Armenta (`arXiv:2409.13163v1`, Sections 1--4) under standard Lean
axioms:

- the Dinh et al. positive-scale ReLU (`Real.relu`) gauge transformation `mlpScaleGauge`,
  rescaled network `rescaleReLUNetwork`, explicit isomorphism `rescaleReLUNetworkIso`, and
  `IsIsomorphic` witness `isIsomorphic_rescaleReLUNetwork`;
- instantiation on a concrete non-degenerate 2-2-2 ReLU network `sampleReLUNetwork` demonstrating
  identical network functions and induced matrices alongside strictly different hidden activations
  and joint non-vacuity of `thm_M_0Measure` and `thm_convex`;
- a concrete 1-1-1 sharpness counterexample `nonValidCounterexampleNetwork` showing that omitting
  `ValidInput` invalidates both knowledge-map factorization (`thm_netfunc`) and both norm bounds
  of `thm_matrixNorm` (`‖·‖_∞` vs `‖·‖_max` and `‖vec(·)‖_1` vs `‖·‖_p` for all `1 ≤ p ≤ ∞`).

## Main declarations

- `Papers.arxiv_2409_13163.mlpScaleGauge`, `Papers.arxiv_2409_13163.rescaleReLUNetwork`,
  `Papers.arxiv_2409_13163.rescaleReLUNetworkIso`,
  `Papers.arxiv_2409_13163.isIsomorphic_rescaleReLUNetwork`,
  `Papers.arxiv_2409_13163.rescaleReLUNetwork_preActivation_hid`,
  `Papers.arxiv_2409_13163.rescaleReLUNetwork_activation_hid`
- `Papers.arxiv_2409_13163.sampleReLUNetwork`,
  `Papers.arxiv_2409_13163.sampleRescaledNetwork`,
  `Papers.arxiv_2409_13163.sampleReLUNetwork_joint_nonvacuity`
- `Papers.arxiv_2409_13163.nonValidCounterexampleNetwork`,
  `Papers.arxiv_2409_13163.thm_netfunc_sharp_of_not_validInput`,
  `Papers.arxiv_2409_13163.thm_matrixNorm_linfty_sharp_of_not_validInput`,
  `Papers.arxiv_2409_13163.thm_matrixNorm_lp_sharp_of_not_validInput`

## Source correspondence

- `main.tex` (`arXiv:2409.13163v1`), Section 1 (line 119),
  Section 2 (line 141), Section 3 (lines 181, 188), and Section 4 (lines 217--221, 275).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_13163

open MeasureTheory
open scoped BigOperators ENNReal Matrix

/-! ### Dinh et al. positive-scale ReLU isomorphism and concrete 2-2-2 witness -/

private noncomputable def posScaleEquiv (r : ℝ) (hr : 0 < r) : ℝ ≃ₗ[ℝ] ℝ where
  toFun z := r * z
  map_add' x y := mul_add r x y
  map_smul' a x := by
    simp only [smul_eq_mul, RingHom.id_apply]
    ring
  invFun z := r⁻¹ * z
  left_inv z := by simp [hr.ne']
  right_inv z := by simp [hr.ne']

/-- Positive-scale gauge transformation in `TauCeti.GaugeGroup ℝ (fun _ ↦ ℝ)` scaling hidden
neuron `.hid m` by `c m > 0` and acting as the identity on input and output neurons. -/
noncomputable def mlpScaleGauge {d h k : ℕ} (c : Fin h → ℝ) (hc : ∀ m : Fin h, 0 < c m) :
    TauCeti.GaugeGroup ℝ (fun _ : MLPVertex d h k ↦ ℝ)
  | .inp _ => LinearEquiv.refl ℝ ℝ
  | .hid m => posScaleEquiv (c m) (hc m)
  | .out _ => LinearEquiv.refl ℝ ℝ

/-- Evaluation of `mlpScaleGauge` on an input vertex `.inp i`. -/
@[simp]
theorem mlpScaleGauge_inp {d h k : ℕ} (c : Fin h → ℝ) (hc : ∀ m : Fin h, 0 < c m)
    (i : Fin d) (z : ℝ) : mlpScaleGauge (k := k) c hc (.inp i) z = z := by
  rfl

/-- Evaluation of `mlpScaleGauge` on a hidden vertex `.hid m`. -/
@[simp]
theorem mlpScaleGauge_hid {d h k : ℕ} (c : Fin h → ℝ) (hc : ∀ m : Fin h, 0 < c m)
    (m : Fin h) (z : ℝ) : mlpScaleGauge (d := d) (k := k) c hc (.hid m) z = c m * z := by
  rfl

/-- Evaluation of `mlpScaleGauge` on an output vertex `.out j`. -/
@[simp]
theorem mlpScaleGauge_out {d h k : ℕ} (c : Fin h → ℝ) (hc : ∀ m : Fin h, 0 < c m)
    (j : Fin k) (z : ℝ) : mlpScaleGauge (d := d) c hc (.out j) z = z := by
  rfl

/-- The positive-scale rescaled MLP network obtained by acting with `mlpScaleGauge c hc` on
`N.weights`. -/
noncomputable def rescaleReLUNetwork {d h k : ℕ} {hd : 0 < d} {hh : 0 < h} {hk : 0 < k}
    (N : NeuralNetwork (mlpNetworkQuiver hd hh hk)) (c : Fin h → ℝ)
    (hc : ∀ m : Fin h, 0 < c m) : NeuralNetwork (mlpNetworkQuiver hd hh hk) where
  weights := mlpScaleGauge (d := d) (k := k) c hc • N.weights
  act := N.act
  act_source := N.act_source
  act_sink := N.act_sink

/-- Weights of `rescaleReLUNetwork N c hc`. -/
@[simp]
theorem rescaleReLUNetwork_weights {d h k : ℕ} {hd : 0 < d} {hh : 0 < h} {hk : 0 < k}
    (N : NeuralNetwork (mlpNetworkQuiver hd hh hk)) (c : Fin h → ℝ)
    (hc : ∀ m : Fin h, 0 < c m) :
    (rescaleReLUNetwork N c hc).weights = mlpScaleGauge (d := d) (k := k) c hc • N.weights := by
  rfl

/-- Activations of `rescaleReLUNetwork N c hc` coincide with `N.act`. -/
@[simp]
theorem rescaleReLUNetwork_act {d h k : ℕ} {hd : 0 < d} {hh : 0 < h} {hk : 0 < k}
    (N : NeuralNetwork (mlpNetworkQuiver hd hh hk)) (c : Fin h → ℝ)
    (hc : ∀ m : Fin h, 0 < c m) :
    (rescaleReLUNetwork N c hc).act = N.act := by
  rfl

/-- Explicit `NeuralNetworkIso N (rescaleReLUNetwork N c hc)` constructed from
`TauCeti.RepSpace.isoOfSmulEq` for any ReLU MLP `N` and positive hidden scales `c`. -/
noncomputable def rescaleReLUNetworkIso {d h k : ℕ} {hd : 0 < d} {hh : 0 < h} {hk : 0 < k}
    (N : NeuralNetwork (mlpNetworkQuiver hd hh hk))
    (hAct : ∀ m : Fin h, N.act (.hid m) = Real.relu)
    (c : Fin h → ℝ) (hc : ∀ m : Fin h, 0 < c m) :
    NeuralNetworkIso N (rescaleReLUNetwork N c hc) where
  iso := TauCeti.RepSpace.isoOfSmulEq
    (mlpScaleGauge (d := d) (k := k) c hc) (rescaleReLUNetwork_weights N c hc).symm
  hom_source q hq := by
    rw [isSource_mlpVertex_iff hd hh] at hq
    rcases hq with ⟨i, rfl⟩
    rw [TauCeti.RepSpace.isoOfSmulEq_hom_app]
    rfl
  hom_sink q hq := by
    rw [isSink_mlpVertex_iff hh hk] at hq
    rcases hq with ⟨j, rfl⟩
    rw [TauCeti.RepSpace.isoOfSmulEq_hom_app]
    rfl
  comm_act q z := by
    rw [TauCeti.RepSpace.isoOfSmulEq_hom_app, rescaleReLUNetwork_act]
    cases q with
    | inp i => rfl
    | out j => rfl
    | hid m =>
      change (mlpScaleGauge (d := d) (k := k) c hc (.hid m)).toLinearMap (N.act (.hid m) z) =
        N.act (.hid m) ((mlpScaleGauge (d := d) (k := k) c hc (.hid m)).toLinearMap z)
      rw [LinearEquiv.coe_toLinearMap, mlpScaleGauge_hid, mlpScaleGauge_hid, hAct m,
        Real.relu_smul_of_nonneg (hc m).le z]

/-- Every ReLU MLP is isomorphic to its positive-scale gauge transform `rescaleReLUNetwork`. -/
theorem isIsomorphic_rescaleReLUNetwork {d h k : ℕ} {hd : 0 < d} {hh : 0 < h} {hk : 0 < k}
    (N : NeuralNetwork (mlpNetworkQuiver hd hh hk))
    (hAct : ∀ m : Fin h, N.act (.hid m) = Real.relu)
    (c : Fin h → ℝ) (hc : ∀ m : Fin h, 0 < c m) :
    IsIsomorphic N (rescaleReLUNetwork N c hc) :=
  (isIsomorphic_iff _ _).mpr ⟨rescaleReLUNetworkIso N hAct c hc⟩

/-- Rescaling hidden neuron `m` by `c m > 0` scales its hidden pre-activation by `c m`. -/
theorem rescaleReLUNetwork_preActivation_hid {d h k : ℕ} {hd : 0 < d} {hh : 0 < h} {hk : 0 < k}
    (N : NeuralNetwork (mlpNetworkQuiver hd hh hk)) (c : Fin h → ℝ)
    (hc : ∀ m : Fin h, 0 < c m) (m : Fin h) (x : Fin d → ℝ) :
    (rescaleReLUNetwork N c hc).preActivation (.hid m) x = c m * N.preActivation (.hid m) x := by
  have hns : ¬TauCeti.Quiver.IsSource (.hid m : MLPVertex d h k) := by
    rw [isSource_mlpVertex_iff hd hh]
    rintro ⟨i, h⟩
    cases h
  rw [NeuralNetwork.preActivation_of_not_isSource _ hns x,
    NeuralNetwork.preActivation_of_not_isSource _ hns x, sum_mlpVertex, sum_mlpVertex]
  have hEmpty1 : ∀ m' : Fin h,
      (∑ α : (.hid m' : MLPVertex d h k) ⟶ .hid m,
        (rescaleReLUNetwork N c hc).weights (.hid m') (.hid m) α
          ((rescaleReLUNetwork N c hc).activation (.hid m') x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  have hEmpty2 : ∀ j : Fin k,
      (∑ α : (.out j : MLPVertex d h k) ⟶ .hid m,
        (rescaleReLUNetwork N c hc).weights (.out j) (.hid m) α
          ((rescaleReLUNetwork N c hc).activation (.out j) x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  have hEmpty1' : ∀ m' : Fin h,
      (∑ α : (.hid m' : MLPVertex d h k) ⟶ .hid m,
        N.weights (.hid m') (.hid m) α (N.activation (.hid m') x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  have hEmpty2' : ∀ j : Fin k,
      (∑ α : (.out j : MLPVertex d h k) ⟶ .hid m,
        N.weights (.out j) (.hid m) α (N.activation (.out j) x)) = 0 :=
    fun _ ↦ Fintype.sum_empty _
  simp only [hEmpty1, hEmpty2, hEmpty1', hEmpty2', Finset.sum_const_zero, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAct1 : (rescaleReLUNetwork N c hc).activation (.inp i) x = x i := by
    rw [← mlpNetworkQuiver_inVertex hd hh hk i, NeuralNetwork.activation_inVertex]
  have hAct2 : N.activation (.inp i) x = x i := by
    rw [← mlpNetworkQuiver_inVertex hd hh hk i, NeuralNetwork.activation_inVertex]
  rw [Fintype.sum_unique, Fintype.sum_unique, rescaleReLUNetwork_weights,
    TauCeti.RepSpace.gaugeSmul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, hAct1, hAct2]
  have hSymm : (mlpScaleGauge (d := d) (k := k) c hc (.inp i)).symm (x i) = x i := rfl
  rw [hSymm, mlpScaleGauge_hid]

/-- Rescaling a ReLU MLP by positive scales `c` multiplies the activation of hidden neuron `m`
by `c m`. -/
theorem rescaleReLUNetwork_activation_hid {d h k : ℕ} {hd : 0 < d} {hh : 0 < h} {hk : 0 < k}
    (N : NeuralNetwork (mlpNetworkQuiver hd hh hk))
    (hAct : ∀ m : Fin h, N.act (.hid m) = Real.relu) (c : Fin h → ℝ)
    (hc : ∀ m : Fin h, 0 < c m) (m : Fin h) (x : Fin d → ℝ) :
    (rescaleReLUNetwork N c hc).activation (.hid m) x = c m * N.activation (.hid m) x := by
  have hns : ¬TauCeti.Quiver.IsSource (.hid m : MLPVertex d h k) := by
    rw [isSource_mlpVertex_iff hd hh]
    rintro ⟨i, h⟩
    cases h
  rw [NeuralNetwork.activation_of_not_isSource _ hns x,
    NeuralNetwork.activation_of_not_isSource _ hns x, rescaleReLUNetwork_act, hAct m,
    rescaleReLUNetwork_preActivation_hid, Real.relu_smul_of_nonneg (hc m).le]

/-- Input-to-hidden weights for the concrete 2-2-2 ReLU MLP witness. -/
noncomputable def sampleReLUWIn : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1
  | 1, 0 => 1
  | 0, 1 => 1
  | 1, 1 => -1

/-- Hidden-to-output weights for the concrete 2-2-2 ReLU MLP witness. -/
noncomputable def sampleReLUWOut : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 2
  | 1, 0 => -1
  | 0, 1 => -1
  | 1, 1 => 2

/-- Concrete non-degenerate 2-input, 2-hidden, 2-output ReLU MLP. -/
noncomputable def sampleReLUNetwork :
    NeuralNetwork (mlpNetworkQuiver Nat.zero_lt_two Nat.zero_lt_two Nat.zero_lt_two) :=
  mlpNetwork Nat.zero_lt_two Nat.zero_lt_two Nat.zero_lt_two
    sampleReLUWIn sampleReLUWOut (fun _ ↦ Real.relu)

/-- Unfolded definition of `sampleReLUNetwork`. -/
theorem sampleReLUNetwork_def :
    sampleReLUNetwork =
      mlpNetwork Nat.zero_lt_two Nat.zero_lt_two Nat.zero_lt_two
        sampleReLUWIn sampleReLUWOut (fun _ ↦ Real.relu) := by
  rfl

/-- Positive scaling vector `![2, 3]` for the Dinh et al. isomorphism witness. -/
noncomputable def sampleScale : Fin 2 → ℝ := ![2, 3]

/-- Unfolded definition of `sampleScale`. -/
theorem sampleScale_def : sampleScale = ![2, 3] := by rfl

/-- Positivity of every entry of `sampleScale`. -/
theorem sampleScale_pos (m : Fin 2) : 0 < sampleScale m := by
  fin_cases m <;> simp [sampleScale]

/-- Rescaled 2-2-2 ReLU MLP obtained from `sampleReLUNetwork` via `sampleScale`. -/
noncomputable def sampleRescaledNetwork :
    NeuralNetwork (mlpNetworkQuiver Nat.zero_lt_two Nat.zero_lt_two Nat.zero_lt_two) :=
  rescaleReLUNetwork sampleReLUNetwork sampleScale sampleScale_pos

/-- Unfolded definition of `sampleRescaledNetwork`. -/
theorem sampleRescaledNetwork_def :
    sampleRescaledNetwork =
      rescaleReLUNetwork sampleReLUNetwork sampleScale sampleScale_pos := by
  rfl

/-- First concrete input sample `![3, 1]` (classified into region `0`). -/
noncomputable def sampleInputX : Fin 2 → ℝ := ![3, 1]

/-- Unfolded definition of `sampleInputX`. -/
theorem sampleInputX_def : sampleInputX = ![3, 1] := by rfl

/-- Second concrete input sample `![2, -1]` (classified into region `1`). -/
noncomputable def sampleInputY : Fin 2 → ℝ := ![2, -1]

/-- Unfolded definition of `sampleInputY`. -/
theorem sampleInputY_def : sampleInputY = ![2, -1] := by rfl

/-- Third concrete input sample `![4, 2]` (also classified into region `0`). -/
noncomputable def sampleInputZ : Fin 2 → ℝ := ![4, 2]

/-- Unfolded definition of `sampleInputZ`. -/
theorem sampleInputZ_def : sampleInputZ = ![4, 2] := by rfl

private lemma sampleReLUNetwork_act_hid (m : Fin 2) :
    sampleReLUNetwork.act (.hid m) = Real.relu := by
  simp [sampleReLUNetwork]

private lemma sampleReLUNetwork_validInput_X : sampleReLUNetwork.ValidInput sampleInputX := by
  rw [sampleReLUNetwork, mlpNetwork_validInput_iff]
  intro m
  fin_cases m <;>
    simp [Fin.sum_univ_two, sampleReLUWIn, sampleInputX] <;> norm_num

private lemma sampleReLUNetwork_validInput_Y : sampleReLUNetwork.ValidInput sampleInputY := by
  rw [sampleReLUNetwork, mlpNetwork_validInput_iff]
  intro m
  fin_cases m <;>
    simp [Fin.sum_univ_two, sampleReLUWIn, sampleInputY] <;> norm_num

private lemma sampleReLUNetwork_validInput_Z : sampleReLUNetwork.ValidInput sampleInputZ := by
  rw [sampleReLUNetwork, mlpNetwork_validInput_iff]
  intro m
  fin_cases m <;>
    simp [Fin.sum_univ_two, sampleReLUWIn, sampleInputZ] <;> norm_num

private lemma sampleReLUNetwork_logits_X :
    sampleReLUNetwork.networkFunction sampleInputX = ![6, 0] := by
  funext j
  rw [sampleReLUNetwork, mlpNetwork_networkFunction_apply]
  fin_cases j <;>
    simp [Fin.sum_univ_two, sampleReLUWIn, sampleReLUWOut, sampleInputX,
      Real.relu_def] <;> norm_num

private lemma sampleReLUNetwork_logits_Y :
    sampleReLUNetwork.networkFunction sampleInputY = ![-1, 5] := by
  funext j
  rw [sampleReLUNetwork, mlpNetwork_networkFunction_apply]
  fin_cases j <;>
    simp [Fin.sum_univ_two, sampleReLUWIn, sampleReLUWOut, sampleInputY,
      Real.relu_def] <;> norm_num

private lemma sampleReLUNetwork_logits_Z :
    sampleReLUNetwork.networkFunction sampleInputZ = ![10, -2] := by
  funext j
  rw [sampleReLUNetwork, mlpNetwork_networkFunction_apply]
  fin_cases j <;>
    simp [Fin.sum_univ_two, sampleReLUWIn, sampleReLUWOut, sampleInputZ,
      Real.relu_def] <;> norm_num

/-- Joint intended-domain non-vacuity for the concrete 2-2-2 ReLU MLP `sampleReLUNetwork` and its
positive-scale isomorphic partner `sampleRescaledNetwork`: isomorphism preserves `networkFunction`
and `inducedMatrix` while strictly changing hidden activations, and the induced matrices populate
distinct decision regions `decisionRegion 2 2 0` and `decisionRegion 2 2 1`, satisfy midpoint
convexity (`thm_convex`), avoid `undecidedRegion 2 2`, and coexist with `thm_M_0Measure`. -/
theorem sampleReLUNetwork_joint_nonvacuity :
    sampleReLUNetwork.ValidInput sampleInputX ∧
      sampleReLUNetwork.ValidInput sampleInputY ∧
      sampleReLUNetwork.ValidInput sampleInputZ ∧
      IsIsomorphic sampleReLUNetwork sampleRescaledNetwork ∧
      sampleReLUNetwork.networkFunction sampleInputX =
        sampleRescaledNetwork.networkFunction sampleInputX ∧
      sampleReLUNetwork.inducedMatrix sampleInputX =
        sampleRescaledNetwork.inducedMatrix sampleInputX ∧
      sampleReLUNetwork.activation (.hid 0) sampleInputX ≠
        sampleRescaledNetwork.activation (.hid 0) sampleInputX ∧
      sampleReLUNetwork.inducedMatrix sampleInputX ∈ decisionRegion 2 2 0 ∧
      sampleReLUNetwork.inducedMatrix sampleInputZ ∈ decisionRegion 2 2 0 ∧
      sampleReLUNetwork.inducedMatrix sampleInputY ∈ decisionRegion 2 2 1 ∧
      sampleReLUNetwork.inducedMatrix sampleInputX ≠
        sampleReLUNetwork.inducedMatrix sampleInputZ ∧
      (1 / 2 : ℝ) • sampleReLUNetwork.inducedMatrix sampleInputX +
          (1 / 2 : ℝ) • sampleReLUNetwork.inducedMatrix sampleInputZ ∈
        decisionRegion 2 2 0 ∧
      sampleReLUNetwork.inducedMatrix sampleInputX ∉ undecidedRegion 2 2 ∧
      volume (undecidedRegion 2 2) = 0 := by
  have hIso : IsIsomorphic sampleReLUNetwork sampleRescaledNetwork :=
    isIsomorphic_rescaleReLUNetwork sampleReLUNetwork sampleReLUNetwork_act_hid
      sampleScale sampleScale_pos
  have hAct0 : sampleReLUNetwork.activation (.hid 0) sampleInputX = 4 := by
    rw [sampleReLUNetwork, mlpNetwork_activation_hid]
    simp [Fin.sum_univ_two, sampleReLUWIn, sampleInputX, Real.relu_def]
    norm_num
  have hAct0' : sampleRescaledNetwork.activation (.hid 0) sampleInputX = 8 := by
    rw [sampleRescaledNetwork,
      rescaleReLUNetwork_activation_hid sampleReLUNetwork sampleReLUNetwork_act_hid
        sampleScale sampleScale_pos 0 sampleInputX,
      hAct0]
    simp [sampleScale]
    norm_num
  have hRegX : sampleReLUNetwork.inducedMatrix sampleInputX ∈ decisionRegion 2 2 0 := by
    rw [mem_decisionRegion_iff]
    intro i hi
    have hfin : i = 1 := by omega
    subst hfin
    have hEv := networkFunction_eq_evalMatOnes_inducedMatrix
      sampleReLUNetwork sampleReLUNetwork_validInput_X
    rw [← hEv, sampleReLUNetwork_logits_X]
    norm_num
  have hRegZ : sampleReLUNetwork.inducedMatrix sampleInputZ ∈ decisionRegion 2 2 0 := by
    rw [mem_decisionRegion_iff]
    intro i hi
    have hfin : i = 1 := by omega
    subst hfin
    have hEv := networkFunction_eq_evalMatOnes_inducedMatrix
      sampleReLUNetwork sampleReLUNetwork_validInput_Z
    rw [← hEv, sampleReLUNetwork_logits_Z]
    norm_num
  have hRegY : sampleReLUNetwork.inducedMatrix sampleInputY ∈ decisionRegion 2 2 1 := by
    rw [mem_decisionRegion_iff]
    intro i hi
    have hfin : i = 0 := by omega
    subst hfin
    have hEv := networkFunction_eq_evalMatOnes_inducedMatrix
      sampleReLUNetwork sampleReLUNetwork_validInput_Y
    rw [← hEv, sampleReLUNetwork_logits_Y]
    norm_num
  have hXZ :
      sampleReLUNetwork.inducedMatrix sampleInputX ≠
        sampleReLUNetwork.inducedMatrix sampleInputZ := by
    intro hEq
    have hEvX := congrFun
      (networkFunction_eq_evalMatOnes_inducedMatrix
        sampleReLUNetwork sampleReLUNetwork_validInput_X)
      0
    have hEvZ := congrFun
      (networkFunction_eq_evalMatOnes_inducedMatrix
        sampleReLUNetwork sampleReLUNetwork_validInput_Z)
      0
    rw [hEq, ← hEvZ, sampleReLUNetwork_logits_X, sampleReLUNetwork_logits_Z] at hEvX
    norm_num at hEvX
  have hCombo :
      (1 / 2 : ℝ) • sampleReLUNetwork.inducedMatrix sampleInputX +
          (1 / 2 : ℝ) • sampleReLUNetwork.inducedMatrix sampleInputZ ∈
        decisionRegion 2 2 0 := by
    have hmem := mem_decisionRegion_combo hRegX hRegZ
      (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    have hHalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rwa [hHalf] at hmem
  have hNotUndec : sampleReLUNetwork.inducedMatrix sampleInputX ∉ undecidedRegion 2 2 := by
    rw [mem_undecidedRegion_iff]
    push Not
    exact ⟨0, hRegX⟩
  refine ⟨sampleReLUNetwork_validInput_X, sampleReLUNetwork_validInput_Y,
    sampleReLUNetwork_validInput_Z, hIso,
    thm_networkFunction_eq_of_isIsomorphic hIso sampleInputX,
    thm_sameMatrices hIso sampleReLUNetwork_validInput_X,
    ?_, hRegX, hRegZ, hRegY, hXZ, hCombo, hNotUndec,
    thm_M_0Measure Nat.zero_lt_two Nat.zero_lt_two⟩
  rw [hAct0, hAct0']
  norm_num

/-! ### Sharpness counterexample for `ValidInput` -/

/-- Concrete 1-input, 1-hidden, 1-output neural network with all weights equal to `1` and hidden
activation `z ↦ 1 - z`, showing sharpness of the `ValidInput` hypothesis at `x = 0`. -/
noncomputable def nonValidCounterexampleNetwork :
    NeuralNetwork (mlpNetworkQuiver Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one) :=
  mlpNetwork Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ z ↦ 1 - z)

/-- Unfolded definition of `nonValidCounterexampleNetwork`. -/
theorem nonValidCounterexampleNetwork_def :
    nonValidCounterexampleNetwork =
      mlpNetwork Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ z ↦ 1 - z) := by
  rfl

/-- Input `0` is outside the valid domain of `nonValidCounterexampleNetwork`. -/
theorem not_validInput_nonValidCounterexampleNetwork_zero :
    ¬nonValidCounterexampleNetwork.ValidInput 0 := by
  rw [nonValidCounterexampleNetwork, mlpNetwork_validInput_iff]
  push Not
  exact ⟨0, by simp⟩

/-- Input `1` lies in the valid domain of `nonValidCounterexampleNetwork`. -/
theorem validInput_nonValidCounterexampleNetwork_one :
    nonValidCounterexampleNetwork.ValidInput 1 := by
  rw [nonValidCounterexampleNetwork, mlpNetwork_validInput_iff]
  intro m
  simp

private lemma nonValidCounterexampleNetwork_networkFunction_zero :
    nonValidCounterexampleNetwork.networkFunction 0 = fun _ ↦ 1 := by
  funext j
  rw [nonValidCounterexampleNetwork, mlpNetwork_networkFunction_apply]
  simp

private lemma nonValidCounterexampleNetwork_networkFunction_one :
    nonValidCounterexampleNetwork.networkFunction 1 = 0 := by
  funext j
  rw [nonValidCounterexampleNetwork, mlpNetwork_networkFunction_apply]
  simp

private lemma nonValidCounterexampleNetwork_inducedMatrix_zero :
    nonValidCounterexampleNetwork.inducedMatrix 0 = 0 := by
  ext j i
  rw [nonValidCounterexampleNetwork, mlpNetwork_inducedMatrix_apply]
  simp [mlpNetwork_preActivation_hid]

private lemma nonValidCounterexampleNetwork_inducedMatrix_one :
    nonValidCounterexampleNetwork.inducedMatrix 1 = 0 := by
  ext j i
  rw [nonValidCounterexampleNetwork, mlpNetwork_inducedMatrix_apply]
  simp [mlpNetwork_activation_hid, mlpNetwork_preActivation_hid]

/-- Sharpness of `ValidInput` in `thm_netfunc`: at `x = 0`, the network function of
`nonValidCounterexampleNetwork` is `1` while its linear knowledge-map network evaluates to `0` at
`1_1`. -/
theorem thm_netfunc_sharp_of_not_validInput :
    nonValidCounterexampleNetwork.networkFunction 0 ≠
      (linearNetwork (mlpNetworkQuiver Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one)
        (nonValidCounterexampleNetwork.knowledgeMap 0)).networkFunction 1 := by
  have hRhs :
      (linearNetwork (mlpNetworkQuiver Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one)
        (nonValidCounterexampleNetwork.knowledgeMap 0)).networkFunction 1 =
        evalMatOnes (nonValidCounterexampleNetwork.inducedMatrix 0) := by
    rw [← evalRepOnes_def, evalRepOnes_eq_evalMatOnes_contractMatrix,
      ← NeuralNetwork.inducedMatrix_def]
  rw [hRhs, nonValidCounterexampleNetwork_networkFunction_zero,
    nonValidCounterexampleNetwork_inducedMatrix_zero, evalMatOnes_zero]
  intro hEq
  have h0 := congrFun hEq 0
  simp at h0

/-- Sharpness of `ValidInput` in `thm_matrixNorm_infty`: comparing `y = 1` (`ValidInput`) and
`x = 0` (`¬ValidInput`) on `nonValidCounterexampleNetwork` yields
`‖M(1) - M(0)‖_∞ = 0 < 1 = ‖Ψ(1) - Ψ(0)‖_max`. -/
theorem thm_matrixNorm_linfty_sharp_of_not_validInput :
    (open scoped Matrix.Norms.Operator in
      ‖nonValidCounterexampleNetwork.inducedMatrix 1 -
        nonValidCounterexampleNetwork.inducedMatrix 0‖) <
      ‖nonValidCounterexampleNetwork.networkFunction 1 -
        nonValidCounterexampleNetwork.networkFunction 0‖ := by
  rw [nonValidCounterexampleNetwork_inducedMatrix_one,
    nonValidCounterexampleNetwork_inducedMatrix_zero, sub_zero,
    nonValidCounterexampleNetwork_networkFunction_one,
    nonValidCounterexampleNetwork_networkFunction_zero, zero_sub]
  have hZero :
      (open scoped Matrix.Norms.Operator in
        ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖) = 0 := by
    open scoped Matrix.Norms.Operator in simp
  have hOne : ‖-(fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
    rw [norm_neg, Pi.norm_def]
    simp
  rw [hZero, hOne]
  exact zero_lt_one

/-- Sharpness of `ValidInput` in `thm_matrixNorm_vec_one` across all `1 ≤ p ≤ ∞`: comparing
`y = 1` and `x = 0` on `nonValidCounterexampleNetwork` yields
`‖vec(M(1) - M(0))‖_1 = 0 < 1 = ‖Ψ(1) - Ψ(0)‖_p`. -/
theorem thm_matrixNorm_lp_sharp_of_not_validInput :
    ∀ p : ℝ≥0∞, 1 ≤ p →
      ‖WithLp.toLp 1
          (nonValidCounterexampleNetwork.inducedMatrix 1 -
            nonValidCounterexampleNetwork.inducedMatrix 0).vec‖ <
        ‖WithLp.toLp p
          (nonValidCounterexampleNetwork.networkFunction 1 -
            nonValidCounterexampleNetwork.networkFunction 0)‖ := by
  intro p hp
  rw [nonValidCounterexampleNetwork_inducedMatrix_one,
    nonValidCounterexampleNetwork_inducedMatrix_zero, sub_zero, Matrix.vec_zero,
    WithLp.toLp_zero, norm_zero,
    nonValidCounterexampleNetwork_networkFunction_one,
    nonValidCounterexampleNetwork_networkFunction_zero, zero_sub]
  have hRhs : ‖WithLp.toLp p (-(fun _ : Fin 1 ↦ (1 : ℝ)))‖ = 1 := by
    rcases eq_or_ne p ⊤ with rfl | hne
    · rw [PiLp.norm_eq_ciSup]
      simp
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp)) hne
      rw [PiLp.norm_eq_sum hp_pos]
      simp
  rw [hRhs]
  exact zero_lt_one

end Papers.arxiv_2409_13163
