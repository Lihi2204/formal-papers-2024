module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.ErrataHelpers
public import Papers.arxiv_2401_17973.MaximalZeroCurve

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erratum 3 Counterexample: Algorithm 4 Final-Step Clamping (`algo:track:fast` Lines 1242-1243)

Formalizes the concrete 1D circuit `erratum3Circuit` ($F_t(z) = z - 8t$) over `rationalExactModel`
witnessing that updating `t ← t + h; x ← mid(X(h))` without clamping `h' = min(h, 1 - t)` on lines
1242--1243 of Algorithm 4 (`path-continuation.tex:1242-1243`) overshoots `t = 1` and fails to output
a Moore box for $F_1$ (`erratum_algo_track_fast_lines1242_1243`).
-/

public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section ErratumTrackClampingBug

private def erratum3Nodes (i : Fin 5) : CircuitNode 2 i.1 :=
  if _ : i.1 = 0 then .input 0
  else if _ : i.1 = 1 then .input 1
  else if _ : i.1 = 2 then .const (-8 : ℂ)
  else if _ : i.1 = 3 then .mul ⟨2, by omega⟩ ⟨0, by omega⟩
  else .add ⟨1, by have := i.isLt; omega⟩ ⟨3, by have := i.isLt; omega⟩

/-- Concrete 1D path-tracking circuit $F_t(z) = z - 8 t$ witnessing the missing endpoint
step-size clamping on lines 1242--1243 of Algorithm 4 (`\label{algo:track:fast}`,
`path-continuation.tex:1242-1243`). -/
def erratum3Circuit : ArithCircuit 2 1 where
  size := 5
  nodes := erratum3Nodes
  outputs := fun _ ↦ ⟨4, by decide⟩

/-- All constant nodes of `erratum3Circuit` have rational real and imaginary parts. -/
theorem hasRepConsts_erratum3Circuit :
    erratum3Circuit.HasRepConsts (Set.range ((↑) : ℚ → ℝ)) := by
  intro ⟨k, hk⟩
  dsimp only [erratum3Circuit, erratum3Nodes]
  split_ifs <;> first | trivial | exact ⟨⟨-8, by norm_num⟩, ⟨0, by norm_num⟩⟩

private lemma erratum3_toMvPolynomial :
    erratum3Circuit.toMvPolynomial 0 =
      MvPolynomial.X 1 + MvPolynomial.C (-8 : ℂ) * MvPolynomial.X 0 := by
  rw [ArithCircuit.toMvPolynomial_apply, show erratum3Circuit.outputs 0 = ⟨4, by decide⟩ from rfl]
  have h0 : erratum3Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨0, by decide⟩ =
      MvPolynomial.X 0 := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h1 : erratum3Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨1, by decide⟩ =
      MvPolynomial.X 1 := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h2 : erratum3Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨2, by decide⟩ =
      MvPolynomial.C (-8 : ℂ) := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h3 : erratum3Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨3, by decide⟩ =
      MvPolynomial.C (-8 : ℂ) * MvPolynomial.X 0 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum3Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [h2, h0]
  rw [ArithCircuit.evalNodeRing_eq,
    show erratum3Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
  dsimp only; rw [h1, h3]

private lemma erratum3_polyMap (t : ℝ) (z : Fin 1 → ℂ) :
    polyMap erratum3Circuit.toMvPolynomial t z 0 = z 0 - 8 * (t : ℂ) := by
  rw [polyMap_apply, erratum3_toMvPolynomial]
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.cons_zero,
    Fin.cons_one]
  ring

private lemma erratum3_polyJac (t : ℝ) (z : Fin 1 → ℂ) :
    polyJac erratum3Circuit.toMvPolynomial t z 0 0 = 1 := by
  rw [polyJac_apply, erratum3_toMvPolynomial, map_add, MvPolynomial.pderiv_X,
    Fin.succ_zero_eq_one, Pi.single_eq_same, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero, map_one]

/-- The maximal regular zero interval of `erratum3Circuit` starting at `(0, 0)` is all of `ℝ`
(with exact branch $Z_t = 8t$); in particular
`1 ∈ maximalInterval erratum3Circuit.toMvPolynomial 0`. -/
theorem maximalInterval_erratum3Circuit :
    maximalInterval erratum3Circuit.toMvPolynomial 0 = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun t ↦ ?_
  refine subset_maximalInterval_of_isRegularZeroBranch (γ := fun s _ ↦ 8 * (s : ℂ)) ?_
    (Set.mem_univ t)
  refine ⟨isOpen_univ, isPreconnected_univ, Set.mem_univ 0, ?_, ?_, fun s _ ↦ ?_⟩
  · rw [continuousOn_univ, continuous_pi_iff]
    intro _
    exact continuous_const.mul Complex.continuous_ofReal
  · ext i; simp
  · refine ⟨?_, ?_⟩
    · ext i; rw [Subsingleton.elim i 0, erratum3_polyMap]; simp
    · rw [Matrix.det_fin_one, erratum3_polyJac]; exact isUnit_one

private lemma erratum3_algoM_true {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℚ) :
    algoM rationalExactModel u hu0 hu1
      (fun X i ↦ erratum3Circuit.evalBox rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton (t : ℂ)) X) i)
      (fun X ↦ Matrix.of fun i j ↦ (erratum3Circuit.partialCircuit (Fin.succ j)).evalBox
        rationalExactModel u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton (t : ℂ)) X) i)
      (fun _ ↦ 8 * (t : ℂ)) (1 / 8) 1 (1 / 8) = true := by
  rw [algoM_eq_true_iff, vecBoxNorm_fin1]
  have hr : (1 / 8 : ℝ) = ((1 / 8 : ℚ) : ℝ) := by norm_num
  rw [hr, rat_algoMBox_zero hu0 hu1 _ _ (fun _ ↦ 8 * (t : ℂ)) (by norm_num), ← hr]
  have hf : erratum3Circuit.evalBox rationalExactModel u hu0 hu1
      (Fin.cons (ComplexRectInterval.singleton (t : ℂ))
        (singletonVecBox (fun _ ↦ 8 * (t : ℂ)))) 0 = ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBox_apply, show erratum3Circuit.outputs 0 = ⟨4, by decide⟩ from rfl]
    set X : Fin 2 → ComplexRectInterval := Fin.cons (ComplexRectInterval.singleton (t : ℂ))
      (singletonVecBox (fun _ ↦ 8 * (t : ℂ)))
    have h0 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨0, by decide⟩ =
        ComplexRectInterval.singleton (t : ℂ) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h1 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨1, by decide⟩ =
        ComplexRectInterval.singleton (8 * (t : ℂ)) := by
      rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h2 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨2, by decide⟩ =
        ComplexRectInterval.singleton (-8) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h3 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 X ⟨3, by decide⟩ =
        ComplexRectInterval.singleton (-8 * (t : ℂ)) := by
      rw [ArithCircuit.evalBoxNode_eq,
        show erratum3Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCMul hu0 hu1, h2, h0, singleton_mul_singleton]
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum3Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, h1, h3, singleton_add_singleton]
    congr 1; ring
  have hdf : (erratum3Circuit.partialCircuit 1).evalBox rationalExactModel u hu0 hu1
      (Fin.cons (ComplexRectInterval.singleton (t : ℂ))
        (centeredUnitVecBox rationalExactModel u hu0 hu1 (fun _ ↦ 8 * (t : ℂ)) (1 / 8))) 0 =
      ComplexRectInterval.singleton 1 := by
    rw [ArithCircuit.evalBox_apply, ArithCircuit.partialCircuit_outputs,
      show erratum3Circuit.outputs 0 = ⟨4, by decide⟩ from rfl]
    set Xb : Fin 2 → ComplexRectInterval := Fin.cons (ComplexRectInterval.singleton (t : ℂ))
      (centeredUnitVecBox rationalExactModel u hu0 hu1 (fun _ ↦ 8 * (t : ℂ)) (1 / 8))
    have h0 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 Xb ⟨0, by decide⟩ =
        ComplexRectInterval.singleton (t : ℂ) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h2 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 Xb ⟨2, by decide⟩ =
        ComplexRectInterval.singleton (-8) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have hd0 : (erratum3Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum3Circuit.partialDerivIdx 1 ⟨0, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd1 : (erratum3Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum3Circuit.partialDerivIdx 1 ⟨1, by decide⟩) = ComplexRectInterval.singleton 1 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd2 : (erratum3Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum3Circuit.partialDerivIdx 1 ⟨2, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd3 : (erratum3Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum3Circuit.partialDerivIdx 1 ⟨3, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx,
        show erratum3Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd2, h0, h2,
        hd0, singleton_zero_mul, mul_singleton_zero, singleton_zero_add]
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum3Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, hd1, hd3, add_singleton_zero]
  rw [hf, Matrix.of_apply, Fin.succ_zero_eq_one, hdf,
    show ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 from rfl]
  simp only [singleton_mul_singleton, mul_one, mul_zero, singleton_sub_singleton, sub_self,
    singleton_zero_mul, smulReal_singleton_zero, cbox_neg_singleton, neg_zero,
    singleton_zero_add, erratum_complexBoxNorm_singleton]
  norm_num

private lemma erratum3_tangentVel_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ) (x : Fin 1 → ℂ) :
    erratumTangentVel erratum3Circuit rationalExactModel u hu0 hu1 t x 1 = fun _ ↦ 8 := by
  ext i; rw [Subsingleton.elim i 0]
  rw [erratumTangentVel_def, AdaptiveIntervalModel.boxVecMid_apply,
    AdaptiveIntervalModel.boxVecNeg_apply, rat_boxMatMulVec_one hu0 hu1, singletonMatBox_apply,
    show ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 from rfl]
  have hdot : (erratum3Circuit.partialCircuit 0).evalBox rationalExactModel u hu0 hu1
      (singletonVecBox (Fin.cons (t : ℂ) x)) 0 = ComplexRectInterval.singleton (-8) := by
    rw [ArithCircuit.evalBox_apply, ArithCircuit.partialCircuit_outputs,
      show erratum3Circuit.outputs 0 = ⟨4, by decide⟩ from rfl]
    set X0 := singletonVecBox (Fin.cons (t : ℂ) x)
    have hv0 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨0, by decide⟩ =
        ComplexRectInterval.singleton (t : ℂ) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have hv2 : erratum3Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨2, by decide⟩ =
        ComplexRectInterval.singleton (-8) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have hd0 : (erratum3Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
        (erratum3Circuit.partialDerivIdx 0 ⟨0, by decide⟩) = ComplexRectInterval.singleton 1 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd1 : (erratum3Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
        (erratum3Circuit.partialDerivIdx 0 ⟨1, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd2 : (erratum3Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
        (erratum3Circuit.partialDerivIdx 0 ⟨2, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd3 : (erratum3Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
        (erratum3Circuit.partialDerivIdx 0 ⟨3, by decide⟩) =
        ComplexRectInterval.singleton (-8) := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx,
        show erratum3Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd2, hv0,
        hv2, hd0, singleton_zero_mul, singleton_zero_add, mul_singleton_one]
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum3Circuit.nodes ⟨4, by decide⟩ = .add ⟨1, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, hd1, hd3, singleton_zero_add]
  rw [hdot, singleton_mul_singleton, one_mul, cbox_neg_singleton, neg_neg]
  change rationalExactModel.boxCMid u hu0 hu1 (ComplexRectInterval.singleton 8) = 8
  apply Complex.ext <;> simp

private lemma erratum3_K_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ)
    {h : ℝ} (hh : 0 ≤ h) {b : ℝ} (hb : 0 ≤ b) :
    erratumOrder2KBox erratum3Circuit rationalExactModel u hu0 hu1 t
      (fun _ ↦ 8 * (t : ℂ)) (fun _ ↦ 8) (1 / 8) 1 h hh b hb 0 =
      ComplexRectInterval.singleton 0 := by
  rw [erratumOrder2KBox_def]; dsimp only
  set I : RealInterval := ⟨0, h, hh⟩
  set J : RealInterval := ⟨0, b, hb⟩
  set tTM := tmAffine (ComplexRectInterval.singleton (t : ℂ)) (ComplexRectInterval.singleton 1)
  set xTM : Fin 1 → Fin 4 → ComplexRectInterval :=
    fun _ ↦ tmAffine (ComplexRectInterval.singleton (8 * (t : ℂ)))
      (ComplexRectInterval.singleton 8)
  set xbBox := centeredUnitVecBox rationalExactModel u hu0 hu1 (fun _ ↦ 8 * (t : ℂ)) (1 / 8)
  set xbTM : Fin 1 → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmAffine (xbBox i) (ComplexRectInterval.singleton 8)
  have hval : erratumEvalCircuitTM erratum3Circuit rationalExactModel u hu0 hu1 I
      (Fin.cons tTM xTM) 0 = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalCircuitTM_apply, erratumEvalTMNodeAux_eq]
    have h4 : erratum3Circuit.nodes
        ⟨(erratum3Circuit.outputs 0).1, (erratum3Circuit.outputs 0).2⟩ =
        .add ⟨1, by decide⟩ ⟨3, by decide⟩ := rfl
    rw [h4]; dsimp only
    have hv0 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xTM)
        erratum3Circuit.nodes 0 (by decide) = tTM := by
      rw [erratumEvalTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]; rfl
    have hv1 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xTM)
        erratum3Circuit.nodes 1 (by decide) =
        tmAffine (ComplexRectInterval.singleton (8 * (t : ℂ)))
          (ComplexRectInterval.singleton 8) := by
      rw [erratumEvalTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]; rfl
    have hv2 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xTM)
        erratum3Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton (-8)) := by
      rw [erratumEvalTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨2, by decide⟩ = .const (-8 : ℂ) from rfl]
    have hv3 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xTM)
        erratum3Circuit.nodes 3 (by decide) =
        tmAffine (ComplexRectInterval.singleton (-8 * (t : ℂ)))
          (ComplexRectInterval.singleton (-8)) := by
      rw [erratumEvalTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only; rw [hv2, hv0, rat_tmMul_const_left hu0 hu1, singleton_mul_singleton,
        singleton_mul_singleton, mul_one]
    rw [hv1, hv3, rat_tmAdd_affine hu0 hu1, singleton_add_singleton, singleton_add_singleton,
      show 8 * (t : ℂ) + -8 * (t : ℂ) = 0 from by ring,
      show (8 + -8 : ℂ) = 0 from by ring, ← tmConst_eq_tmAffine]
  have hjac : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum3Circuit.nodes (erratum3Circuit.outputs 0).1 (erratum3Circuit.outputs 0).2 =
      tmConst (ComplexRectInterval.singleton 1) := by
    rw [erratumEvalJacTMNodeAux_eq]
    have h4 : erratum3Circuit.nodes
        ⟨(erratum3Circuit.outputs 0).1, (erratum3Circuit.outputs 0).2⟩ =
        .add ⟨1, by decide⟩ ⟨3, by decide⟩ := rfl
    rw [h4]; dsimp only
    have hjb0 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
        erratum3Circuit.nodes 0 (by decide) = tTM := by
      rw [erratumEvalTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]; rfl
    have hjb2 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
        erratum3Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton (-8)) := by
      rw [erratumEvalTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨2, by decide⟩ = .const (-8 : ℂ) from rfl]
    have hjd0 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
        erratum3Circuit.nodes 0 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
      rw [erratumEvalJacTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]; rfl
    have hjd1 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
        erratum3Circuit.nodes 1 (by decide) = tmConst (ComplexRectInterval.singleton 1) := by
      rw [erratumEvalJacTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]; rfl
    have hjd2 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
        erratum3Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
      rw [erratumEvalJacTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨2, by decide⟩ = .const (-8 : ℂ) from rfl]
    have hjd3 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
        erratum3Circuit.nodes 3 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
      rw [erratumEvalJacTMNodeAux_eq,
        show erratum3Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only
      rw [hjd2, hjb0, hjb2, hjd0, rat_tmMul_const_left hu0 hu1, rat_tmMul_zero_right hu0 hu1,
        singleton_mul_singleton, singleton_mul_singleton, zero_mul, zero_mul,
        ← tmConst_eq_tmAffine, tmConst_eq_tmAffine (ComplexRectInterval.singleton 0),
        rat_tmAdd_affine hu0 hu1, singleton_add_singleton, add_zero, ← tmConst_eq_tmAffine]
    rw [hjd1, hjd3, tmConst_eq_tmAffine (ComplexRectInterval.singleton 1),
      tmConst_eq_tmAffine (ComplexRectInterval.singleton 0), rat_tmAdd_affine hu0 hu1,
      singleton_add_singleton, singleton_add_singleton, add_zero, add_zero,
      ← tmConst_eq_tmAffine]
  have hmul11 : tmMul rationalExactModel u hu0 hu1 I
      (tmConst (ComplexRectInterval.singleton 1)) (tmConst (ComplexRectInterval.singleton 1)) =
      tmAffine (ComplexRectInterval.singleton 1) (ComplexRectInterval.singleton 0) := by
    rw [tmConst_eq_tmAffine (ComplexRectInterval.singleton 1),
      show tmMul rationalExactModel u hu0 hu1 I
        (tmAffine (ComplexRectInterval.singleton 1) (ComplexRectInterval.singleton 0))
        (tmAffine (ComplexRectInterval.singleton 1) (ComplexRectInterval.singleton 0)) =
        tmMul rationalExactModel u hu0 hu1 I (tmConst (ComplexRectInterval.singleton 1))
          (tmAffine (ComplexRectInterval.singleton 1) (ComplexRectInterval.singleton 0)) by
        rw [tmConst_eq_tmAffine],
      rat_tmMul_const_left hu0 hu1, singleton_one_mul, mul_singleton_zero]
  rw [rat_tmSum_one hu0 hu1, rat_tmSum_one hu0 hu1, rat_tmSum_one hu0 hu1, Matrix.one_apply_eq,
    hval, Fin.succ_zero_eq_one, hjac, rat_tmMul_zero_right hu0 hu1,
    tmConst_eq_tmAffine (ComplexRectInterval.singleton 0), hmul11]
  have hinv : rationalExactModel.boxInvPos u hu0 hu1 (1 / 8) = RealInterval.singleton 8 := by
    rw [show (1 / 8 : ℝ) = ((1 / 8 : ℚ) : ℝ) from by norm_num,
      rationalExactModel_boxInvPos_rat u hu0 hu1 (by norm_num)]
    norm_num
  have hterm1 : tmNeg (tmSmulReal rationalExactModel u hu0 hu1
      (rationalExactModel.boxInvPos u hu0 hu1 (1 / 8))
      (tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton 0))) =
      tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton 0) := by
    rw [hinv, rat_tmSmulReal_affine hu0 hu1, smulReal_singleton_zero, tmNeg_affine,
      cbox_neg_singleton, neg_zero]
  rw [hterm1, show idMatBox 1 0 0 = ComplexRectInterval.singleton 1 from by simp,
    tmConst_eq_tmAffine (ComplexRectInterval.singleton 1), rat_tmSub_affine hu0 hu1,
    rat_tmMul_const_right hu0 hu1]
  simp only [singleton_sub_singleton, sub_self, singleton_zero_mul]
  rw [rat_tmAdd_affine hu0 hu1, singleton_zero_add, rat_tmEval_affine hu0 hu1,
    smulReal_singleton_zero, add_singleton_zero]

/-- **Erratum 3 (`\label{algo:track:fast}`, `path-continuation.tex:1242-1243`):**
In `rationalExactModel` at any working precision `u ∈ (0, 1)`, on `erratum3Circuit`
($F_t(z) = z - 8 t$) starting at `(t₀, x₀, r, A) = (0, 0, 1/8, 1)` and `h₀ = 1/2`:
1. `1 ∈ maximalInterval erratum3Circuit.toMvPolynomial 0` (`= Set.univ`, regular path $Z_t = 8t$);
2. Two iterations with exact tangent predictor `v = 8` and zero contraction error
   `vecBoxNorm (erratumOrder2KBox ...) = 0 ≤ 7 / 8` (at `h₁ = 5/8` and `h₂ = 25/32`) advance to
   `t₁ = 5/8 < 1`, `x₁ = 5`, then `t₂ = 45/32 > 1`, `x₂ = 45/4`, exiting `while t < 1`;
3. Yet the returned triple `(x₂, r, A) = (45/4, 1/8, 1)` is **not** a `(7/8)`-Moore box (nor a
   `ρ`-Moore box for any `ρ : ℝ`) for $F_1(z) = z - 8$, refuting Theorem 6.1
   (`path-continuation.tex:1262-1264`) when lines 1242--1243 lack `min(h, 1 - t)` clamping. -/
theorem erratum_algo_track_fast_lines1242_1243 (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    let x₀ : Fin 1 → ℂ := fun _ ↦ 0
    let r : ℝ := 1 / 8
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let h₀ : ℝ := 1 / 2
    let h₁ : ℝ := (5 / 4 : ℝ) * h₀
    let v₀ : Fin 1 → ℂ :=
      erratumTangentVel erratum3Circuit rationalExactModel u hu0 hu1 0 x₀ A
    let t₁ : ℝ := 0 + h₁
    let x₁ : Fin 1 → ℂ := erratumPredictorMid rationalExactModel u hu0 hu1 x₀ v₀ h₁
    let h₂ : ℝ := (5 / 4 : ℝ) * h₁
    let v₁ : Fin 1 → ℂ :=
      erratumTangentVel erratum3Circuit rationalExactModel u hu0 hu1 t₁ x₁ A
    let t₂ : ℝ := t₁ + h₂
    let x₂ : Fin 1 → ℂ := erratumPredictorMid rationalExactModel u hu0 hu1 x₁ v₁ h₂
    (1 : ℝ) ∈ maximalInterval erratum3Circuit.toMvPolynomial 0 ∧
      algoM rationalExactModel u hu0 hu1
        (fun X i ↦ erratum3Circuit.evalBox rationalExactModel u hu0 hu1
          (Fin.cons (ComplexRectInterval.singleton (0 : ℂ)) X) i)
        (fun X ↦ Matrix.of fun i j ↦ (erratum3Circuit.partialCircuit (Fin.succ j)).evalBox
          rationalExactModel u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton (0 : ℂ)) X) i)
        x₀ r A (1 / 8) = true ∧
      v₀ = (fun _ ↦ 8) ∧
      vecBoxNorm (erratumOrder2KBox erratum3Circuit rationalExactModel u hu0 hu1
        0 x₀ v₀ r A h₁ (by dsimp [h₁, h₀]; norm_num) h₁ (by dsimp [h₁, h₀]; norm_num)) = 0 ∧
      t₁ = 5 / 8 ∧ t₁ < 1 ∧
      x₁ = (fun _ ↦ 5) ∧
      algoM rationalExactModel u hu0 hu1
        (fun X i ↦ erratum3Circuit.evalBox rationalExactModel u hu0 hu1
          (Fin.cons (ComplexRectInterval.singleton ((5 / 8 : ℝ) : ℂ)) X) i)
        (fun X ↦ Matrix.of fun i j ↦ (erratum3Circuit.partialCircuit (Fin.succ j)).evalBox
          rationalExactModel u hu0 hu1
          (Fin.cons (ComplexRectInterval.singleton ((5 / 8 : ℝ) : ℂ)) X) i)
        x₁ r A (1 / 8) = true ∧
      v₁ = (fun _ ↦ 8) ∧
      vecBoxNorm (erratumOrder2KBox erratum3Circuit rationalExactModel u hu0 hu1
        t₁ x₁ v₁ r A h₂ (by dsimp [h₂, h₁, h₀]; norm_num)
        h₂ (by dsimp [h₂, h₁, h₀]; norm_num)) = 0 ∧
      t₂ = 45 / 32 ∧ 1 < t₂ ∧
      x₂ = (fun _ ↦ ((45 / 4 : ℝ) : ℂ)) ∧
      ∀ ρ : ℝ, ¬ IsMooreBox (polyMap erratum3Circuit.toMvPolynomial 1)
        (polyJac erratum3Circuit.toMvPolynomial 1) ρ x₂ r A := by
  intro x₀ r A h₀ h₁ v₀ t₁ x₁ h₂ v₁ t₂ x₂
  have hv₀ : v₀ = fun _ ↦ 8 := erratum3_tangentVel_eq hu0 hu1 0 x₀
  have ht₁ : t₁ = 5 / 8 := by dsimp [t₁, h₁, h₀]; norm_num
  have hx₁ : x₁ = fun _ ↦ 5 := by
    ext i; rw [Subsingleton.elim i 0]
    rw [show x₁ = erratumPredictorMid rationalExactModel u hu0 hu1 x₀ v₀ h₁ from rfl,
      erratumPredictorMid_def, AdaptiveIntervalModel.boxVecMid_apply,
      AdaptiveIntervalModel.boxVecAdd_apply, rat_boxCAdd hu0 hu1, boxVecSmulReal_apply,
      rat_boxSmulRealInterval hu0 hu1, singletonVecBox_apply, singletonVecBox_apply, hv₀]
    change rationalExactModel.boxCMid u hu0 hu1
      ((ComplexRectInterval.singleton (x₀ 0)).add
        (ComplexRectInterval.smulReal (RealInterval.singleton h₁)
          (ComplexRectInterval.singleton 8))) = 5
    have hsmul : ComplexRectInterval.smulReal (RealInterval.singleton h₁)
        (ComplexRectInterval.singleton 8) = ComplexRectInterval.singleton ((h₁ * 8 : ℝ) : ℂ) := by
      ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]
    rw [hsmul, singleton_add_singleton]
    apply Complex.ext <;> simp [x₀, h₁, h₀]; norm_num
  have hv₁ : v₁ = fun _ ↦ 8 := erratum3_tangentVel_eq hu0 hu1 t₁ x₁
  have ht₂ : t₂ = 45 / 32 := by dsimp [t₂, h₂, t₁, h₁, h₀]; norm_num
  have hx₂ : x₂ = fun _ ↦ ((45 / 4 : ℝ) : ℂ) := by
    ext i; rw [Subsingleton.elim i 0]
    rw [show x₂ = erratumPredictorMid rationalExactModel u hu0 hu1 x₁ v₁ h₂ from rfl,
      erratumPredictorMid_def, AdaptiveIntervalModel.boxVecMid_apply,
      AdaptiveIntervalModel.boxVecAdd_apply, rat_boxCAdd hu0 hu1, boxVecSmulReal_apply,
      rat_boxSmulRealInterval hu0 hu1, singletonVecBox_apply, singletonVecBox_apply, hv₁]
    change rationalExactModel.boxCMid u hu0 hu1
      ((ComplexRectInterval.singleton (x₁ 0)).add
        (ComplexRectInterval.smulReal (RealInterval.singleton h₂)
          (ComplexRectInterval.singleton 8))) = ((45 / 4 : ℝ) : ℂ)
    have hsmul : ComplexRectInterval.smulReal (RealInterval.singleton h₂)
        (ComplexRectInterval.singleton 8) = ComplexRectInterval.singleton ((h₂ * 8 : ℝ) : ℂ) := by
      ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]
    rw [hsmul, singleton_add_singleton]
    apply Complex.ext <;> simp [hx₁, h₂, h₁, h₀]; norm_num
  have hK₁ : vecBoxNorm (erratumOrder2KBox erratum3Circuit rationalExactModel u hu0 hu1
      0 x₀ v₀ r A h₁ (by dsimp [h₁, h₀]; norm_num) h₁ (by dsimp [h₁, h₀]; norm_num)) = 0 := by
    rw [vecBoxNorm_fin1, hv₀, show x₀ = fun _ ↦ 8 * ((0 : ℝ) : ℂ) by ext i; simp [x₀],
      erratum3_K_zero hu0 hu1 0, erratum_complexBoxNorm_singleton]
    simp
  have hK₂ : vecBoxNorm (erratumOrder2KBox erratum3Circuit rationalExactModel u hu0 hu1
      t₁ x₁ v₁ r A h₂ (by dsimp [h₂, h₁, h₀]; norm_num)
      h₂ (by dsimp [h₂, h₁, h₀]; norm_num)) = 0 := by
    rw [vecBoxNorm_fin1, hv₁,
      show x₁ = fun _ ↦ 8 * (t₁ : ℂ) by ext i; simp [hx₁, ht₁]; norm_num,
      erratum3_K_zero hu0 hu1 t₁, erratum_complexBoxNorm_singleton]
    simp
  have hM₀ : algoM rationalExactModel u hu0 hu1
      (fun X i ↦ erratum3Circuit.evalBox rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton (0 : ℂ)) X) i)
      (fun X ↦ Matrix.of fun i j ↦ (erratum3Circuit.partialCircuit (Fin.succ j)).evalBox
        rationalExactModel u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton (0 : ℂ)) X) i)
      x₀ r A (1 / 8) = true := by
    simpa [x₀, r, A] using erratum3_algoM_true hu0 hu1 0
  have hM₁ : algoM rationalExactModel u hu0 hu1
      (fun X i ↦ erratum3Circuit.evalBox rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton ((5 / 8 : ℝ) : ℂ)) X) i)
      (fun X ↦ Matrix.of fun i j ↦ (erratum3Circuit.partialCircuit (Fin.succ j)).evalBox
        rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton ((5 / 8 : ℝ) : ℂ)) X) i)
      x₁ r A (1 / 8) = true := by
    have h5 : (fun _ : Fin 1 ↦ 8 * ((5 / 8 : ℚ) : ℂ)) = fun _ ↦ 5 := by
      ext; norm_num
    have htq : ((5 / 8 : ℚ) : ℂ) = ((5 / 8 : ℝ) : ℂ) := by norm_num
    have hM := erratum3_algoM_true hu0 hu1 (5 / 8)
    rw [h5, htq] at hM
    simpa [hx₁, r, A] using hM
  have hnot_moore : ∀ ρ : ℝ, ¬ IsMooreBox (polyMap erratum3Circuit.toMvPolynomial 1)
      (polyJac erratum3Circuit.toMvPolynomial 1) ρ x₂ r A := by
    intro ρ hmoore
    rw [IsMooreBox_def] at hmoore
    obtain ⟨_, hρ1, _, hbox⟩ := hmoore
    let u₀ : Fin 1 → ℂ := fun _ ↦ 0
    let v₀' : Fin 1 → ℂ := fun _ ↦ 0
    have hu₀ : realInfNorm u₀ ≤ 1 := by rw [realInfNorm_fin1]; simp [u₀]
    have hv₀' : realInfNorm v₀' ≤ 1 := by rw [realInfNorm_fin1]; simp [v₀']
    have hpt := hbox u₀ v₀' hu₀ hv₀'
    set wPt : Fin 1 → ℂ :=
      -((r⁻¹ : ℂ) • (A *ᵥ polyMap erratum3Circuit.toMvPolynomial 1 x₂)) +
        (1 - A * polyJac erratum3Circuit.toMvPolynomial 1 (x₂ + (r : ℂ) • u₀)) *ᵥ v₀'
    have hpt' : realInfNorm wPt ≤ ρ := hpt
    have hre_le := abs_re_le_realInfNorm wPt 0
    have hpt_val : (wPt 0).re = -26 := by
      dsimp only [wPt]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        erratum3_polyMap, erratum3_polyJac, hx₂, r, v₀', A, smul_eq_mul]
      norm_num
    rw [hpt_val] at hre_le
    norm_num at hre_le
    linarith [hre_le.trans hpt']
  refine ⟨?_, hM₀, hv₀, hK₁, ht₁, by rw [ht₁]; norm_num, hx₁, hM₁, hv₁, hK₂, ht₂,
    by rw [ht₂]; norm_num, hx₂, hnot_moore⟩
  rw [maximalInterval_erratum3Circuit]; exact Set.mem_univ 1

end ErratumTrackClampingBug

end

end Papers.arxiv_2401_17973
