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
# Erratum 2 Counterexample: Algorithm 4 Subinterval Halving Test (`algo:track:fast` Line 1238)

Formalizes the concrete 1D circuit `erratum2Circuit` ($F_t(z) = (1 - 4t)z$) over
`rationalExactModel` witnessing that testing `[0, h / 2]` on line 1238 after `h ← h / 2` on line
1236 of Algorithm 4 (`path-continuation.tex:1236-1238`) accepts a halved step `[0, 5/16]` crossing
the singularity `t = 1/4 ∉ maximalInterval` (`erratum_algo_track_fast_line1238`).
-/

public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section ErratumTrackHalvingBug

private def erratum2Nodes (i : Fin 7) : CircuitNode 2 i.1 :=
  if _ : i.1 = 0 then .input 0
  else if _ : i.1 = 1 then .input 1
  else if _ : i.1 = 2 then .const (-4 : ℂ)
  else if _ : i.1 = 3 then .mul ⟨2, by omega⟩ ⟨0, by omega⟩
  else if _ : i.1 = 4 then .const (1 : ℂ)
  else if _ : i.1 = 5 then .add ⟨4, by omega⟩ ⟨3, by omega⟩
  else .mul ⟨5, by have := i.isLt; omega⟩ ⟨1, by have := i.isLt; omega⟩

/-- Concrete 1D path-tracking circuit $F_t(z) = (1 - 4 t) z$ witnessing the wrong-subinterval
halving bug on line 1238 of Algorithm 4 (`\label{algo:track:fast}`,
`path-continuation.tex:1236-1238`). -/
def erratum2Circuit : ArithCircuit 2 1 where
  size := 7
  nodes := erratum2Nodes
  outputs := fun _ ↦ ⟨6, by decide⟩

/-- All constant nodes of `erratum2Circuit` have rational real and imaginary parts. -/
theorem hasRepConsts_erratum2Circuit :
    erratum2Circuit.HasRepConsts (Set.range ((↑) : ℚ → ℝ)) := by
  intro ⟨k, hk⟩
  dsimp only [erratum2Circuit, erratum2Nodes]
  split_ifs
  all_goals try trivial
  · exact ⟨⟨-4, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

private lemma erratum2_toMvPolynomial :
    erratum2Circuit.toMvPolynomial 0 =
      (1 + MvPolynomial.C (-4 : ℂ) * MvPolynomial.X 0) * MvPolynomial.X 1 := by
  rw [ArithCircuit.toMvPolynomial_apply, show erratum2Circuit.outputs 0 = ⟨6, by decide⟩ from rfl]
  have h0 : erratum2Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨0, by decide⟩ =
      MvPolynomial.X 0 := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h1 : erratum2Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨1, by decide⟩ =
      MvPolynomial.X 1 := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h2 : erratum2Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨2, by decide⟩ =
      MvPolynomial.C (-4 : ℂ) := by rw [ArithCircuit.evalNodeRing_eq]; rfl
  have h3 : erratum2Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨3, by decide⟩ =
      MvPolynomial.C (-4 : ℂ) * MvPolynomial.X 0 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [h2, h0]
  have h4 : erratum2Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨4, by decide⟩ = 1 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum2Circuit.nodes ⟨4, by decide⟩ = .const (1 : ℂ) from rfl]
    simp
  have h5 : erratum2Circuit.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨5, by decide⟩ =
      1 + MvPolynomial.C (-4 : ℂ) * MvPolynomial.X 0 := by
    rw [ArithCircuit.evalNodeRing_eq,
      show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [h4, h3]
  rw [ArithCircuit.evalNodeRing_eq,
    show erratum2Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨1, by decide⟩ from rfl]
  dsimp only; rw [h5, h1]

private lemma erratum2_polyMap (t : ℝ) (z : Fin 1 → ℂ) :
    polyMap erratum2Circuit.toMvPolynomial t z 0 = ((1 - 4 * t : ℝ) : ℂ) * z 0 := by
  rw [polyMap_apply, erratum2_toMvPolynomial]
  simp only [map_mul, map_add, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.cons_zero,
    Fin.cons_one, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

private lemma erratum2_polyJac (t : ℝ) (z : Fin 1 → ℂ) :
    polyJac erratum2Circuit.toMvPolynomial t z 0 0 = ((1 - 4 * t : ℝ) : ℂ) := by
  rw [polyJac_apply, erratum2_toMvPolynomial]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, MvPolynomial.pderiv_one,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Fin.succ_zero_eq_one, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_mul, map_one, map_zero,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.cons_zero]
  push_cast; ring

/-- The maximal regular zero interval of `erratum2Circuit` starting at `(0, 0)` is
`(-∞, 1/4)`; in particular, `1 ∉ maximalInterval erratum2Circuit.toMvPolynomial 0`. -/
theorem maximalInterval_erratum2Circuit :
    maximalInterval erratum2Circuit.toMvPolynomial 0 = Set.Iio (1 / 4 : ℝ) := by
  apply Set.Subset.antisymm
  · intro t ht
    by_contra ht_ge
    rw [Set.mem_Iio, not_lt] at ht_ge
    have hmem : (1 / 4 : ℝ) ∈ maximalInterval erratum2Circuit.toMvPolynomial 0 := by
      have h0 : (0 : ℝ) ∈ maximalInterval erratum2Circuit.toMvPolynomial 0 := by
        refine zero_mem_maximalInterval ?_ ?_
        · ext i; rw [Subsingleton.elim i 0, erratum2_polyMap]; simp
        · rw [Matrix.det_fin_one, erratum2_polyJac]; simp
      exact (isPreconnected_maximalInterval erratum2Circuit.toMvPolynomial 0).ordConnected.out
        h0 ht ⟨by norm_num, ht_ge⟩
    have hreg := (maximalCurve_regular hmem).2
    rw [Matrix.det_fin_one, erratum2_polyJac] at hreg
    norm_num at hreg
  · refine subset_maximalInterval_of_isRegularZeroBranch (γ := fun _ _ ↦ 0) ?_
    refine ⟨isOpen_Iio, isPreconnected_Iio, by norm_num, continuousOn_const, rfl, fun t ht ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · ext i; rw [Subsingleton.elim i 0, erratum2_polyMap]; simp
    · rw [Matrix.det_fin_one, erratum2_polyJac, isUnit_iff_ne_zero]
      exact Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Iio.mp ht])

private lemma erratum2_algoM_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    algoM rationalExactModel u hu0 hu1
      (fun X i ↦ erratum2Circuit.evalBox rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton (0 : ℂ)) X) i)
      (fun X ↦ Matrix.of fun i j ↦ (erratum2Circuit.partialCircuit (Fin.succ j)).evalBox
        rationalExactModel u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton (0 : ℂ)) X) i)
      (fun _ ↦ 0) 1 1 (1 / 8) = true := by
  rw [algoM_eq_true_iff, vecBoxNorm_fin1]
  have hr1 : (1 : ℝ) = ((1 : ℚ) : ℝ) := by norm_num
  rw [hr1, rat_algoMBox_zero hu0 hu1 _ _ (fun _ ↦ 0) (by norm_num), ← hr1]
  have hf0 : erratum2Circuit.evalBox rationalExactModel u hu0 hu1
      (Fin.cons (ComplexRectInterval.singleton 0) (singletonVecBox (fun _ ↦ 0))) 0 =
      ComplexRectInterval.singleton 0 := by
    rw [ArithCircuit.evalBox_apply, show erratum2Circuit.outputs 0 = ⟨6, by decide⟩ from rfl]
    have h0 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton 0) (singletonVecBox (fun _ ↦ 0)))
        ⟨0, by decide⟩ = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h1 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton 0) (singletonVecBox (fun _ ↦ 0)))
        ⟨1, by decide⟩ = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h2 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton 0) (singletonVecBox (fun _ ↦ 0)))
        ⟨2, by decide⟩ = ComplexRectInterval.singleton (-4) := by
      rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h3 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton 0) (singletonVecBox (fun _ ↦ 0)))
        ⟨3, by decide⟩ = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_eq,
        show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCMul hu0 hu1, h2, h0, mul_singleton_zero]
    have h4 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton 0) (singletonVecBox (fun _ ↦ 0)))
        ⟨4, by decide⟩ = ComplexRectInterval.singleton 1 := by
      rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h5 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1
        (Fin.cons (ComplexRectInterval.singleton 0) (singletonVecBox (fun _ ↦ 0)))
        ⟨5, by decide⟩ = ComplexRectInterval.singleton 1 := by
      rw [ArithCircuit.evalBoxNode_eq,
        show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCAdd hu0 hu1, h4, h3, add_singleton_zero]
    rw [ArithCircuit.evalBoxNode_eq,
      show erratum2Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨1, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCMul hu0 hu1, h5, h1, mul_singleton_zero]
  have hdf0 : (erratum2Circuit.partialCircuit 1).evalBox rationalExactModel u hu0 hu1
      (Fin.cons (ComplexRectInterval.singleton 0)
        (centeredUnitVecBox rationalExactModel u hu0 hu1 (fun _ ↦ 0) 1)) 0 =
      ComplexRectInterval.singleton 1 := by
    rw [ArithCircuit.evalBox_apply, ArithCircuit.partialCircuit_outputs,
      show erratum2Circuit.outputs 0 = ⟨6, by decide⟩ from rfl]
    set Xb : Fin 2 → ComplexRectInterval := Fin.cons (ComplexRectInterval.singleton 0)
      (centeredUnitVecBox rationalExactModel u hu0 hu1 (fun _ ↦ 0) 1)
    have h0 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 Xb ⟨0, by decide⟩ =
        ComplexRectInterval.singleton 0 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h2 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 Xb ⟨2, by decide⟩ =
        ComplexRectInterval.singleton (-4) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h3 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 Xb ⟨3, by decide⟩ =
        ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_eq,
        show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCMul hu0 hu1, h2, h0, mul_singleton_zero]
    have h4 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 Xb ⟨4, by decide⟩ =
        ComplexRectInterval.singleton 1 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
    have h5 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 Xb ⟨5, by decide⟩ =
        ComplexRectInterval.singleton 1 := by
      rw [ArithCircuit.evalBoxNode_eq,
        show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCAdd hu0 hu1, h4, h3, add_singleton_zero]
    have hd0 : (erratum2Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum2Circuit.partialDerivIdx 1 ⟨0, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd1 : (erratum2Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum2Circuit.partialDerivIdx 1 ⟨1, by decide⟩) = ComplexRectInterval.singleton 1 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd2 : (erratum2Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum2Circuit.partialDerivIdx 1 ⟨2, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd3 : (erratum2Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum2Circuit.partialDerivIdx 1 ⟨3, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx,
        show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd2, h0, h2,
        hd0, singleton_zero_mul, mul_singleton_zero, singleton_zero_add]
    have hd4 : (erratum2Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum2Circuit.partialDerivIdx 1 ⟨4, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
    have hd5 : (erratum2Circuit.partialCircuit 1).evalBoxNode rationalExactModel u hu0 hu1 Xb
        (erratum2Circuit.partialDerivIdx 1 ⟨5, by decide⟩) = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBoxNode_partialDerivIdx,
        show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCAdd hu0 hu1, hd4, hd3, singleton_zero_add]
    rw [ArithCircuit.evalBoxNode_partialDerivIdx,
      show erratum2Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨1, by decide⟩ from rfl]
    dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd5, h5, hd1,
      singleton_zero_mul, mul_singleton_one, singleton_zero_add]
  rw [hf0, Matrix.of_apply, Fin.succ_zero_eq_one, hdf0,
    show ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 from rfl]
  simp only [singleton_mul_singleton, mul_one, mul_zero, singleton_sub_singleton, sub_self,
    singleton_zero_mul, smulReal_singleton_zero, cbox_neg_singleton, neg_zero,
    singleton_zero_add, erratum_complexBoxNorm_singleton]
  norm_num

private lemma erratum2_K_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {h : ℝ} (hh : 0 ≤ h) {b : ℝ} (hb : 0 ≤ b) :
    erratumOrder2KBox erratum2Circuit rationalExactModel u hu0 hu1 0
      (fun _ ↦ 0) (fun _ ↦ 0) 1 1 h hh b hb 0 =
      ComplexRectInterval.smulReal ⟨0, b, hb⟩
        ((ComplexRectInterval.singleton (4 : ℂ)).mul unitComplexBox) := by
  rw [erratumOrder2KBox_def]; dsimp only
  set I : RealInterval := ⟨0, h, hh⟩
  set J : RealInterval := ⟨0, b, hb⟩
  set tTM := tmAffine (ComplexRectInterval.singleton ((0 : ℝ) : ℂ))
    (ComplexRectInterval.singleton 1)
  set xTM : Fin 1 → Fin 4 → ComplexRectInterval :=
    fun _ ↦ tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton 0)
  set xbBox := centeredUnitVecBox rationalExactModel u hu0 hu1 (fun _ ↦ 0) 1
  set xbTM : Fin 1 → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmAffine (xbBox i) (ComplexRectInterval.singleton 0)
  have hx0 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xTM)
      erratum2Circuit.nodes 1 (by decide) = tmAffine (ComplexRectInterval.singleton 0)
        (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalTMNodeAux_eq, show erratum2Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]; rfl
  have hval : erratumEvalCircuitTM erratum2Circuit rationalExactModel u hu0 hu1 I
      (Fin.cons tTM xTM) 0 = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalCircuitTM_apply, erratumEvalTMNodeAux_eq]
    have h6 : erratum2Circuit.nodes
        ⟨(erratum2Circuit.outputs 0).1, (erratum2Circuit.outputs 0).2⟩ =
        .mul ⟨5, by decide⟩ ⟨1, by decide⟩ := rfl
    rw [h6]; dsimp only
    rw [hx0, ← tmConst_eq_tmAffine, rat_tmMul_zero_right hu0 hu1]
  have hjb0 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 0 (by decide) = tTM := by
    rw [erratumEvalTMNodeAux_eq, show erratum2Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]; rfl
  have hjb2 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton (-4)) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨2, by decide⟩ = .const (-4 : ℂ) from rfl]
  have hjb3 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 3 (by decide) =
      tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton (-4)) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only; rw [hjb2, hjb0, rat_tmMul_const_left hu0 hu1, singleton_mul_singleton,
      singleton_mul_singleton]
    simp
  have hjb4 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 4 (by decide) = tmConst (ComplexRectInterval.singleton 1) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨4, by decide⟩ = .const (1 : ℂ) from rfl]
  have hjb5 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 5 (by decide) =
      tmAffine (ComplexRectInterval.singleton 1) (ComplexRectInterval.singleton (-4)) := by
    rw [erratumEvalTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [hjb4, hjb3, tmConst_eq_tmAffine, rat_tmAdd_affine hu0 hu1,
      singleton_add_singleton, singleton_add_singleton, add_zero, zero_add]
  have hjd0 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 0 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨0, by decide⟩ = .input 0 from rfl]; rfl
  have hjd1 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 1 (by decide) = tmConst (ComplexRectInterval.singleton 1) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]; rfl
  have hjd2 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 2 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨2, by decide⟩ = .const (-4 : ℂ) from rfl]
  have hjd3 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 3 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
    dsimp only
    rw [hjd2, hjb0, hjb2, hjd0, rat_tmMul_const_left hu0 hu1, rat_tmMul_zero_right hu0 hu1,
      singleton_mul_singleton, singleton_mul_singleton, zero_mul, zero_mul,
      ← tmConst_eq_tmAffine, tmConst_eq_tmAffine (ComplexRectInterval.singleton 0),
      rat_tmAdd_affine hu0 hu1, singleton_add_singleton, add_zero, ← tmConst_eq_tmAffine]
  have hjd4 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 4 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨4, by decide⟩ = .const (1 : ℂ) from rfl]
  have hjd5 : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum2Circuit.nodes 5 (by decide) = tmConst (ComplexRectInterval.singleton 0) := by
    rw [erratumEvalJacTMNodeAux_eq,
      show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
    dsimp only; rw [hjd4, hjd3, tmConst_eq_tmAffine, rat_tmAdd_affine hu0 hu1,
      singleton_add_singleton, add_zero, ← tmConst_eq_tmAffine]
  have hjac : erratumEvalJacTMNodeAux rationalExactModel u hu0 hu1 I 1 (Fin.cons tTM xbTM)
      erratum2Circuit.nodes (erratum2Circuit.outputs 0).1 (erratum2Circuit.outputs 0).2 =
      tmAffine (ComplexRectInterval.singleton 1) (ComplexRectInterval.singleton (-4)) := by
    rw [erratumEvalJacTMNodeAux_eq]
    have h6 : erratum2Circuit.nodes
        ⟨(erratum2Circuit.outputs 0).1, (erratum2Circuit.outputs 0).2⟩ =
        .mul ⟨5, by decide⟩ ⟨1, by decide⟩ := rfl
    rw [h6]; dsimp only
    have hjb1 : erratumEvalTMNodeAux rationalExactModel u hu0 hu1 I (Fin.cons tTM xbTM)
        erratum2Circuit.nodes 1 (by decide) =
        tmAffine (xbBox 0) (ComplexRectInterval.singleton 0) := by
      rw [erratumEvalTMNodeAux_eq, show erratum2Circuit.nodes ⟨1, by decide⟩ = .input 1 from rfl]
      rfl
    rw [hjd5, hjb5, hjb1, hjd1, rat_tmMul_const_left hu0 hu1, rat_tmMul_const_right hu0 hu1,
      singleton_zero_mul, singleton_zero_mul, mul_singleton_one, mul_singleton_one,
      ← tmConst_eq_tmAffine, tmConst_eq_tmAffine (ComplexRectInterval.singleton 0),
      rat_tmAdd_affine hu0 hu1, singleton_zero_add, singleton_zero_add]
  rw [rat_tmSum_one hu0 hu1, rat_tmSum_one hu0 hu1, rat_tmSum_one hu0 hu1, Matrix.one_apply_eq,
    hval, Fin.succ_zero_eq_one, hjac, rat_tmMul_zero_right hu0 hu1, rat_tmMul_const_left hu0 hu1,
    singleton_one_mul, singleton_one_mul]
  have hinv1 : rationalExactModel.boxInvPos u hu0 hu1 1 = RealInterval.singleton (1 : ℝ)⁻¹ := by
    rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) from by norm_num,
      rationalExactModel_boxInvPos_rat u hu0 hu1 (by norm_num)]
  have hterm1 : tmNeg (tmSmulReal rationalExactModel u hu0 hu1
      (rationalExactModel.boxInvPos u hu0 hu1 1) (tmConst (ComplexRectInterval.singleton 0))) =
      tmAffine (ComplexRectInterval.singleton 0) (ComplexRectInterval.singleton 0) := by
    rw [hinv1, tmConst_eq_tmAffine, rat_tmSmulReal_affine hu0 hu1, smulReal_singleton_zero,
      tmNeg_affine, cbox_neg_singleton, neg_zero]
  rw [hterm1, show idMatBox 1 0 0 = ComplexRectInterval.singleton 1 from by simp,
    tmConst_eq_tmAffine (ComplexRectInterval.singleton 1), rat_tmSub_affine hu0 hu1,
    singleton_sub_singleton, sub_self,
    show (ComplexRectInterval.singleton 0).sub (ComplexRectInterval.singleton (-4)) =
      ComplexRectInterval.singleton 4 from by rw [singleton_sub_singleton]; norm_num,
    rat_tmMul_const_right hu0 hu1, singleton_zero_mul, rat_tmAdd_affine hu0 hu1,
    singleton_zero_add, singleton_zero_add, rat_tmEval_affine hu0 hu1, singleton_zero_add]

/-- **Erratum 2 (`\label{algo:track:fast}`, `path-continuation.tex:1236-1238`):**
In `rationalExactModel` at any working precision `u ∈ (0, 1)`, on `erratum2Circuit`
($F_t(z) = (1 - 4 t) z$) starting at `(t, x, r, A) = (0, 0, 1, 1)` and initial step size
`h₀ = 1/2`:
1. `maximalInterval erratum2Circuit.toMvPolynomial 0 = Set.Iio (1 / 4)`, so
   `1 ∉ maximalInterval erratum2Circuit.toMvPolynomial 0`;
2. At `t = 0`, `(x, r, A)` is certified as a `(1/8)`-Moore box (with `2 * r > 1` so `refine`
   returns `(x, r, A)` unchanged) and `v = erratumTangentVel ... = 0`;
3. After growing `h_grow = (5 / 4) * h₀ = 5 / 8` (line 1230), line 1235 sees
   `vecBoxNorm (erratumOrder2KBox ... h_grow h_grow) = 5 / 2 > 7 / 8` and line 1236 halves
   `h_halved = h_grow / 2 = 5 / 16`;
4. Literal line 1238 tests `h_halved / 2 = 5 / 32`, getting
   `vecBoxNorm (erratumOrder2KBox ... h_grow (h_halved / 2)) = 5 / 8 ≤ 7 / 8` (**passes**, whereas
   intended `[0, h_halved]` gives `5 / 4 > 7 / 8`), so lines 1242--1243 advance to
   `t₁ = 5 / 16 ∉ maximalInterval erratum2Circuit.toMvPolynomial 0` past the singularity at
   `1 / 4`, where the resulting `(x₁, r', A)` is **not** a `ρ`-Moore box for any `ρ, r' : ℝ`. -/
theorem erratum_algo_track_fast_line1238 (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    let x : Fin 1 → ℂ := fun _ ↦ 0
    let r : ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let h₀ : ℝ := 1 / 2
    let h_grow : ℝ := (5 / 4 : ℝ) * h₀
    let h_halved : ℝ := h_grow / 2
    let v : Fin 1 → ℂ :=
      erratumTangentVel erratum2Circuit rationalExactModel u hu0 hu1 0 x A
    let x₁ : Fin 1 → ℂ := erratumPredictorMid rationalExactModel u hu0 hu1 x v h_halved
    let t₁ : ℝ := 0 + h_halved
    (1 : ℝ) ∉ maximalInterval erratum2Circuit.toMvPolynomial 0 ∧
      algoM rationalExactModel u hu0 hu1
        (fun X i ↦ erratum2Circuit.evalBox rationalExactModel u hu0 hu1
          (Fin.cons (ComplexRectInterval.singleton 0) X) i)
        (fun X ↦ Matrix.of fun i j ↦ (erratum2Circuit.partialCircuit (Fin.succ j)).evalBox
          rationalExactModel u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton 0) X) i)
        x r A (1 / 8) = true ∧
      v = (fun _ ↦ 0) ∧
      vecBoxNorm (erratumOrder2KBox erratum2Circuit rationalExactModel u hu0 hu1
        0 x v r A h_grow (by dsimp [h_grow, h₀]; norm_num)
        h_grow (by dsimp [h_grow, h₀]; norm_num)) = 5 / 2 ∧
      (5 / 2 : ℝ) > 7 / 8 ∧
      vecBoxNorm (erratumOrder2KBox erratum2Circuit rationalExactModel u hu0 hu1
        0 x v r A h_grow (by dsimp [h_grow, h₀]; norm_num)
        (h_halved / 2) (by dsimp [h_halved, h_grow, h₀]; norm_num)) = 5 / 8 ∧
      (5 / 8 : ℝ) ≤ 7 / 8 ∧
      vecBoxNorm (erratumOrder2KBox erratum2Circuit rationalExactModel u hu0 hu1
        0 x v r A h_grow (by dsimp [h_grow, h₀]; norm_num)
        h_halved (by dsimp [h_halved, h_grow, h₀]; norm_num)) = 5 / 4 ∧
      (5 / 4 : ℝ) > 7 / 8 ∧
      t₁ = 5 / 16 ∧
      t₁ ∉ maximalInterval erratum2Circuit.toMvPolynomial 0 ∧
      x₁ = (fun _ ↦ 0) ∧
      ∀ ρ r' : ℝ, ¬ IsMooreBox (polyMap erratum2Circuit.toMvPolynomial t₁)
        (polyJac erratum2Circuit.toMvPolynomial t₁) ρ x₁ r' A := by
  intro x r A h₀ h_grow h_halved v x₁ t₁
  have hv : v = fun _ ↦ 0 := by
    ext i; rw [Subsingleton.elim i 0]
    rw [show v = erratumTangentVel erratum2Circuit rationalExactModel u hu0 hu1 0 x A from rfl,
      erratumTangentVel_def, AdaptiveIntervalModel.boxVecMid_apply,
      AdaptiveIntervalModel.boxVecNeg_apply, rat_boxMatMulVec_one hu0 hu1, singletonMatBox_apply,
      show (A 0 0 : ℂ) = 1 from rfl]
    have hdot0 : (erratum2Circuit.partialCircuit 0).evalBox rationalExactModel u hu0 hu1
        (singletonVecBox (Fin.cons ((0 : ℝ) : ℂ) x)) 0 = ComplexRectInterval.singleton 0 := by
      rw [ArithCircuit.evalBox_apply, ArithCircuit.partialCircuit_outputs,
        show erratum2Circuit.outputs 0 = ⟨6, by decide⟩ from rfl]
      set X0 := singletonVecBox (Fin.cons ((0 : ℝ) : ℂ) x)
      have hv0 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨0, by decide⟩ =
          ComplexRectInterval.singleton 0 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
      have hv1 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨1, by decide⟩ =
          ComplexRectInterval.singleton 0 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
      have hv2 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨2, by decide⟩ =
          ComplexRectInterval.singleton (-4) := by rw [ArithCircuit.evalBoxNode_eq]; rfl
      have hv3 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨3, by decide⟩ =
          ComplexRectInterval.singleton 0 := by
        rw [ArithCircuit.evalBoxNode_eq,
          show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
        dsimp only; rw [rat_boxCMul hu0 hu1, hv2, hv0, mul_singleton_zero]
      have hv4 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨4, by decide⟩ =
          ComplexRectInterval.singleton 1 := by rw [ArithCircuit.evalBoxNode_eq]; rfl
      have hv5 : erratum2Circuit.evalBoxNode rationalExactModel u hu0 hu1 X0 ⟨5, by decide⟩ =
          ComplexRectInterval.singleton 1 := by
        rw [ArithCircuit.evalBoxNode_eq,
          show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
        dsimp only; rw [rat_boxCAdd hu0 hu1, hv4, hv3, add_singleton_zero]
      have hd0 : (erratum2Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
          (erratum2Circuit.partialDerivIdx 0 ⟨0, by decide⟩) =
          ComplexRectInterval.singleton 1 := by rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
      have hd1 : (erratum2Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
          (erratum2Circuit.partialDerivIdx 0 ⟨1, by decide⟩) =
          ComplexRectInterval.singleton 0 := by rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
      have hd2 : (erratum2Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
          (erratum2Circuit.partialDerivIdx 0 ⟨2, by decide⟩) =
          ComplexRectInterval.singleton 0 := by rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
      have hd3 : (erratum2Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
          (erratum2Circuit.partialDerivIdx 0 ⟨3, by decide⟩) =
          ComplexRectInterval.singleton (-4) := by
        rw [ArithCircuit.evalBoxNode_partialDerivIdx,
          show erratum2Circuit.nodes ⟨3, by decide⟩ = .mul ⟨2, by decide⟩ ⟨0, by decide⟩ from rfl]
        dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd2, hv0,
          hv2, hd0, singleton_zero_mul, singleton_zero_add, mul_singleton_one]
      have hd4 : (erratum2Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
          (erratum2Circuit.partialDerivIdx 0 ⟨4, by decide⟩) =
          ComplexRectInterval.singleton 0 := by rw [ArithCircuit.evalBoxNode_partialDerivIdx]; rfl
      have hd5 : (erratum2Circuit.partialCircuit 0).evalBoxNode rationalExactModel u hu0 hu1 X0
          (erratum2Circuit.partialDerivIdx 0 ⟨5, by decide⟩) =
          ComplexRectInterval.singleton (-4) := by
        rw [ArithCircuit.evalBoxNode_partialDerivIdx,
          show erratum2Circuit.nodes ⟨5, by decide⟩ = .add ⟨4, by decide⟩ ⟨3, by decide⟩ from rfl]
        dsimp only; rw [rat_boxCAdd hu0 hu1, hd4, hd3, singleton_zero_add]
      rw [ArithCircuit.evalBoxNode_partialDerivIdx,
        show erratum2Circuit.nodes ⟨6, by decide⟩ = .mul ⟨5, by decide⟩ ⟨1, by decide⟩ from rfl]
      dsimp only; rw [rat_boxCAdd hu0 hu1, rat_boxCMul hu0 hu1, rat_boxCMul hu0 hu1, hd5, hv1,
        hv5, hd1, mul_singleton_zero, mul_singleton_zero, singleton_zero_add]
    rw [hdot0, mul_singleton_zero, cbox_neg_singleton, neg_zero]
    change rationalExactModel.boxCMid u hu0 hu1 (ComplexRectInterval.singleton 0) = 0
    apply Complex.ext <;> simp
  have hx1 : x₁ = fun _ ↦ 0 := by
    ext i; rw [Subsingleton.elim i 0]
    rw [show x₁ = erratumPredictorMid rationalExactModel u hu0 hu1 x v h_halved from rfl,
      erratumPredictorMid_def, AdaptiveIntervalModel.boxVecMid_apply,
      AdaptiveIntervalModel.boxVecAdd_apply, rat_boxCAdd hu0 hu1, boxVecSmulReal_apply,
      rat_boxSmulRealInterval hu0 hu1, singletonVecBox_apply, singletonVecBox_apply, hv,
      smulReal_singleton_zero, singleton_zero_add]
    apply Complex.ext <;> simp
  have hK_norm : ∀ (b : ℝ) (hb : 0 ≤ b),
      vecBoxNorm (erratumOrder2KBox erratum2Circuit rationalExactModel u hu0 hu1
        0 x v r A h_grow (by dsimp [h_grow, h₀]; norm_num) b hb) = 4 * b := by
    intro b hb
    rw [vecBoxNorm_fin1, hv, erratum2_K_eq hu0 hu1 (by dsimp [h_grow, h₀]; norm_num) hb]
    have h4B : (ComplexRectInterval.singleton (4 : ℂ)).mul unitComplexBox =
        ⟨⟨-4, 4, by norm_num⟩, ⟨-4, 4, by norm_num⟩⟩ := by
      ext <;> simp [unitComplexBox_eq, RealInterval.mul_lo, RealInterval.mul_hi]
    have hmul4b : (RealInterval.mk 0 b hb).mul ⟨-4, 4, by norm_num⟩ =
        ⟨-4 * b, 4 * b, by linarith⟩ := by
      have hn : b * (-4) = -4 * b := by ring
      have hp : b * 4 = 4 * b := by ring
      ext
      · rw [RealInterval.mul_lo]; dsimp only; rw [zero_mul, zero_mul, hn, hp, min_self]
        exact le_antisymm (min_le_of_right_le (min_le_left _ _))
          (le_min (by linarith) (le_min le_rfl (by linarith)))
      · rw [RealInterval.mul_hi]; dsimp only; rw [zero_mul, zero_mul, hn, hp, max_self]
        exact le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
          (le_max_of_le_right (le_max_right _ _))
    rw [h4B, complexBoxNorm_def, ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im]
    dsimp only; rw [hmul4b, RealInterval.abs_hi_eq_max_abs]
    dsimp only
    have hneg4 : -(-4 * b) = 4 * b := by ring
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), hneg4, max_self, max_self]
  have ht1_eq : t₁ = 5 / 16 := by dsimp [t₁, h_halved, h_grow, h₀]; norm_num
  have ht1_not : t₁ ∉ maximalInterval erratum2Circuit.toMvPolynomial 0 := by
    rw [maximalInterval_erratum2Circuit, ht1_eq, Set.mem_Iio]; norm_num
  have h1_not : (1 : ℝ) ∉ maximalInterval erratum2Circuit.toMvPolynomial 0 := by
    rw [maximalInterval_erratum2Circuit, Set.mem_Iio]; norm_num
  have hnot_moore : ∀ ρ r' : ℝ, ¬ IsMooreBox (polyMap erratum2Circuit.toMvPolynomial t₁)
      (polyJac erratum2Circuit.toMvPolynomial t₁) ρ x₁ r' A := by
    intro ρ r' hmoore
    rw [IsMooreBox_def] at hmoore
    obtain ⟨_, hρ1, _, hbox⟩ := hmoore
    let u₀ : Fin 1 → ℂ := fun _ ↦ 0
    let v₀ : Fin 1 → ℂ := fun _ ↦ 1
    have hu₀ : realInfNorm u₀ ≤ 1 := by rw [realInfNorm_fin1]; simp [u₀]
    have hv₀ : realInfNorm v₀ ≤ 1 := by rw [realInfNorm_fin1]; simp [v₀]
    have hpt := hbox u₀ v₀ hu₀ hv₀
    set wPt : Fin 1 → ℂ :=
      -((r'⁻¹ : ℂ) • (A *ᵥ polyMap erratum2Circuit.toMvPolynomial t₁ x₁)) +
        (1 - A * polyJac erratum2Circuit.toMvPolynomial t₁ (x₁ + (r' : ℂ) • u₀)) *ᵥ v₀
    have hpt' : realInfNorm wPt ≤ ρ := hpt
    have hre_le := abs_re_le_realInfNorm wPt 0
    have hpt_val : (wPt 0).re = 5 / 4 := by
      dsimp only [wPt]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        erratum2_polyMap, erratum2_polyJac, hx1, ht1_eq, u₀, v₀, A, smul_eq_mul]
      norm_num
    rw [hpt_val] at hre_le
    linarith [hre_le.trans hpt']
  refine ⟨h1_not, erratum2_algoM_zero hu0 hu1, hv, ?_, by norm_num, ?_, by norm_num, ?_,
    by norm_num, ht1_eq, ht1_not, hx1, hnot_moore⟩
  · rw [hK_norm]; dsimp [h_grow, h₀]; norm_num
  · rw [hK_norm]; dsimp [h_halved, h_grow, h₀]; norm_num
  · rw [hK_norm]; dsimp [h_halved, h_grow, h₀]; norm_num

end ErratumTrackHalvingBug

end

end Papers.arxiv_2401_17973
