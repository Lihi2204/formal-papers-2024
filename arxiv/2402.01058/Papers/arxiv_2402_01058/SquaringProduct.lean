module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakil Rafi, Joshua Lee Padgett, Ukash
   Nakarmi, "Towards an Algebraic Framework For Approximating Functions Using Neural Network
   Polynomials", arXiv:2402.01058 (v1), https://arxiv.org/abs/2402.01058. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01058.AlgebraicOps
public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Squaring and Product Neural Networks

Formalizes Section 2.5 and Appendix A.2 (lines 495–562 and 890–1412) of Rafi, Padgett, and
Nakarmi (`arXiv:2402.01058v1`, `main.tex`) under standard Lean
axioms: `actNet`, `phiKNet`, `phiSteps`,
`phiEpsNet`, `sqrDelta`, `sqrAlpha`, `sqrFromPhi`, `sqrNet` (`\label{def:sqr}`,
`sqrFromPhi_neg_counterexample`), and `prdDelta`, `prdMat₁_def`,
`prdMat₂_def`, `prdMat₃_def`, `evalBin`, `prdFromSqr`, `prdNet`, `dimAt_prdFromSqr_one`,
`dimAt_prdFromSqr_hiddenLength`, `three_halves_quad_bound_le`, `eps_mul_max_rpow_le`
(`\label{def:prd}`,
`prdFromSqr_widths_counterexample`, `prdNet_param_depth_gt_one_counterexample`).
-/

public section
namespace Papers.arxiv_2402_01058
open NeuralNetwork NeuralNetwork.ANN Set

/-! ### Activation Neural Network -/

/-- Depth-2 activation neural network `i_d = ((I_d, 0_d), (I_d, 0_d))` on `ℝ^d`. -/
@[expose] noncomputable def actNet (d : ℕ) : ANN :=
  ANN.mk d d (ANNChain.cons { weight := (1 : Matrix (Fin d) (Fin d) ℝ), bias := 0 }
    (ANNChain.single { weight := (1 : Matrix (Fin d) (Fin d) ℝ), bias := 0 }))
lemma actNet_def (d : ℕ) : actNet d =
    ANN.mk d d (ANNChain.cons { weight := (1 : Matrix (Fin d) (Fin d) ℝ), bias := 0 }
      (ANNChain.single { weight := (1 : Matrix (Fin d) (Fin d) ℝ), bias := 0 })) := rfl
@[simp, grind =] lemma inDim_actNet (d : ℕ) : (actNet d).inDim = d := rfl
@[simp, grind =] lemma outDim_actNet (d : ℕ) : (actNet d).outDim = d := rfl
@[simp, grind =] lemma length_actNet (d : ℕ) : (actNet d).length = 2 := rfl
@[simp, grind =] lemma hiddenLength_actNet (d : ℕ) : (actNet d).hiddenLength = 1 := rfl
@[simp, grind =] theorem dims_actNet (d : ℕ) : (actNet d).dims = [d, d, d] := rfl
@[simp, grind =] lemma dimAt_actNet_one (d : ℕ) : (actNet d).dimAt 1 = d := by
  rw [dimAt_def, dims_actNet]; rfl
@[simp, grind =] theorem paramCount_actNet (d : ℕ) : (actNet d).paramCount = 2 * d ^ 2 + 2 * d := by
  rw [paramCount_eq_sum_dimAt, length_actNet, Finset.sum_range_succ, Finset.sum_range_one,
    dimAt_zero, inDim_actNet, dimAt_actNet_one,
    show (actNet d).dimAt 2 = d by rw [← length_actNet d, dimAt_length, outDim_actNet]]; ring
lemma paramCount_actNet_four : (actNet 4).paramCount = 40 := by simp
@[simp, grind =] theorem realize_actNet (d : ℕ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (actNet d).realize a x = multidimAct a x := by
  simp only [actNet, realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_def, Matrix.one_mulVec, add_zero]
@[simp, grind =] theorem realizeAt_actNet (d : ℕ) (a : ℝ → ℝ) (hin : (actNet d).inDim = d)
    (hout : (actNet d).outDim = d) (x : Fin d → ℝ) :
    (actNet d).realizeAt a hin hout x = multidimAct a x := by
  ext i; simp [realizeAt_apply, actNet, multidimAct_apply]
theorem continuous_realize_actNet (d : ℕ) : Continuous ((actNet d).realize relu) :=
  (actNet d).continuous_realize continuous_relu

/-! ### Sawtooth Squaring Network on `[0, 1]` -/

/-- Weight coefficient `c_k = 2 ^ (1 - 2 k)` of the `k`-th sawtooth squaring layer. -/
noncomputable def phiCoeff (k : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℤ) - 2 * (k : ℤ))
lemma phiCoeff_def (k : ℕ) : phiCoeff k = (2 : ℝ) ^ ((1 : ℤ) - 2 * (k : ℤ)) := by rfl
private lemma phiCoeff_eq (k : ℕ) : phiCoeff k = 2 * (4⁻¹ : ℝ) ^ k := by
  rw [phiCoeff_def, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one]; congr 1
  rw [show -(2 * (k : ℤ)) = (-2 : ℤ) * (k : ℤ) by ring, zpow_mul, zpow_natCast]; norm_num
/-- Transition `4 × 4` weight matrix `A_k` of the sawtooth squaring network. -/
noncomputable def phiMatA (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
  if i = 3 then match j with | 0 => -phiCoeff k | 1 => 2 * phiCoeff k | 2 => -phiCoeff k | 3 => 1
  else match j with | 0 => 2 | 1 => -4 | 2 => 2 | 3 => 0
lemma phiMatA_def (k : ℕ) : phiMatA k = Matrix.of fun i j ↦
  if i = 3 then match j with | 0 => -phiCoeff k | 1 => 2 * phiCoeff k | 2 => -phiCoeff k | 3 => 1
  else match j with | 0 => 2 | 1 => -4 | 2 => 2 | 3 => 0 := by rfl
/-- Shift vector `B = [0, -1/2, -1, 0]` of the sawtooth squaring network. -/
noncomputable def phiVecB : Fin 4 → ℝ | 0 => 0 | 1 => -(1 / 2) | 2 => -1 | 3 => 0
lemma phiVecB_def : phiVecB = fun | 0 => 0 | 1 => -(1 / 2) | 2 => -1 | 3 => 0 := by rfl
/-- Readout `1 × 4` matrix `C_k = [-c_k, 2 c_k, -c_k, 1]` of the sawtooth squaring network. -/
noncomputable def phiMatC (k : ℕ) : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j ↦
  match j with | 0 => -phiCoeff k | 1 => 2 * phiCoeff k | 2 => -phiCoeff k | 3 => 1
lemma phiMatC_def (k : ℕ) : phiMatC k = Matrix.of fun _ j ↦
  match j with | 0 => -phiCoeff k | 1 => 2 * phiCoeff k | 2 => -phiCoeff k | 3 => 1 := by rfl
/-- Input `4 × 1` all-ones matrix `e_4 = [1, 1, 1, 1]^T`. -/
def phiMatE : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
lemma phiMatE_def : phiMatE = Matrix.of fun _ _ ↦ 1 := by rfl
/-- Prefix chain (`ℝ¹ → ℝ⁴`) of `m` sawtooth blocks `(Aff_{A_j, B} • i_4)` on `Aff_{e_4, B}`. -/
noncomputable def phiPreChain : ℕ → ANNChain 1 4
  | 0 => ANNChain.single { weight := phiMatE, bias := phiVecB }
  | m + 1 => ((ANNChain.single { weight := phiMatA (m + 1), bias := phiVecB }).comp
      (actNet 4).chain).comp (phiPreChain m)
lemma phiPreChain_zero :
    phiPreChain 0 = ANNChain.single { weight := phiMatE, bias := phiVecB } := by rfl
/-- Iterative sawtooth squaring network `Φ_k` on `[0, 1]` (`1 ≤ k`; `0` defaults to `Φ_1`). -/
noncomputable def phiKNet (k : ℕ) : ANN := let n := max 1 k - 1
  ANN.mk 1 1 (((ANNChain.single { weight := phiMatC (n + 1), bias := 0 }).comp
    (actNet 4).chain).comp (phiPreChain n))
lemma phiKNet_def (k : ℕ) : phiKNet k = let n := max 1 k - 1
    ANN.mk 1 1 (((ANNChain.single { weight := phiMatC (n + 1), bias := 0 }).comp
      (actNet 4).chain).comp (phiPreChain n)) := by rfl
lemma phiKNet_one_eq : phiKNet 1 = ((matrixANN (phiMatC 1)).comp (actNet 4)
    ((inDim_matrixANN _).trans (outDim_actNet 4).symm)).comp (affineANN phiMatE phiVecB)
    (((inDim_comp _ _ _).trans (inDim_actNet 4)).trans (outDim_affineANN _ _).symm) := by
  dsimp only [phiKNet, phiPreChain, actNet]; rfl
@[simp, grind =] lemma inDim_phiKNet (k : ℕ) : (phiKNet k).inDim = 1 := by rfl
@[simp, grind =] lemma outDim_phiKNet (k : ℕ) : (phiKNet k).outDim = 1 := by rfl

private lemma dims_phiPreChain : ∀ m : ℕ, (phiPreChain m).dims = 1 :: List.replicate (m + 1) 4
  | 0 => rfl
  | m + 1 => by
    dsimp only [phiPreChain, actNet]
    rw [ANNChain.dims_comp, dims_phiPreChain m]
    change (1 :: List.replicate (m + 1) 4).dropLast ++ [4, 4] = _
    rw [List.replicate_succ', List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]
    simp [List.replicate_succ']
theorem dims_phiKNet {k : ℕ} (hk : 1 ≤ k) : (phiKNet k).dims = 1 :: List.replicate k 4 ++ [1] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; dsimp only [phiKNet, actNet]
  rw [show max 1 (m + 1) - 1 = m by omega]; change (ANNChain.comp _ (phiPreChain m)).dims = _
  rw [ANNChain.dims_comp, dims_phiPreChain m]
  change (1 :: List.replicate (m + 1) 4).dropLast ++ [4, 1] = _
  rw [List.replicate_succ', List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]; simp
@[simp, grind =] theorem length_phiKNet {k : ℕ} (hk : 1 ≤ k) : (phiKNet k).length = k + 1 := by
  have h := congrArg List.length (dims_phiKNet hk); rw [length_dims] at h; simp at h; omega
private lemma getD_rep4 :
    ∀ k j : ℕ, j ≤ k → (List.replicate k 4 ++ [1]).getD j 0 = if j = k then 1 else 4
  | 0, j, hj => by cases Nat.le_zero.mp hj; rfl
  | k + 1, 0, _ => rfl
  | k + 1, j + 1, hj => by
    rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, getD_rep4 k j (by omega)]; simp
theorem dimAt_phiKNet {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k + 1) :
    (phiKNet k).dimAt i = if i = 0 ∨ i = k + 1 then 1 else 4 := by
  rw [dimAt_def, dims_phiKNet hk]; rcases i with _ | j; · rfl
  simpa using getD_rep4 k j (by omega)
theorem continuous_evalScalar_phiKNet (k : ℕ) :
    Continuous (evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k)) :=
  continuous_evalScalar (phiKNet k) continuous_relu (inDim_phiKNet k) (outDim_phiKNet k)
theorem paramCount_phiKNet {k : ℕ} (hk : 1 ≤ k) : (phiKNet k).paramCount = 20 * k - 7 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h4 (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ m + 1) : (phiKNet (m + 1)).dimAt j = 4 := by
    rw [dimAt_phiKNet (by omega) (by omega), ite_eq_right (by omega)]
  have hc : ∀ j ∈ Finset.range m,
      (phiKNet (m + 1)).dimAt (j + 1 + 1) * ((phiKNet (m + 1)).dimAt (j + 1) + 1) = 20 := by
    intro j hj; rw [Finset.mem_range] at hj
    rw [h4 _ (by omega) (by omega), h4 _ (by omega) (by omega)]
  rw [paramCount_eq_sum_dimAt, length_phiKNet (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ', zero_add, Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range,
    smul_eq_mul, show (phiKNet (m + 1)).dimAt (m + 1 + 1) = 1 by
      rw [← length_phiKNet (by omega : 1 ≤ m + 1), dimAt_length, outDim_phiKNet],
    h4 (m + 1) (by omega) le_rfl, h4 1 le_rfl (by omega), dimAt_zero, inDim_phiKNet]; omega

private lemma tentMap_eq_zero_of_not_mem_Icc {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) : tentMap x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [tentMap_def, relu_def, relu_def, relu_def]
  rcases hx with h | h <;>
    [rw [max_eq_right h.le, max_eq_right (by linarith), max_eq_right (by linarith)];
     rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]] <;> ring
private lemma tentMap_zero : tentMap 0 = 0 := by norm_num [tentMap_def, relu_def]
private lemma sawtooth_succ_eq_zero_of_not_mem_Icc (j : ℕ) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    sawtooth (j + 1) x = 0 := by
  induction j with
  | zero => rw [sawtooth_succ, sawtooth_zero]; exact tentMap_eq_zero_of_not_mem_Icc hx
  | succ _ ih => rw [sawtooth_succ, ih, tentMap_zero]
private noncomputable def phiAcc (m : ℕ) (x : ℝ) : ℝ :=
  relu x - ∑ j ∈ Finset.range m, (4⁻¹ : ℝ) ^ (j + 1) * sawtooth (j + 1) x
private lemma phiAcc_nonneg (m : ℕ) (x : ℝ) : 0 ≤ phiAcc m x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hy := sawtooth_mem_Icc m hx; rw [phiAcc, relu_eq_self_of_nonneg hx.1]
    nlinarith [yarotsky_sum_sub_sq m hx, sq_nonneg x,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ m)
        (by nlinarith [hy.1, hy.2] : 0 ≤ sawtooth m x - (sawtooth m x) ^ 2)]
  · rw [phiAcc, Finset.sum_eq_zero (fun j _ ↦ by
      rw [sawtooth_succ_eq_zero_of_not_mem_Icc j hx, mul_zero]), sub_zero]; exact relu_nonneg x
private lemma relu_ite_phiAcc (m : ℕ) (x : ℝ) :
    relu (if m = 0 then x else phiAcc m x) = phiAcc m x := by
  split_ifs with hm; · subst hm; simp [phiAcc]
  · exact relu_eq_self_of_nonneg (phiAcc_nonneg m x)
private lemma phiAcc_succ (m : ℕ) (x : ℝ) : phiAcc (m + 1) x = phiAcc m x -
    phiCoeff (m + 1) * relu (sawtooth m x) + 2 * phiCoeff (m + 1) * relu (sawtooth m x - 2⁻¹) -
    phiCoeff (m + 1) * relu (sawtooth m x - 1) := by
  rw [phiAcc, phiAcc, Finset.sum_range_succ, sawtooth_succ, tentMap_def, one_div, phiCoeff_eq]; ring
private noncomputable def phiStateVec (u s : ℝ) : Fin 4 → ℝ
  | 0 => u | 1 => u - 1 / 2 | 2 => u - 1 | 3 => s
private lemma realize_phiPreChain : ∀ (m : ℕ) (x : ℝ), (phiPreChain m).realize relu (fun _ ↦ x) =
    phiStateVec (sawtooth m x) (if m = 0 then x else phiAcc m x)
  | 0, x => by
    ext i; dsimp only [phiPreChain]
    fin_cases i <;>
      simp [phiMatE, phiVecB, phiStateVec, Matrix.mulVec, dotProduct, ← sub_eq_add_neg]
  | m + 1, x => by
    have hacc := phiAcc_succ m x
    dsimp only [phiPreChain, actNet]
    rw [ANNChain.realize_comp, realize_phiPreChain m x, ANNChain.realize_comp,
      ANNChain.realize_single, ANNChain.realize_cons, ANNChain.realize_single]
    ext i; fin_cases i <;> simp [AffineLayer.eval_def, multidimAct_apply, phiMatA, phiVecB,
      phiStateVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, relu_ite_phiAcc, sawtooth_succ,
      tentMap_def, ← sub_eq_add_neg]
    linarith
private lemma evalScalar_phiKNet_eq_phiAcc {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k) x = phiAcc k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have hacc := phiAcc_succ m x
  rw [evalScalar_apply, realizeAt_apply,
    show castVec (inDim_phiKNet (m + 1)) (fun _ : Fin 1 ↦ x) = fun _ ↦ x by ext; rfl]
  change (phiKNet (m + 1)).realize relu (fun _ : Fin 1 ↦ x)
    ⟨0, by rw [outDim_phiKNet]; decide⟩ = phiAcc (m + 1) x
  dsimp only [phiKNet, actNet]
  rw [realize_mk, show max 1 (m + 1) - 1 = m by omega, ANNChain.realize_comp,
    realize_phiPreChain m x, ANNChain.realize_comp, ANNChain.realize_single,
    ANNChain.realize_cons, ANNChain.realize_single]
  simp [AffineLayer.eval_def, multidimAct_apply, phiMatC, phiStateVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, relu_ite_phiAcc, ← sub_eq_add_neg]; linarith

theorem evalScalar_phiKNet_outside {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k) x = relu x := by
  rw [evalScalar_phiKNet_eq_phiAcc hk, phiAcc, Finset.sum_eq_zero (fun j _ ↦ by
    rw [sawtooth_succ_eq_zero_of_not_mem_Icc j hx, mul_zero]), sub_zero]
theorem evalScalar_phiKNet_eq_on_Icc {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k) x =
      x - ∑ j ∈ Finset.range k, (4⁻¹ : ℝ) ^ (j + 1) * sawtooth (j + 1) x := by
  rw [evalScalar_phiKNet_eq_phiAcc hk, phiAcc, relu_eq_self_of_nonneg hx.1]
theorem sq_le_evalScalar_phiKNet {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ^ 2 ≤ evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k) x := by
  rw [evalScalar_phiKNet_eq_on_Icc hk hx]; have hy := sawtooth_mem_Icc k hx
  linarith [yarotsky_sum_sub_sq k hx, mul_nonneg (by positivity : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ k)
    (by nlinarith [hy.1, hy.2] : 0 ≤ sawtooth k x - (sawtooth k x) ^ 2)]
theorem evalScalar_phiKNet_nonneg {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    0 ≤ evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k) x :=
  evalScalar_phiKNet_eq_phiAcc hk x ▸ phiAcc_nonneg k x
@[simp, grind =] lemma evalScalar_phiKNet_zero {k : ℕ} (hk : 1 ≤ k) :
    evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k) 0 = 0 := by
  rw [evalScalar_phiKNet_eq_on_Icc hk ⟨le_rfl, zero_le_one⟩, Finset.sum_eq_zero (fun j _ ↦ by
    rw [sawtooth_def, Function.iterate_fixed tentMap_zero, mul_zero]), sub_zero]
theorem abs_sq_sub_evalScalar_phiKNet_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x ^ 2 - evalScalar (phiKNet k) relu (inDim_phiKNet k) (outDim_phiKNet k) x| ≤
      (2 : ℝ) ^ (-(2 * (k : ℤ)) - 2) := by
  rw [abs_sub_comm, evalScalar_phiKNet_eq_on_Icc hk hx, yarotsky_sum_sub_sq k hx]
  have hy := sawtooth_mem_Icc k hx; have hpow : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ k := by positivity
  rw [abs_of_nonneg (mul_nonneg hpow (by nlinarith [hy.1, hy.2])),
    show (2 : ℝ) ^ (-(2 * (k : ℤ)) - 2) = (4⁻¹ : ℝ) ^ k * 4⁻¹ by
      rw [show -(2 * (k : ℤ)) - 2 = (-2 : ℤ) * (k : ℤ) + (-2 : ℤ) by ring,
        zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]; norm_num]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (sawtooth k x - 2⁻¹)]) hpow

/-! ### Accuracy-Indexed `[0, 1]` Squaring Network -/

/-- Step count `M = max 1 ⌈(1/2) log_2(ε⁻¹) - 1⌉₊` achieving accuracy `ε` on `[0, 1]`. -/
noncomputable def phiSteps (ε : ℝ) : ℕ := max 1 ⌈(1 / 2 : ℝ) * Real.logb 2 (ε⁻¹) - 1⌉₊
lemma phiSteps_def (ε : ℝ) : phiSteps ε = max 1 ⌈(1 / 2 : ℝ) * Real.logb 2 (ε⁻¹) - 1⌉₊ := by rfl
lemma one_le_phiSteps (ε : ℝ) : 1 ≤ phiSteps ε := le_max_left 1 _
/-- Accuracy-indexed `[0, 1]` squaring network `Φ := Φ_M` with `M = phiSteps ε`. -/
noncomputable def phiEpsNet (ε : ℝ) : ANN := phiKNet (phiSteps ε)
lemma phiEpsNet_def (ε : ℝ) : phiEpsNet ε = phiKNet (phiSteps ε) := by rfl
@[simp, grind =] lemma inDim_phiEpsNet (ε : ℝ) : (phiEpsNet ε).inDim = 1 := by rfl
@[simp, grind =] lemma outDim_phiEpsNet (ε : ℝ) : (phiEpsNet ε).outDim = 1 := by rfl
lemma evalScalar_phiEpsNet_eq (ε x : ℝ) :
    evalScalar (phiEpsNet ε) relu (inDim_phiEpsNet ε) (outDim_phiEpsNet ε) x =
      evalScalar (phiKNet (phiSteps ε)) relu (inDim_phiKNet _) (outDim_phiKNet _) x := by rfl
theorem continuous_evalScalar_phiEpsNet (ε : ℝ) :
    Continuous (evalScalar (phiEpsNet ε) relu (inDim_phiEpsNet ε) (outDim_phiEpsNet ε)) :=
  continuous_evalScalar_phiKNet (phiSteps ε)
theorem dims_phiEpsNet (ε : ℝ) : (phiEpsNet ε).dims = 1 :: List.replicate (phiSteps ε) 4 ++ [1] :=
  dims_phiKNet (one_le_phiSteps ε)
@[simp, grind =] lemma length_phiEpsNet (ε : ℝ) : (phiEpsNet ε).length = phiSteps ε + 1 :=
  length_phiKNet (one_le_phiSteps ε)
lemma two_le_length_phiEpsNet (ε : ℝ) : 2 ≤ (phiEpsNet ε).length := by
  have := one_le_phiSteps ε; rw [length_phiEpsNet]; omega
lemma dimAt_phiEpsNet_of_lt (ε : ℝ) {i : ℕ} (hi0 : 1 ≤ i) (hiL : i < (phiEpsNet ε).length) :
    (phiEpsNet ε).dimAt i = 4 := by
  rw [length_phiEpsNet] at hiL
  rw [phiEpsNet_def, dimAt_phiKNet (one_le_phiSteps ε) (by omega), ite_eq_right (by omega)]
@[simp, grind =] lemma dimAt_phiEpsNet_one (ε : ℝ) : (phiEpsNet ε).dimAt 1 = 4 :=
  dimAt_phiEpsNet_of_lt ε le_rfl (two_le_length_phiEpsNet ε)
@[simp, grind =] lemma dimAt_phiEpsNet_hiddenLength (ε : ℝ) :
    (phiEpsNet ε).dimAt (phiEpsNet ε).hiddenLength = 4 := by
  have := two_le_length_phiEpsNet ε; rw [hiddenLength_def]
  exact dimAt_phiEpsNet_of_lt ε (by omega) (by omega)
lemma paramCount_phiEpsNet (ε : ℝ) : (phiEpsNet ε).paramCount = 20 * phiSteps ε - 7 :=
  paramCount_phiKNet (one_le_phiSteps ε)
theorem evalScalar_phiEpsNet_outside (ε : ℝ) {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    evalScalar (phiEpsNet ε) relu (inDim_phiEpsNet ε) (outDim_phiEpsNet ε) x = relu x :=
  evalScalar_phiKNet_outside (one_le_phiSteps ε) hx
theorem evalScalar_phiEpsNet_nonneg (ε x : ℝ) :
    0 ≤ evalScalar (phiEpsNet ε) relu (inDim_phiEpsNet ε) (outDim_phiEpsNet ε) x :=
  evalScalar_phiKNet_nonneg (one_le_phiSteps ε) x
@[simp, grind =] lemma evalScalar_phiEpsNet_zero (ε : ℝ) :
    evalScalar (phiEpsNet ε) relu (inDim_phiEpsNet ε) (outDim_phiEpsNet ε) 0 = 0 :=
  evalScalar_phiKNet_zero (one_le_phiSteps ε)
theorem abs_sq_sub_evalScalar_phiEpsNet_le_two_zpow (ε : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x ^ 2 - evalScalar (phiEpsNet ε) relu (inDim_phiEpsNet ε) (outDim_phiEpsNet ε) x| ≤
      (2 : ℝ) ^ (-(2 * (phiSteps ε : ℤ)) - 2) :=
  abs_sq_sub_evalScalar_phiKNet_le (one_le_phiSteps ε) hx
theorem abs_sq_sub_evalScalar_phiEpsNet_le {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x ^ 2 - evalScalar (phiEpsNet ε) relu (inDim_phiEpsNet ε) (outDim_phiEpsNet ε) x| ≤ ε := by
  refine (abs_sq_sub_evalScalar_phiEpsNet_le_two_zpow ε hx).trans ?_
  have hM : (1 / 2 : ℝ) * Real.logb 2 (ε⁻¹) - 1 ≤ (phiSteps ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hexp : ((-(2 * (phiSteps ε : ℤ)) - 2 : ℤ) : ℝ) ≤ Real.logb 2 ε := by
    have := Real.logb_inv 2 ε; push_cast; linarith
  rw [← Real.rpow_intCast]; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq
    (Real.rpow_logb (by norm_num) (by norm_num) hε)
private lemma phiSteps_eq_one_or_lt {ε : ℝ} (hε : 0 < ε) :
    phiSteps ε = 1 ∨ (phiSteps ε : ℝ) < (1 / 2 : ℝ) * Real.logb 2 (ε⁻¹) := by
  have h16 : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rcases le_or_gt (ε⁻¹) 16 with hle | hgt
  · have hlog := (Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hε) hle).trans_eq h16
    exact Or.inl <| by
      rw [phiSteps_def, max_eq_left (Nat.ceil_le.mpr (by rw [Nat.cast_one]; linarith))]
  · have hlog := h16.symm.trans_lt (Real.logb_lt_logb (by norm_num) (by norm_num) hgt)
    let y : ℝ := (1 / 2 : ℝ) * Real.logb 2 (ε⁻¹) - 1
    have hc : 1 ≤ ⌈y⌉₊ := by
      exact_mod_cast ((show 1 < y by dsimp only [y]; linarith).trans_le (Nat.le_ceil y)).le
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ y by dsimp only [y]; linarith)
    refine Or.inr ?_; rw [phiSteps_def, show max 1 ⌈y⌉₊ = ⌈y⌉₊ from max_eq_right hc]
    dsimp only [y] at hlt ⊢; linarith
theorem length_phiEpsNet_le {ε : ℝ} (hε : 0 < ε) :
    ((phiEpsNet ε).length : ℝ) ≤ max ((1 / 2 : ℝ) * Real.logb 2 (ε⁻¹) + 1) 2 := by
  rw [length_phiEpsNet, Nat.cast_add, Nat.cast_one]; rcases phiSteps_eq_one_or_lt hε with h1 | hlt
  · rw [h1, Nat.cast_one]; exact le_trans (by norm_num) (le_max_right _ _)
  · exact le_trans (by linarith) (le_max_left _ _)
theorem paramCount_phiEpsNet_le {ε : ℝ} (hε : 0 < ε) :
    ((phiEpsNet ε).paramCount : ℝ) ≤ max (10 * Real.logb 2 (ε⁻¹) - 7) 13 := by
  have hsub : 7 ≤ 20 * phiSteps ε := by have := one_le_phiSteps ε; omega
  rw [paramCount_phiEpsNet, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rcases phiSteps_eq_one_or_lt hε with h1 | hlt
  · rw [h1, Nat.cast_one]; exact le_trans (by norm_num) (le_max_right _ _)
  · exact le_trans (by linarith) (le_max_left _ _)

/-! ### Global Squaring Network on `ℝ` -/

/-- Internal accuracy parameter `δ = 2 ^ (-2 / (q - 2)) * ε ^ (q / (q - 2))` of `sqrNet`. -/
noncomputable def sqrDelta (q ε : ℝ) : ℝ := (2 : ℝ) ^ ((-2 : ℝ) / (q - 2)) * ε ^ (q / (q - 2))
lemma sqrDelta_def (q ε : ℝ) :
    sqrDelta q ε = (2 : ℝ) ^ ((-2 : ℝ) / (q - 2)) * ε ^ (q / (q - 2)) := by rfl
lemma sqrDelta_pos {q ε : ℝ} (hε : 0 < ε) : 0 < sqrDelta q ε :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hε _)
/-- Input scaling factor `α = (ε / 2) ^ (1 / (q - 2))` of `sqrNet`. -/
noncomputable def sqrAlpha (q ε : ℝ) : ℝ := (ε / 2) ^ ((1 : ℝ) / (q - 2))
lemma sqrAlpha_def (q ε : ℝ) : sqrAlpha q ε = (ε / 2) ^ ((1 : ℝ) / (q - 2)) := by rfl
lemma sqrAlpha_pos {q ε : ℝ} (hε : 0 < ε) : 0 < sqrAlpha q ε :=
  Real.rpow_pos_of_pos (by linarith) _
private lemma inv_sqrAlpha_sq_mul_sqrDelta {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) :
    (sqrAlpha q ε)⁻¹ ^ 2 * sqrDelta q ε = ε := by
  have hprod : (sqrAlpha q ε) ^ 2 * ε = sqrDelta q ε := by
    rw [sqrAlpha_def, sqrDelta_def, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by linarith : 0 ≤ ε / 2), div_eq_mul_inv ε 2,
      Real.mul_rpow hε.le (by norm_num)]
    have h2 : ((2 : ℝ)⁻¹) ^ ((1 : ℝ) / (q - 2) * (2 : ℕ)) = (2 : ℝ) ^ ((-2 : ℝ) / (q - 2)) := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; push_cast; ring
    rw [h2, mul_comm (ε ^ _), mul_assoc]; congr 1; nth_rw 2 [← Real.rpow_one ε]
    rw [← Real.rpow_add hε]; congr 1; push_cast; field_simp [show q - 2 ≠ 0 by linarith]; ring
  rw [← hprod, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 (sqrAlpha_pos hε).ne')]
private lemma logb_two_sqrDelta_inv {q ε : ℝ} (hε : 0 < ε) :
    Real.logb 2 ((sqrDelta q ε)⁻¹) = 2 / (q - 2) + (q / (q - 2)) * Real.logb 2 (ε⁻¹) := by
  have h1 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((-2 : ℝ) / (q - 2))).ne'
  have h2 := (Real.rpow_pos_of_pos hε (q / (q - 2))).ne'
  rw [sqrDelta_def, mul_inv, Real.logb_mul (inv_ne_zero h1) (inv_ne_zero h2), Real.logb_inv,
    Real.logb_rpow (by norm_num) (by norm_num), ← Real.inv_rpow hε.le,
    Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.mpr hε)]; ring

/-- Global squaring network constructed from a `[0, 1]` squaring network `Φ` via symmetric
rescaling by `sqrAlpha q ε`. -/
noncomputable def sqrFromPhi (q ε : ℝ) (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) : ANN :=
  sameDepthSum Φ.length 1 1
    (fun i : Fin 2 ↦ scalarLeftMul ((sqrAlpha q ε)⁻¹ ^ 2)
      (scalarRightMul Φ (![sqrAlpha q ε, -sqrAlpha q ε] i))) (fun _ ↦ by simp)
    (fun _ ↦ (inDim_scalarLeftMul _ _).trans ((inDim_scalarRightMul _ _).trans hin))
    (fun _ ↦ (outDim_scalarLeftMul _ _).trans ((outDim_scalarRightMul _ _).trans hout))
lemma sqrFromPhi_def (q ε : ℝ) (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    sqrFromPhi q ε Φ hin hout = sameDepthSum Φ.length 1 1
      (fun i : Fin 2 ↦ scalarLeftMul ((sqrAlpha q ε)⁻¹ ^ 2)
        (scalarRightMul Φ (![sqrAlpha q ε, -sqrAlpha q ε] i))) (fun _ ↦ by simp)
      (fun _ ↦ (inDim_scalarLeftMul _ _).trans ((inDim_scalarRightMul _ _).trans hin))
      (fun _ ↦ (outDim_scalarLeftMul _ _).trans ((outDim_scalarRightMul _ _).trans hout)) := by rfl

section SqrFromPhiAPI
variable (q ε : ℝ) (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
@[simp, grind =] lemma inDim_sqrFromPhi : (sqrFromPhi q ε Φ hin hout).inDim = 1 := by rfl
@[simp, grind =] lemma outDim_sqrFromPhi : (sqrFromPhi q ε Φ hin hout).outDim = 1 := by rfl
@[simp, grind =] lemma length_sqrFromPhi : (sqrFromPhi q ε Φ hin hout).length = Φ.length :=
  length_sameDepthSum Φ.one_le_length 1 1 _ _ _ _
lemma dimAt_sqrFromPhi_of_lt {i : ℕ} (hi0 : 1 ≤ i) (hiL : i < Φ.length) :
    (sqrFromPhi q ε Φ hin hout).dimAt i = 2 * Φ.dimAt i := by
  rw [sqrFromPhi_def, dimAt_sameDepthSum_of_lt _ _ _ _ _ _ _ hi0 hiL, Fin.sum_univ_two]
  simp only [dimAt_scalarLeftMul, dimAt_scalarRightMul]; ring
theorem paramCount_sqrFromPhi_le : (sqrFromPhi q ε Φ hin hout).paramCount ≤ 4 * Φ.paramCount := by
  rw [sqrFromPhi_def]; simpa using paramCount_sameDepthSum_le (by decide : 1 ≤ 2) Φ.length 1 1 _ _ _
    _ Φ rfl hin hout (fun _ _ ↦ by simp)
@[simp, grind =] theorem evalScalar_sqrFromPhi (a : ℝ → ℝ)
    (hinS : (sqrFromPhi q ε Φ hin hout).inDim = 1)
    (houtS : (sqrFromPhi q ε Φ hin hout).outDim = 1) (x : ℝ) :
    evalScalar (sqrFromPhi q ε Φ hin hout) a hinS houtS x = (sqrAlpha q ε)⁻¹ ^ 2 *
      (evalScalar Φ a hin hout (sqrAlpha q ε * x) +
        evalScalar Φ a hin hout (-sqrAlpha q ε * x)) := by
  rw [evalScalar_apply]; dsimp only [sqrFromPhi] at hinS houtS ⊢
  rw [realizeAt_sameDepthSum, Finset.sum_apply, Fin.sum_univ_two]
  have hb (r : ℝ) (h1 : (scalarLeftMul ((sqrAlpha q ε)⁻¹ ^ 2) (scalarRightMul Φ r)).inDim = 1)
      (h2 : (scalarLeftMul ((sqrAlpha q ε)⁻¹ ^ 2) (scalarRightMul Φ r)).outDim = 1) :
      (scalarLeftMul ((sqrAlpha q ε)⁻¹ ^ 2) (scalarRightMul Φ r)).realizeAt a h1 h2 (fun _ ↦ x) 0 =
        (sqrAlpha q ε)⁻¹ ^ 2 * evalScalar Φ a hin hout (r * x) := by
    have hs := evalScalar_scalarLeftMul ((sqrAlpha q ε)⁻¹ ^ 2) (scalarRightMul Φ r)
      ((inDim_scalarRightMul Φ r).trans hin) ((outDim_scalarRightMul Φ r).trans hout) a x
    rw [evalScalar_scalarRightMul, evalScalar_apply] at hs
    rwa [Subsingleton.elim h1 _, Subsingleton.elim h2 _]
  rw [hb _ _ _, hb _ _ _]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
theorem evalScalar_sqrFromPhi_nonneg
    (hout_Icc : ∀ y : ℝ, y ∉ Icc (0 : ℝ) 1 → evalScalar Φ relu hin hout y = relu y)
    (hnonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ evalScalar Φ relu hin hout y) (x : ℝ) :
    0 ≤ evalScalar (sqrFromPhi q ε Φ hin hout) relu
      (inDim_sqrFromPhi q ε Φ hin hout) (outDim_sqrFromPhi q ε Φ hin hout) x := by
  have hall (y : ℝ) : 0 ≤ evalScalar Φ relu hin hout y := by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact hnonneg y hy
    · rw [hout_Icc y hy]; exact relu_nonneg y
  rw [evalScalar_sqrFromPhi]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (hall _) (hall _))
end SqrFromPhiAPI

/-- Complete specification of `sqrFromPhi q ε Φ` (`0 < ε`, `2 < q`) for a nonnegative `[0, 1]`
squaring network `Φ` agreeing with `relu` outside `[0, 1]`. -/
theorem sqrFromPhi_spec {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (Φ : ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1)
    (hout_Icc : ∀ x : ℝ, x ∉ Icc (0 : ℝ) 1 → evalScalar Φ relu hin hout x = relu x)
    (hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ evalScalar Φ relu hin hout x)
    (hacc_Icc : ∀ x ∈ Icc (0 : ℝ) 1, |x ^ 2 - evalScalar Φ relu hin hout x| ≤ sqrDelta q ε)
    (hL : (Φ.length : ℝ) ≤ max ((1 / 2 : ℝ) * Real.logb 2 ((sqrDelta q ε)⁻¹) + 1) 2)
    (hP : (Φ.paramCount : ℝ) ≤ max (10 * Real.logb 2 ((sqrDelta q ε)⁻¹) - 7) 13) :
    let hinS := inDim_sqrFromPhi q ε Φ hin hout; let houtS := outDim_sqrFromPhi q ε Φ hin hout
    Continuous (evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS) ∧
    evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS 0 = 0 ∧
    (∀ x : ℝ, 0 ≤ evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS x ∧
      evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS x ≤ ε + |x| ^ 2) ∧
    (∀ x : ℝ, |x ^ 2 - evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS x| ≤
      ε * max 1 (|x| ^ q)) ∧ ((sqrFromPhi q ε Φ hin hout).length : ℝ) ≤
      max (1 + 1 / (q - 2) + (q / (2 * (q - 2))) * Real.logb 2 (ε⁻¹)) 2 ∧
    ((sqrFromPhi q ε Φ hin hout).paramCount : ℝ) ≤
      max ((40 * q / (q - 2)) * Real.logb 2 (ε⁻¹) + 80 / (q - 2) - 28) 52 := by
  intro hinS houtS
  have h0 : evalScalar Φ relu hin hout 0 = 0 := ((isClosed_eq
    (continuous_evalScalar Φ continuous_relu hin hout) continuous_relu).closure_subset_iff.mpr
      (fun x (hx : x ∈ Iio (0 : ℝ)) ↦ hout_Icc x fun m ↦ by linarith [mem_Iio.mp hx, m.1])
      (by rw [closure_Iio]; exact le_rfl)).trans relu_zero
  have hneg (z : ℝ) (hz : z ≤ 0) : evalScalar Φ relu hin hout z = 0 := by
    rcases eq_or_lt_of_le hz with rfl | _ <;>
      [exact h0; exact (hout_Icc z fun m ↦ by linarith [m.1]).trans (relu_eq_zero_of_nonpos hz)]
  have hsym (y : ℝ) : evalScalar Φ relu hin hout y + evalScalar Φ relu hin hout (-y) =
      evalScalar Φ relu hin hout |y| := by
    rcases le_total 0 y with h | h <;>
      [rw [hneg (-y) (by linarith), add_zero, abs_of_nonneg h];
       rw [hneg y h, zero_add, abs_of_nonpos h]]
  have hα : 0 < sqrAlpha q ε := sqrAlpha_pos hε
  have hpt (x : ℝ) : |evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS x| ≤ ε + |x| ^ 2 ∧
      |x ^ 2 - evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS x| ≤
        ε * max 1 (|x| ^ q) := by
    set v := evalScalar (sqrFromPhi q ε Φ hin hout) relu hinS houtS x; set y : ℝ := sqrAlpha q ε * x
    have hv : v = (sqrAlpha q ε)⁻¹ ^ 2 * evalScalar Φ relu hin hout |y| := by
      rw [show v = _ from evalScalar_sqrFromPhi _ _ _ _ _ _ _ _ _,
        show -sqrAlpha q ε * x = -y by ring, hsym y]
    rcases le_or_gt |y| 1 with hy | hy
    · have herr : |x ^ 2 - v| ≤ ε := by
        rw [hv, show x ^ 2 = (sqrAlpha q ε)⁻¹ ^ 2 * |y| ^ 2 by
          rw [sq_abs]; dsimp only [y]; field_simp [hα.ne'], ← mul_sub, abs_mul,
          abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (hacc_Icc |y| ⟨abs_nonneg y, hy⟩)
          (sq_nonneg _)).trans_eq (inv_sqrAlpha_sq_mul_sqrDelta hε hq)
      have htri := (show |v| = |x ^ 2 - (x ^ 2 - v)| by ring_nf).trans_le ((abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (sq_nonneg x), add_comm]))
      exact ⟨by rw [sq_abs]; linarith, herr.trans (le_mul_of_one_le_right hε.le (le_max_left _ _))⟩
    · have hyabs : |y| = sqrAlpha q ε * |x| := by dsimp only [y]; rw [abs_mul, abs_of_pos hα]
      have hval : v = (sqrAlpha q ε)⁻¹ * |x| := by
        rw [hv, hout_Icc |y| (fun m ↦ by linarith [m.2]), relu_eq_self_of_nonneg (abs_nonneg y),
          hyabs]; field_simp [hα.ne']
      have hlt : (sqrAlpha q ε)⁻¹ < |x| := (inv_lt_iff_one_lt_mul₀' hα).mpr (by linarith)
      have hxpos : 0 < |x| := lt_trans (inv_pos.mpr hα) hlt
      have hle_sq : (sqrAlpha q ε)⁻¹ * |x| ≤ x ^ 2 := by
        nlinarith [sq_abs x, mul_le_mul_of_nonneg_right hlt.le hxpos.le]
      have hp := Real.one_le_rpow (hyabs ▸ hy.le) (by linarith : 0 ≤ q - 2)
      rw [Real.mul_rpow hα.le hxpos.le, sqrAlpha_def, ← Real.rpow_mul (by linarith),
        one_div_mul_cancel (by linarith), Real.rpow_one] at hp
      have h2 := mul_le_mul_of_nonneg_right hp (sq_nonneg |x|)
      rw [one_mul, mul_assoc, ← Real.rpow_natCast |x| 2, ← Real.rpow_add hxpos,
        show q - 2 + (2 : ℕ) = q by push_cast; ring, Real.rpow_natCast, sq_abs] at h2
      have hx2_le : x ^ 2 ≤ ε * |x| ^ q :=
        by linarith [mul_nonneg hε.le (Real.rpow_nonneg hxpos.le q)]
      exact ⟨by rw [hval, abs_of_nonneg (by positivity), sq_abs]; linarith, hval ▸
        (abs_of_nonneg (sub_nonneg.mpr hle_sq)).trans_le ((sub_le_self _ (by positivity)).trans
          (hx2_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)))⟩
  refine ⟨continuous_evalScalar _ continuous_relu _ _,
    by rw [evalScalar_sqrFromPhi, mul_zero, mul_zero, h0]; ring,
    fun x ↦ ⟨evalScalar_sqrFromPhi_nonneg q ε Φ hin hout hout_Icc hnonneg x,
      (le_abs_self _).trans (hpt x).1⟩,
    fun x ↦ (hpt x).2, ?_, ?_⟩
  · rw [length_sqrFromPhi]; refine hL.trans ?_; rw [logb_two_sqrDelta_inv hε]
    exact max_le_max (le_of_eq (by field_simp [show q - 2 ≠ 0 by linarith]; ring)) le_rfl
  · have h4 : ((sqrFromPhi q ε Φ hin hout).paramCount : ℝ) ≤ 4 * (Φ.paramCount : ℝ) := by
      exact_mod_cast paramCount_sqrFromPhi_le q ε Φ hin hout
    refine h4.trans ((mul_le_mul_of_nonneg_left hP (by norm_num)).trans ?_)
    rw [mul_max_of_nonneg _ _ (by norm_num), logb_two_sqrDelta_inv hε]
    exact max_le_max (le_of_eq (by field_simp [show q - 2 ≠ 0 by linarith]; ring)) (by norm_num)

theorem sqrFromPhi_neg_counterexample : ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
    Continuous (evalScalar Φ relu hin hout) ∧
    (Φ.length : ℝ) ≤ max ((1 / 2 : ℝ) * Real.logb 2 ((sqrDelta 4 4)⁻¹) + 1) 2 ∧
    (Φ.paramCount : ℝ) ≤ max (10 * Real.logb 2 ((sqrDelta 4 4)⁻¹) - 7) 13 ∧
    (∀ y : ℝ, y ∉ Icc (0 : ℝ) 1 → evalScalar Φ relu hin hout y = relu y) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, |y ^ 2 - evalScalar Φ relu hin hout y| ≤ sqrDelta 4 4) ∧
    evalScalar (sqrFromPhi 4 4 Φ hin hout) relu (inDim_sqrFromPhi 4 4 Φ hin hout)
      (outDim_sqrFromPhi 4 4 Φ hin hout) (1 / (2 * Real.sqrt 2)) < 0 := by
  let L₁ : AffineLayer 1 3 := ⟨Matrix.of fun _ _ ↦ 1, fun | 0 => 0 | 1 => -(1 / 2) | 2 => -1⟩
  let L₂ : AffineLayer 3 1 := ⟨Matrix.of fun _ j ↦ match j with | 0 => -1 | 1 => 4 | 2 => -2, 0⟩
  let Φ : ANN := ANN.mk 1 1 (ANNChain.cons L₁ (ANNChain.single L₂))
  have heval (y : ℝ) : evalScalar Φ relu rfl rfl y = relu y - tentMap y := by
    simp only [evalScalar_apply, realizeAt_rfl, Φ, L₁, L₂, realize_mk, ANNChain.realize_cons,
      ANNChain.realize_single, AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply,
      Fin.isValue, one_mul, add_zero, ← sub_eq_add_neg, tentMap_def]; ring
  have hδ : sqrDelta 4 4 = 8 := by rw [sqrDelta_def]; norm_num
  have hα : sqrAlpha 4 4 = Real.sqrt 2 := by rw [sqrAlpha_def, Real.sqrt_eq_rpow]; norm_num
  refine ⟨Φ, rfl, rfl, continuous_evalScalar Φ continuous_relu rfl rfl,
    le_trans (by norm_num : ((2 : ℕ) : ℝ) ≤ 2) (le_max_right _ _),
    by rw [show Φ.paramCount = 10 by rw [paramCount_eq_sum_dimAt]; decide]
       exact le_trans (by norm_num) (le_max_right _ _),
    fun y hy ↦ by rw [heval y, tentMap_eq_zero_of_not_mem_Icc hy, sub_zero], fun y hy ↦ by
      have ht := tentMap_mem_Icc hy; rw [heval y, relu_eq_self_of_nonneg hy.1, hδ, abs_le]
      constructor <;> nlinarith [hy.1, hy.2, ht.1, ht.2, sq_nonneg y], ?_⟩
  rw [evalScalar_sqrFromPhi, hα]; have hs2 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  rw [show Real.sqrt 2 * (1 / (2 * Real.sqrt 2)) = 1 / 2 by field_simp [hs2],
    show -Real.sqrt 2 * (1 / (2 * Real.sqrt 2)) = -(1 / 2) by field_simp [hs2],
    heval (1 / 2), heval (-(1 / 2)), show tentMap (1 / 2) = 1 by norm_num [tentMap_def, relu_def],
    tentMap_eq_zero_of_not_mem_Icc (fun h : -(1 / 2 : ℝ) ∈ Icc 0 1 ↦ by linarith [h.1]),
    relu_eq_self_of_nonneg (by norm_num), relu_eq_zero_of_nonpos (by norm_num)]
  nlinarith [show 0 < (Real.sqrt 2)⁻¹ ^ 2 by positivity]

/-- Concrete global squaring network `sqr^{q,ε} := sqrFromPhi q ε (phiEpsNet (sqrDelta q ε))`. -/
noncomputable def sqrNet (q ε : ℝ) : ANN :=
  sqrFromPhi q ε (phiEpsNet (sqrDelta q ε)) (inDim_phiEpsNet _) (outDim_phiEpsNet _)
lemma sqrNet_def (q ε : ℝ) : sqrNet q ε =
    sqrFromPhi q ε (phiEpsNet (sqrDelta q ε)) (inDim_phiEpsNet _) (outDim_phiEpsNet _) := by rfl
@[simp, grind =] lemma inDim_sqrNet (q ε : ℝ) : (sqrNet q ε).inDim = 1 := by rfl
@[simp, grind =] lemma outDim_sqrNet (q ε : ℝ) : (sqrNet q ε).outDim = 1 := by rfl
lemma length_sqrNet (q ε : ℝ) : (sqrNet q ε).length = phiSteps (sqrDelta q ε) + 1 := by
  rw [sqrNet_def, length_sqrFromPhi, length_phiEpsNet]
lemma two_le_length_sqrNet (q ε : ℝ) : 2 ≤ (sqrNet q ε).length := by
  rw [sqrNet_def, length_sqrFromPhi]; exact two_le_length_phiEpsNet _
lemma dimAt_sqrNet_of_lt (q ε : ℝ) {i : ℕ} (hi0 : 1 ≤ i) (hiL : i < (sqrNet q ε).length) :
    (sqrNet q ε).dimAt i = 8 := by
  rw [sqrNet_def, length_sqrFromPhi] at hiL
  rw [sqrNet_def, dimAt_sqrFromPhi_of_lt _ _ _ _ _ hi0 hiL, dimAt_phiEpsNet_of_lt _ hi0 hiL]
@[simp, grind =] lemma dimAt_sqrNet_one (q ε : ℝ) : (sqrNet q ε).dimAt 1 = 8 :=
  dimAt_sqrNet_of_lt q ε le_rfl (two_le_length_sqrNet q ε)
@[simp, grind =] lemma dimAt_sqrNet_hiddenLength (q ε : ℝ) :
    (sqrNet q ε).dimAt (sqrNet q ε).hiddenLength = 8 := by
  have := two_le_length_sqrNet q ε; rw [hiddenLength_def]
  exact dimAt_sqrNet_of_lt q ε (by omega) (by omega)
lemma evalScalar_sqrNet (q ε x : ℝ) :
    evalScalar (sqrNet q ε) relu (inDim_sqrNet q ε) (outDim_sqrNet q ε) x = (sqrAlpha q ε)⁻¹ ^ 2 *
      (evalScalar (phiEpsNet (sqrDelta q ε)) relu (inDim_phiEpsNet _) (outDim_phiEpsNet _)
        (sqrAlpha q ε * x) + evalScalar (phiEpsNet (sqrDelta q ε)) relu (inDim_phiEpsNet _)
          (outDim_phiEpsNet _) (-sqrAlpha q ε * x)) :=
  evalScalar_sqrFromPhi q ε (phiEpsNet (sqrDelta q ε)) _ _ relu _ _ x
theorem continuous_evalScalar_sqrNet (q ε : ℝ) :
    Continuous (evalScalar (sqrNet q ε) relu (inDim_sqrNet q ε) (outDim_sqrNet q ε)) :=
  continuous_evalScalar _ continuous_relu _ _
@[simp, grind =] theorem evalScalar_sqrNet_zero (q ε : ℝ) :
    evalScalar (sqrNet q ε) relu (inDim_sqrNet q ε) (outDim_sqrNet q ε) 0 = 0 := by
  rw [evalScalar_sqrNet, mul_zero, mul_zero, evalScalar_phiEpsNet_zero]; ring
theorem evalScalar_sqrNet_nonneg (q ε x : ℝ) :
    0 ≤ evalScalar (sqrNet q ε) relu (inDim_sqrNet q ε) (outDim_sqrNet q ε) x :=
  evalScalar_sqrFromPhi_nonneg q ε _ _ _ (fun _ ↦ evalScalar_phiEpsNet_outside _)
    (fun y _ ↦ evalScalar_phiEpsNet_nonneg _ y) x
theorem evalScalar_sqrNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (x : ℝ) :
    evalScalar (sqrNet q ε) relu (inDim_sqrNet q ε) (outDim_sqrNet q ε) x ≤ ε + |x| ^ 2 :=
  ((sqrFromPhi_spec hε hq _ _ _ (fun _ ↦ evalScalar_phiEpsNet_outside _)
    (fun y _ ↦ evalScalar_phiEpsNet_nonneg _ y)
    (fun _ ↦ abs_sq_sub_evalScalar_phiEpsNet_le (sqrDelta_pos hε))
    (length_phiEpsNet_le (sqrDelta_pos hε)) (paramCount_phiEpsNet_le (sqrDelta_pos hε))).2.2.1 x).2
theorem abs_sq_sub_evalScalar_sqrNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (x : ℝ) :
    |x ^ 2 - evalScalar (sqrNet q ε) relu (inDim_sqrNet q ε) (outDim_sqrNet q ε) x| ≤
      ε * max 1 (|x| ^ q) :=
  (sqrFromPhi_spec hε hq _ _ _ (fun _ ↦ evalScalar_phiEpsNet_outside _)
    (fun y _ ↦ evalScalar_phiEpsNet_nonneg _ y)
    (fun _ ↦ abs_sq_sub_evalScalar_phiEpsNet_le (sqrDelta_pos hε))
    (length_phiEpsNet_le (sqrDelta_pos hε)) (paramCount_phiEpsNet_le (sqrDelta_pos hε))).2.2.2.1 x
theorem length_sqrNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) : ((sqrNet q ε).length : ℝ) ≤
    max (1 + 1 / (q - 2) + (q / (2 * (q - 2))) * Real.logb 2 (ε⁻¹)) 2 :=
  (sqrFromPhi_spec hε hq _ _ _ (fun _ ↦ evalScalar_phiEpsNet_outside _)
    (fun y _ ↦ evalScalar_phiEpsNet_nonneg _ y)
    (fun _ ↦ abs_sq_sub_evalScalar_phiEpsNet_le (sqrDelta_pos hε))
    (length_phiEpsNet_le (sqrDelta_pos hε)) (paramCount_phiEpsNet_le (sqrDelta_pos hε))).2.2.2.2.1
theorem paramCount_sqrNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) : ((sqrNet q ε).paramCount : ℝ) ≤
    max ((40 * q / (q - 2)) * Real.logb 2 (ε⁻¹) + 80 / (q - 2) - 28) 52 :=
  (sqrFromPhi_spec hε hq _ _ _ (fun _ ↦ evalScalar_phiEpsNet_outside _)
    (fun y _ ↦ evalScalar_phiEpsNet_nonneg _ y)
    (fun _ ↦ abs_sq_sub_evalScalar_phiEpsNet_le (sqrDelta_pos hε))
    (length_phiEpsNet_le (sqrDelta_pos hε)) (paramCount_phiEpsNet_le (sqrDelta_pos hε))).2.2.2.2.2

/-! ### Binary Product Network on `ℝ²` -/

/-- Internal accuracy parameter `δ = ε * (2 ^ (q - 1) + 1)⁻¹` of `prdNet`. -/
noncomputable def prdDelta (q ε : ℝ) : ℝ := ε * ((2 : ℝ) ^ (q - 1) + 1)⁻¹
lemma prdDelta_def (q ε : ℝ) : prdDelta q ε = ε * ((2 : ℝ) ^ (q - 1) + 1)⁻¹ := by rfl
lemma prdDelta_pos {q ε : ℝ} (hε : 0 < ε) : 0 < prdDelta q ε :=
  mul_pos hε (inv_pos.mpr (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (q - 1)]))
/-- Polarization `1 × 2` matrix `A_1 = [1, 1]`. -/
def prdMat₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 1
lemma prdMat₁_def : prdMat₁ = Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 1 := by rfl
/-- Coordinate projection `1 × 2` matrix `A_2 = [1, 0]`. -/
def prdMat₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 0
lemma prdMat₂_def : prdMat₂ = Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 0 := by rfl
/-- Coordinate projection `1 × 2` matrix `A_3 = [0, 1]`. -/
def prdMat₃ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with | 0 => 0 | 1 => 1
lemma prdMat₃_def : prdMat₃ = Matrix.of fun _ j ↦ match j with | 0 => 0 | 1 => 1 := by rfl
/-- Evaluate a binary-input, scalar-output `ANN` on `(x, y) ∈ ℝ²` under activation `a`. -/
def evalBin (Γ : ANN) (a : ℝ → ℝ) (hin : Γ.inDim = 2) (hout : Γ.outDim = 1) (x y : ℝ) : ℝ :=
  Γ.realizeAt a hin hout ![x, y] 0
lemma evalBin_def (Γ : ANN) (a : ℝ → ℝ) (hin : Γ.inDim = 2) (hout : Γ.outDim = 1) :
    evalBin Γ a hin hout = fun x y ↦ Γ.realizeAt a hin hout ![x, y] 0 := by rfl
lemma evalBin_apply (Γ : ANN) (a : ℝ → ℝ) (hin : Γ.inDim = 2) (hout : Γ.outDim = 1) (x y : ℝ) :
    evalBin Γ a hin hout x y = Γ.realizeAt a hin hout ![x, y] 0 := by rfl
theorem continuous_evalBin (Γ : ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Γ.inDim = 2) (hout : Γ.outDim = 1) :
    Continuous (fun p : ℝ × ℝ ↦ evalBin Γ a hin hout p.1 p.2) :=
  (continuous_apply (0 : Fin 1)).comp ((Γ.continuous_realizeAt ha hin hout).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd]))
/-- Binary product network constructed from a scalar squaring network `Ψ` via polarization. -/
noncomputable def prdFromSqr (Ψ : ANN) (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1) : ANN :=
  sameDepthSum Ψ.length 1 2
    (fun k : Fin 3 ↦ scalarLeftMul (![(1 / 2 : ℝ), -(1 / 2), -(1 / 2)] k)
      (Ψ.comp (matrixANN (![prdMat₁, prdMat₂, prdMat₃] k)) (hin.trans (outDim_matrixANN _).symm)))
    (fun _ ↦ by
      have := Ψ.one_le_length; rw [length_scalarLeftMul, length_comp, length_matrixANN]; omega)
    (fun _ ↦ (inDim_scalarLeftMul _ _).trans ((inDim_comp _ _ _).trans (inDim_matrixANN _)))
    (fun _ ↦ (outDim_scalarLeftMul _ _).trans ((outDim_comp _ _ _).trans hout))
lemma prdFromSqr_def (Ψ : ANN) (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1) :
    prdFromSqr Ψ hin hout = sameDepthSum Ψ.length 1 2
      (fun k : Fin 3 ↦ scalarLeftMul (![(1 / 2 : ℝ), -(1 / 2), -(1 / 2)] k)
        (Ψ.comp (matrixANN (![prdMat₁, prdMat₂, prdMat₃] k)) (hin.trans (outDim_matrixANN _).symm)))
      (fun _ ↦ by
        have := Ψ.one_le_length; rw [length_scalarLeftMul, length_comp, length_matrixANN]; omega)
      (fun _ ↦ (inDim_scalarLeftMul _ _).trans ((inDim_comp _ _ _).trans (inDim_matrixANN _)))
      (fun _ ↦ (outDim_scalarLeftMul _ _).trans ((outDim_comp _ _ _).trans hout)) := by rfl

section PrdFromSqrAPI
variable (Ψ : ANN) (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1)
@[simp, grind =] lemma inDim_prdFromSqr : (prdFromSqr Ψ hin hout).inDim = 2 := by rfl
@[simp, grind =] lemma outDim_prdFromSqr : (prdFromSqr Ψ hin hout).outDim = 1 := by rfl
@[simp, grind =] lemma length_prdFromSqr : (prdFromSqr Ψ hin hout).length = Ψ.length :=
  length_sameDepthSum Ψ.one_le_length 1 2 _ _ _ _
lemma dimAt_prdFromSqr_of_lt {j : ℕ} (hj0 : 1 ≤ j) (hjL : j < Ψ.length) :
    (prdFromSqr Ψ hin hout).dimAt j = 3 * Ψ.dimAt j := by
  rw [prdFromSqr_def, dimAt_sameDepthSum_of_lt _ _ _ _ _ _ _ hj0 hjL, Fin.sum_univ_three]
  simp only [dimAt_scalarLeftMul, dimAt_comp, length_matrixANN,
    ite_eq_right (by omega : ¬ j < 1), Nat.add_sub_cancel]; ring
theorem dimAt_prdFromSqr_one (hL : 2 ≤ Ψ.length) (hW1 : Ψ.dimAt 1 = 8) :
    (prdFromSqr Ψ hin hout).dimAt 1 = 24 := by
  rw [dimAt_prdFromSqr_of_lt Ψ hin hout le_rfl hL, hW1]
theorem dimAt_prdFromSqr_hiddenLength (hL : 2 ≤ Ψ.length)
    (hWH : Ψ.dimAt Ψ.hiddenLength = 8) :
    (prdFromSqr Ψ hin hout).dimAt (prdFromSqr Ψ hin hout).hiddenLength = 24 := by
  have hhl : (prdFromSqr Ψ hin hout).hiddenLength = Ψ.hiddenLength := by
    rw [hiddenLength_def, hiddenLength_def, length_prdFromSqr]
  rw [hhl, dimAt_prdFromSqr_of_lt Ψ hin hout (by rw [hiddenLength_def]; omega)
    (by rw [hiddenLength_def]; omega), hWH]
theorem paramCount_prdFromSqr_le : (prdFromSqr Ψ hin hout).paramCount ≤ 9 * Ψ.paramCount := by
  have hle (j : ℕ) (hj : j ≤ Ψ.length) : (prdFromSqr Ψ hin hout).dimAt j ≤ 3 * Ψ.dimAt j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [dimAt_zero, inDim_prdFromSqr, dimAt_zero, hin]; omega
    · rcases eq_or_lt_of_le hj with rfl | hjL
      · nth_rw 1 [← length_prdFromSqr Ψ hin hout]
        rw [dimAt_length, outDim_prdFromSqr, dimAt_length, hout]; omega
      · exact (dimAt_prdFromSqr_of_lt Ψ hin hout hj0 hjL).le
  rw [paramCount_eq_sum_dimAt, paramCount_eq_sum_dimAt, length_prdFromSqr, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk ↦ by
    rw [Finset.mem_range] at hk; nlinarith [hle (k + 1) hk, hle k hk.le]
@[simp, grind =] theorem evalBin_prdFromSqr (a : ℝ → ℝ) (hinΓ : (prdFromSqr Ψ hin hout).inDim = 2)
    (houtΓ : (prdFromSqr Ψ hin hout).outDim = 1) (x y : ℝ) :
    evalBin (prdFromSqr Ψ hin hout) a hinΓ houtΓ x y =
      (1 / 2 : ℝ) * evalScalar Ψ a hin hout (x + y) - (1 / 2 : ℝ) * evalScalar Ψ a hin hout x -
        (1 / 2 : ℝ) * evalScalar Ψ a hin hout y := by
  rw [evalBin_apply]; dsimp only [prdFromSqr] at hinΓ houtΓ ⊢
  rw [realizeAt_sameDepthSum, Finset.sum_apply, Fin.sum_univ_three]
  have hb (c : ℝ) (M : Matrix (Fin 1) (Fin 2) ℝ)
      (h1 : (scalarLeftMul c
        (Ψ.comp (matrixANN M) (hin.trans (outDim_matrixANN M).symm))).inDim = 2)
      (h2 : (scalarLeftMul c
        (Ψ.comp (matrixANN M) (hin.trans (outDim_matrixANN M).symm))).outDim = 1) :
      (scalarLeftMul c (Ψ.comp (matrixANN M) (hin.trans (outDim_matrixANN M).symm))).realizeAt a
        h1 h2 ![x, y] 0 = c * evalScalar Ψ a hin hout ((M.mulVec ![x, y]) 0) := by
    have hs := congrFun (realizeAt_scalarLeftMul c
      (Ψ.comp (matrixANN M) (hin.trans (outDim_matrixANN M).symm)) a
      ((inDim_comp _ _ _).trans (inDim_matrixANN M)) ((outDim_comp _ _ _).trans hout) ![x, y]) 0
    rw [Subsingleton.elim h1 ((inDim_scalarLeftMul _ _).trans
        ((inDim_comp _ _ _).trans (inDim_matrixANN M))),
      Subsingleton.elim h2 ((outDim_scalarLeftMul _ _).trans ((outDim_comp _ _ _).trans hout)),
      hs, Pi.smul_apply, smul_eq_mul,
      realizeAt_comp Ψ (matrixANN M) _ a (inDim_matrixANN M) (outDim_matrixANN M) hin hout,
      evalScalar_apply]
    congr 2; ext i; fin_cases i
    exact congrFun (realize_matrixANN M a ![x, y]) (0 : Fin 1)
  rw [hb _ _ _ _, hb _ _ _ _, hb _ _ _ _]
  simp [prdMat₁, prdMat₂, prdMat₃, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
end PrdFromSqrAPI

/-- Complete specification of `prdFromSqr Ψ` (`0 < ε`, `2 < q`) for a squaring network `Ψ`. -/
theorem prdFromSqr_spec {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (Ψ : ANN) (hin : Ψ.inDim = 1)
    (hout : Ψ.outDim = 1) (h0 : evalScalar Ψ relu hin hout 0 = 0)
    (hacc : ∀ z : ℝ, |z ^ 2 - evalScalar Ψ relu hin hout z| ≤ prdDelta q ε * max 1 (|z| ^ q))
    (hP : (Ψ.paramCount : ℝ) ≤
      max ((40 * q / (q - 2)) * Real.logb 2 ((prdDelta q ε)⁻¹) + 80 / (q - 2) - 28) 52)
    (hL : (Ψ.length : ℝ) ≤
      max (1 + 1 / (q - 2) + (q / (2 * (q - 2))) * Real.logb 2 ((prdDelta q ε)⁻¹)) 2) :
    let hinΓ := inDim_prdFromSqr Ψ hin hout; let houtΓ := outDim_prdFromSqr Ψ hin hout
    Continuous (fun p : ℝ × ℝ ↦ evalBin (prdFromSqr Ψ hin hout) relu hinΓ houtΓ p.1 p.2) ∧
    (∀ x y : ℝ, evalBin (prdFromSqr Ψ hin hout) relu hinΓ houtΓ x 0 = 0 ∧
      evalBin (prdFromSqr Ψ hin hout) relu hinΓ houtΓ 0 y = 0) ∧
    (∀ x y : ℝ, |x * y - evalBin (prdFromSqr Ψ hin hout) relu hinΓ houtΓ x y| ≤
      ε * max 1 (max (|x| ^ q) (|y| ^ q))) ∧ ((prdFromSqr Ψ hin hout).paramCount : ℝ) ≤
      (360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) - 252 ∧
    ((prdFromSqr Ψ hin hout).length : ℝ) ≤
      (q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) := by
  intro hinΓ houtΓ; have hq2 : 0 < q - 2 := by linarith
  have hpow1 : 1 < (2 : ℝ) ^ (q - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    rw [← Real.rpow_one_add' (by norm_num) (by linarith)]; congr 1; ring
  set L := max 0 (Real.logb 2 (ε⁻¹)); have hL0 : 0 ≤ L := le_max_left 0 _
  have hlog : Real.logb 2 ((prdDelta q ε)⁻¹) < L + q := by
    have hsum : 0 < (2 : ℝ) ^ (q - 1) + 1 := by linarith
    rw [show (prdDelta q ε)⁻¹ = ε⁻¹ * ((2 : ℝ) ^ (q - 1) + 1) by
      rw [prdDelta_def, mul_inv, inv_inv], Real.logb_mul (inv_ne_zero hε.ne') hsum.ne']
    linarith [(Real.logb_lt_logb (by norm_num) hsum (by linarith : (2 : ℝ) ^ (q - 1) + 1 < 2 ^ q
      )).trans_eq (Real.logb_rpow (by norm_num) (by norm_num)), le_max_right 0 (Real.logb 2 (ε⁻¹))]
  refine ⟨continuous_evalBin _ continuous_relu _ _,
    fun x y ↦ by constructor <;> (rw [evalBin_prdFromSqr]; simp [h0]), ?_, ?_, ?_⟩
  · intro x y; have hδ : 0 < prdDelta q ε := prdDelta_pos hε
    rw [evalBin_prdFromSqr]; set f := evalScalar Ψ relu hin hout
    have htri : |x * y - ((1 / 2 : ℝ) * f (x + y) - (1 / 2 : ℝ) * f x - (1 / 2 : ℝ) * f y)| ≤
        (1 / 2 : ℝ) * |(x + y) ^ 2 - f (x + y)| +
          (1 / 2 : ℝ) * |x ^ 2 - f x| + (1 / 2 : ℝ) * |y ^ 2 - f y| := by
      rw [show x * y - ((1 / 2 : ℝ) * f (x + y) - (1 / 2 : ℝ) * f x - (1 / 2 : ℝ) * f y) =
        (1 / 2 : ℝ) * ((x + y) ^ 2 - f (x + y)) - (1 / 2 : ℝ) * (x ^ 2 - f x) -
          (1 / 2 : ℝ) * (y ^ 2 - f y) by ring]
      exact (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans_eq
        (by simp only [abs_mul]; norm_num))
    set M := max 1 (max (|x| ^ q) (|y| ^ q)); have hM1 : 1 ≤ M := le_max_left _ _
    have hMx : |x| ^ q ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hMy : |y| ^ q ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hsum_rpow : |x + y| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|x| ^ q + |y| ^ q) :=
      (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) (by linarith)).trans (by
        exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨|x|, abs_nonneg x⟩
          ⟨|y|, abs_nonneg y⟩ (by linarith))
    have hMsum : max 1 (|x + y| ^ q) ≤ (2 : ℝ) ^ q * M := max_le (by rw [h2q]; nlinarith) <|
      hsum_rpow.trans ((mul_le_mul_of_nonneg_left (by linarith : |x| ^ q + |y| ^ q ≤ 2 * M)
        (by positivity)).trans_eq (by rw [h2q]; ring))
    have hid : (1 / 2 : ℝ) * prdDelta q ε * ((2 : ℝ) ^ q + 2) = ε := by
      rw [prdDelta_def, h2q]; field_simp [show (2 : ℝ) ^ (q - 1) + 1 ≠ 0 by positivity]
    nlinarith [hacc (x + y), hacc x, hacc y, max_le hM1 hMx, max_le hM1 hMy]
  · have h9 : ((prdFromSqr Ψ hin hout).paramCount : ℝ) ≤ 9 * (Ψ.paramCount : ℝ) := by
      exact_mod_cast paramCount_prdFromSqr_le Ψ hin hout
    refine h9.trans ((mul_le_mul_of_nonneg_left hP (by norm_num)).trans ?_)
    rw [mul_max_of_nonneg _ _ (by norm_num)]; refine max_le ?_ ?_
    · have hc : 0 < 40 * q / (q - 2) := by positivity
      have hb : 80 / (q - 2) ≤ (40 * q / (q - 2)) * 1 := by
        rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith) hq2.le
      linarith [mul_lt_mul_of_pos_left hlog hc,
        show 9 * ((40 * q / (q - 2)) * (L + q) + (40 * q / (q - 2)) * 1 - 28) =
          (360 * q / (q - 2)) * (L + q + 1) - 252 by ring]
    · rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hq2]; nlinarith [sq_nonneg (q - 1)]
  · rw [length_prdFromSqr]; refine hL.trans (max_le ?_ ?_)
    · have hc : 0 < q / (2 * (q - 2)) := by positivity
      have hdiff : (q / (q - 2)) * (L + q) - (1 + 1 / (q - 2) + (q / (2 * (q - 2))) * (L + q)) =
          (q * (L + q) - 2 * (q - 1)) / (2 * (q - 2)) := by field_simp [hq2.ne']; ring
      linarith [mul_lt_mul_of_pos_left hlog hc,
        div_nonneg (by nlinarith [sq_nonneg (q - 1)] : 0 ≤ q * (L + q) - 2 * (q - 1))
          (by positivity : 0 ≤ 2 * (q - 2))]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hq2]; nlinarith [sq_nonneg (q - 1)]

/-- Counterexample showing that items (7)–(8) (`W_1 = W_H = 24`) of `\label{prd_network}` fail
without explicit width assumptions on `Ψ`: at `q = 4, ε = 9` (`δ = 1`), the two-layer zero
network `[1, 1, 1]` satisfies every stated hypothesis in `main.tex:1234`, yet
`(prdFromSqr Ψ ...).dimAt 1 = 3 ≠ 24` and `(prdFromSqr Ψ ...).dimAt hiddenLength = 3 ≠ 24`. -/
theorem prdFromSqr_widths_counterexample :
    ∃ (Ψ : ANN) (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1),
      Continuous (evalScalar Ψ relu hin hout) ∧
      evalScalar Ψ relu hin hout 0 = 0 ∧
      (∀ z : ℝ, 0 ≤ evalScalar Ψ relu hin hout z ∧
        evalScalar Ψ relu hin hout z ≤ prdDelta 4 9 + |z| ^ 2) ∧
      (∀ z : ℝ, |z ^ 2 - evalScalar Ψ relu hin hout z| ≤
        prdDelta 4 9 * max 1 (|z| ^ (4 : ℝ))) ∧
      (Ψ.paramCount : ℝ) ≤
        max ((40 * 4 / (4 - 2)) * Real.logb 2 ((prdDelta 4 9)⁻¹) + 80 / (4 - 2) - 28) 52 ∧
      (Ψ.length : ℝ) ≤
        max (1 + 1 / (4 - 2) + (4 / (2 * (4 - 2))) * Real.logb 2 ((prdDelta 4 9)⁻¹)) 2 ∧
      (prdFromSqr Ψ hin hout).dimAt 1 ≠ 24 ∧
      (prdFromSqr Ψ hin hout).dimAt (prdFromSqr Ψ hin hout).hiddenLength ≠ 24 := by
  let L : AffineLayer 1 1 := ⟨0, 0⟩
  let Ψ : ANN := ANN.mk 1 1 (ANNChain.cons L (ANNChain.single L))
  have hδ : prdDelta 4 9 = 1 := by rw [prdDelta_def]; norm_num
  have heval (z : ℝ) : evalScalar Ψ relu rfl rfl z = 0 := by
    simp only [evalScalar_apply, realizeAt_rfl, Ψ, L, realize_mk, ANNChain.realize_cons,
      ANNChain.realize_single, AffineLayer.eval_def, Matrix.zero_mulVec, zero_add]
    rfl
  refine ⟨Ψ, rfl, rfl, continuous_evalScalar Ψ continuous_relu rfl rfl, heval 0,
    fun z ↦ ⟨by rw [heval z], by rw [heval z, hδ]; positivity⟩, fun z ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval z, sub_zero, abs_pow, hδ, one_mul]
    rcases le_or_gt |z| 1 with hz | hz
    · exact le_max_of_le_left (by nlinarith [abs_nonneg z])
    · have h4 : |z| ^ 2 ≤ |z| ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast |z| 2]
        exact Real.rpow_le_rpow_of_exponent_le hz.le (by norm_num)
      exact le_max_of_le_right h4
  · rw [show Ψ.paramCount = 4 by rw [paramCount_eq_sum_dimAt]; decide]
    exact le_trans (by norm_num) (le_max_right _ _)
  · rw [show Ψ.length = 2 from rfl]; exact le_trans (by norm_num) (le_max_right _ _)
  · rw [dimAt_prdFromSqr_of_lt Ψ rfl rfl le_rfl (by decide : 1 < Ψ.length)]
    change 3 * 1 ≠ 24; decide
  · rw [hiddenLength_def, length_prdFromSqr, show Ψ.length = 2 from rfl,
      dimAt_prdFromSqr_of_lt Ψ rfl rfl le_rfl (by decide : 1 < Ψ.length)]
    change 3 * 1 ≠ 24; decide

theorem abs_evalBin_prdFromSqr_le_three_halves {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (Ψ : ANN)
    (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1)
    (hbnd : ∀ z : ℝ, |evalScalar Ψ relu hin hout z| ≤ prdDelta q ε + |z| ^ 2) (x y : ℝ) :
    |evalBin (prdFromSqr Ψ hin hout) relu
      (inDim_prdFromSqr Ψ hin hout) (outDim_prdFromSqr Ψ hin hout) x y| ≤
      (3 / 2 : ℝ) * (ε / 3 + x ^ 2 + y ^ 2) := by
  rw [evalBin_prdFromSqr]; set f := evalScalar Ψ relu hin hout
  have htri : |(1 / 2 : ℝ) * f (x + y) - (1 / 2 : ℝ) * f x - (1 / 2 : ℝ) * f y| ≤
      (1 / 2 : ℝ) * |f (x + y)| + (1 / 2 : ℝ) * |f x| + (1 / 2 : ℝ) * |f y| := (abs_sub _ _).trans
    ((add_le_add_left (abs_sub _ _) _).trans_eq (by simp only [abs_mul]; norm_num))
  have h2pow : (2 : ℝ) < (2 : ℝ) ^ (q - 1) := by
    nth_rw 1 [← Real.rpow_one 2]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hδ : prdDelta q ε ≤ ε / 3 := by
    rw [prdDelta_def, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) hε.le
  have hb1 := hbnd (x + y); have hb2 := hbnd x; have hb3 := hbnd y; rw [sq_abs] at hb1 hb2 hb3
  linarith [show (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) by nlinarith [sq_nonneg (x - y)]]

/-- Concrete binary product network `prd^{q,ε} := prdFromSqr (sqrNet q (prdDelta q ε))`. -/
noncomputable def prdNet (q ε : ℝ) : ANN :=
  prdFromSqr (sqrNet q (prdDelta q ε)) (inDim_sqrNet _ _) (outDim_sqrNet _ _)
lemma prdNet_def (q ε : ℝ) :
    prdNet q ε = prdFromSqr (sqrNet q (prdDelta q ε)) (inDim_sqrNet _ _) (outDim_sqrNet _ _) := by
  rfl
@[simp, grind =] lemma inDim_prdNet (q ε : ℝ) : (prdNet q ε).inDim = 2 := by rfl
@[simp, grind =] lemma outDim_prdNet (q ε : ℝ) : (prdNet q ε).outDim = 1 := by rfl
lemma length_prdNet (q ε : ℝ) : (prdNet q ε).length = (sqrNet q (prdDelta q ε)).length :=
  length_prdFromSqr _ _ _
lemma two_le_length_prdNet (q ε : ℝ) : 2 ≤ (prdNet q ε).length := by
  rw [length_prdNet]; exact two_le_length_sqrNet _ _
theorem dimAt_prdNet_of_lt (q ε : ℝ) {i : ℕ} (hi0 : 1 ≤ i) (hiL : i < (prdNet q ε).length) :
    (prdNet q ε).dimAt i = 24 := by
  rw [length_prdNet] at hiL
  rw [prdNet_def, dimAt_prdFromSqr_of_lt _ _ _ hi0 hiL, dimAt_sqrNet_of_lt _ _ hi0 hiL]
@[simp, grind =] theorem dimAt_prdNet_one (q ε : ℝ) : (prdNet q ε).dimAt 1 = 24 :=
  dimAt_prdNet_of_lt q ε le_rfl (two_le_length_prdNet q ε)
@[simp, grind =] theorem dimAt_prdNet_hiddenLength (q ε : ℝ) :
    (prdNet q ε).dimAt (prdNet q ε).hiddenLength = 24 := by
  have := two_le_length_prdNet q ε; rw [hiddenLength_def]
  exact dimAt_prdNet_of_lt q ε (by omega) (by omega)
lemma maxHiddenWidth_prdNet (q ε : ℝ) : (prdNet q ε).maxHiddenWidth = 24 :=
  le_antisymm (maxHiddenWidth_le_iff _ |>.mpr fun _ hi0 hiL ↦ (dimAt_prdNet_of_lt q ε hi0 hiL).le)
    (dimAt_prdNet_one q ε ▸ dimAt_le_maxHiddenWidth _ le_rfl (two_le_length_prdNet q ε))
theorem forty_le_paramCount_prdNet (q ε : ℝ) : 40 ≤ (prdNet q ε).paramCount := by
  have := two_le_length_prdNet q ε
  rw [paramCount_eq_sum_dimAt, show (prdNet q ε).length = 1 + ((prdNet q ε).length - 1) by omega,
    Finset.sum_range_add, Finset.sum_range_one, dimAt_zero, inDim_prdNet, dimAt_prdNet_one]; omega
lemma evalBin_prdNet (q ε x y : ℝ) :
    evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x y =
      (1 / 2 : ℝ) * evalScalar (sqrNet q (prdDelta q ε)) relu (inDim_sqrNet _ _) (outDim_sqrNet _ _)
        (x + y) - (1 / 2 : ℝ) * evalScalar (sqrNet q (prdDelta q ε)) relu (inDim_sqrNet _ _)
          (outDim_sqrNet _ _) x - (1 / 2 : ℝ) * evalScalar (sqrNet q (prdDelta q ε)) relu
            (inDim_sqrNet _ _) (outDim_sqrNet _ _) y :=
  evalBin_prdFromSqr (sqrNet q (prdDelta q ε)) _ _ relu _ _ x y
theorem continuous_realize_prdNet (q ε : ℝ) : Continuous ((prdNet q ε).realize relu) :=
  (prdNet q ε).continuous_realize continuous_relu
theorem continuous_evalBin_prdNet (q ε : ℝ) : Continuous (fun p : ℝ × ℝ ↦
    evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) p.1 p.2) :=
  continuous_evalBin _ continuous_relu _ _
@[simp, grind =] theorem evalBin_prdNet_right_zero (q ε x : ℝ) :
    evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x 0 = 0 := by
  rw [evalBin_prdNet]; simp
@[simp, grind =] theorem evalBin_prdNet_left_zero (q ε y : ℝ) :
    evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) 0 y = 0 := by
  rw [evalBin_prdNet]; simp
theorem abs_mul_sub_evalBin_prdNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (x y : ℝ) :
    |x * y - evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x y| ≤
      ε * max 1 (max (|x| ^ q) (|y| ^ q)) :=
  (prdFromSqr_spec hε hq _ _ _ (evalScalar_sqrNet_zero _ _)
    (abs_sq_sub_evalScalar_sqrNet_le (prdDelta_pos hε) hq)
    (paramCount_sqrNet_le (prdDelta_pos hε) hq) (length_sqrNet_le (prdDelta_pos hε) hq)).2.2.1 x y
theorem paramCount_prdNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) :
    ((prdNet q ε).paramCount : ℝ) ≤
      (360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) - 252 :=
  (prdFromSqr_spec hε hq _ _ _ (evalScalar_sqrNet_zero _ _)
    (abs_sq_sub_evalScalar_sqrNet_le (prdDelta_pos hε) hq)
    (paramCount_sqrNet_le (prdDelta_pos hε) hq) (length_sqrNet_le (prdDelta_pos hε) hq)).2.2.2.1
theorem paramCount_prdNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q) :
    ((prdNet q ε).paramCount : ℝ) ≤ (360 * q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q + 1) - 252 := by
  have h := paramCount_prdNet_le_max hε hq
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h
theorem length_prdNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) :
    ((prdNet q ε).length : ℝ) ≤ (q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) :=
  (prdFromSqr_spec hε hq _ _ _ (evalScalar_sqrNet_zero _ _)
    (abs_sq_sub_evalScalar_sqrNet_le (prdDelta_pos hε) hq)
    (paramCount_sqrNet_le (prdDelta_pos hε) hq) (length_sqrNet_le (prdDelta_pos hε) hq)).2.2.2.2
theorem length_prdNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q) :
    ((prdNet q ε).length : ℝ) ≤ (q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q) := by
  have h := length_prdNet_le_max hε hq
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h

theorem prdNet_param_depth_gt_one_counterexample :
    (0 : ℝ) < (2 : ℝ) ^ (100 : ℕ) ∧ (2 : ℝ) < 4 ∧
    ¬ (((prdNet 4 ((2 : ℝ) ^ (100 : ℕ))).paramCount : ℝ) ≤
        (360 * 4 / (4 - 2)) * (Real.logb 2 (((2 : ℝ) ^ (100 : ℕ))⁻¹) + 4 + 1) - 252) ∧
    ¬ (((prdNet 4 ((2 : ℝ) ^ (100 : ℕ))).length : ℝ) ≤
        (4 / (4 - 2)) * (Real.logb 2 (((2 : ℝ) ^ (100 : ℕ))⁻¹) + 4)) := by
  have hlog : Real.logb 2 (((2 : ℝ) ^ (100 : ℕ))⁻¹) = -100 := by
    rw [Real.logb_inv, ← Real.rpow_natCast 2 100, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by positivity, by norm_num, fun h ↦ ?_, fun h ↦ ?_⟩ <;> [
    have := Nat.cast_nonneg (α := ℝ) (prdNet 4 ((2 : ℝ) ^ (100 : ℕ))).paramCount;
    have := Nat.cast_nonneg (α := ℝ) (prdNet 4 ((2 : ℝ) ^ (100 : ℕ))).length] <;>
    (rw [hlog] at h; norm_num at h; linarith)
theorem abs_evalBin_prdNet_le_three_halves {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (x y : ℝ) :
    |evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x y| ≤
      (3 / 2 : ℝ) * (ε / 3 + x ^ 2 + y ^ 2) :=
  abs_evalBin_prdFromSqr_le_three_halves hε hq _ _ _ (fun z ↦ by
    rw [abs_of_nonneg (evalScalar_sqrNet_nonneg _ _ z)]
    exact evalScalar_sqrNet_le (prdDelta_pos hε) hq z) x y
theorem three_halves_quad_bound_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    (3 / 2 : ℝ) * (ε / 3 + x ^ 2 + y ^ 2) ≤ ε + 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg x, sq_nonneg y]
theorem abs_evalBin_prdNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (x y : ℝ) :
    |evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x y| ≤
      ε + 2 * x ^ 2 + 2 * y ^ 2 :=
  (abs_evalBin_prdNet_le_three_halves hε hq x y).trans (three_halves_quad_bound_le hε x y)
theorem eps_mul_max_rpow_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (x y : ℝ) :
    ε * max 1 (max (|x| ^ q) (|y| ^ q)) ≤ ε + ε * |x| ^ q + ε * |y| ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have hx0 := Real.rpow_nonneg (abs_nonneg x) q; have hy0 := Real.rpow_nonneg (abs_nonneg y) q
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have hxp := Real.rpow_le_one (abs_nonneg x) hx1 hq0
    rcases le_or_gt |y| 1 with hy1 | hy1
    · rw [max_eq_left (max_le hxp (Real.rpow_le_one (abs_nonneg y) hy1 hq0))]; nlinarith
    · have hyp := Real.one_le_rpow hy1.le hq0
      rw [max_eq_right (hxp.trans hyp), max_eq_right hyp]; nlinarith
  · have hxp := Real.one_le_rpow hx1.le hq0; rw [max_eq_right (le_max_of_le_left hxp)]
    rcases max_choice (|x| ^ q) (|y| ^ q) with h | h <;> rw [h] <;> nlinarith
theorem abs_mul_sub_evalBin_prdNet_le_add {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (x y : ℝ) :
    |x * y - evalBin (prdNet q ε) relu (inDim_prdNet q ε) (outDim_prdNet q ε) x y| ≤
      ε + ε * |x| ^ q + ε * |y| ^ q :=
  (abs_mul_sub_evalBin_prdNet_le hε hq x y).trans (eps_mul_max_rpow_le hε hq x y)

end Papers.arxiv_2402_01058
