module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets, "Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities", arXiv:2410.04096 (v1),
https://arxiv.org/abs/2410.04096, DOI: https://doi.org/10.1016/j.neunet.2026.109033. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_04096/README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

/-!
# Step-Size Schedules, Baseline Networks, Parameter Counts, and Metrics (`arXiv:2410.04096v1`)

This module formalizes the step-size schedules (Section 3.1.1), Sinc degree formula
(Section 3.1.2), baseline network architectures (Appendix F: MLP, Modified MLP, Modified
ChebyKAN), parameter-count formulas (Appendix G), and discrete approximation/PIKAN metrics
(Appendix K) of Tianchi Yu, Jingwei Qiu, Jiang Yang, and Ivan Oseledets, *Sinc Kolmogorov-Arnold
network and its application for solving PDEs with singularities* (`arXiv:2410.04096v1`):

1. **Step-size schedules and degree relation (Sections 3.1.1–3.1.2)**: `inverseDecayStep`,
   `expDecayStep`, positivity, antitonicity, extremal bounds, and `sincDegree N = 2 * N + 1`.
2. **Baseline networks and parameter counts (Appendices F & G)**: `MLPNetwork` (via
   `NeuralNetwork.ANN`), `ModifiedMLP`, `chebyBasis`, `ChebyKANEdge`, `ChebyKANLayer`, and
   `ModifiedChebyKAN` (via `Polynomial.Chebyshev.T`), with `ContDiff ℝ ⊤` smoothness and exact
   parameter counts matching Appendix G (`81101`/`81201`/`81503` for MLP, `81501`/`81801`/`82303`
   for Modified MLP, `3280`/`4920`/`9840` for ChebyKAN, and `9696`/`194`/`130`/`570`/`550` for
   SincKAN).
3. **Evaluation metrics (Appendix K)**: `rmse` and `relativeL2` bridged to
   `NumericalAnalysis.rootMeanSquareError` and `NumericalAnalysis.relativeL2Error`, together with
   nonnegativity, zero characterization, and their exact relation on nonempty grids.

## Main declarations

* `Papers.arxiv_2410_04096.inverseDecayStep`, `expDecayStep`, `sincDegree`.
* `Papers.arxiv_2410_04096.MLPNetwork`, `ModifiedMLP`, `chebyBasis`, `ChebyKANEdge`,
  `ChebyKANLayer`, `ModifiedChebyKAN`, `mlp10x100_paramCount_values`,
  `modifiedMLP10x100_paramCount_values`, `chebyKAN40x40_paramCount_values`,
  `sincKAN_table_paramCount_values`.
* `Papers.arxiv_2410_04096.rmse`, `rmse_eq_rootMeanSquareError`, `relativeL2`,
  `relativeL2_eq_relativeL2Error`, `relativeL2_eq_rmse_div`.

## Source correspondence

`main/experiments.tex` (Sections 3.1.1–3.1.2) and
`main/appendix.tex` (Appendix F, Appendix G, Appendix K):
* Section 3.1.1 & Section 3.1.2: `inverseDecayStep`, `expDecayStep`, `sincDegree`.
* Appendices F & G: `MLPNetwork`, `ModifiedMLP`, `ModifiedChebyKAN`,
  `mlp10x100_paramCount_values`, `modifiedMLP10x100_paramCount_values`,
  `chebyKAN40x40_paramCount_values`, `sincKAN_table_paramCount_values`.
* Appendix K: `rmse`, `relativeL2`.
-/

@[expose] public section

namespace Papers.arxiv_2410_04096

/-! ### 1. Step-Size Schedules and Degree Relation (Sections 3.1.1–3.1.2) -/

section Schedules

/-- Inverse-decay step size schedule $h_i = 1 / (i h_0)$ (`i ≥ 1`, Section 3.1.1). -/
noncomputable def inverseDecayStep (h₀ : ℝ) (i : ℕ) : ℝ :=
  1 / ((i : ℝ) * h₀)

/-- Defining formula for `inverseDecayStep`. -/
theorem inverseDecayStep_def (h₀ : ℝ) (i : ℕ) :
    inverseDecayStep h₀ i = 1 / ((i : ℝ) * h₀) := rfl

/-- Positivity of `inverseDecayStep` for `0 < h₀` and `1 ≤ i`. -/
theorem inverseDecayStep_pos {h₀ : ℝ} (hh₀ : 0 < h₀) {i : ℕ} (hi : 1 ≤ i) :
    0 < inverseDecayStep h₀ i := by
  rw [inverseDecayStep_def]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  positivity

/-- Antitonicity of `inverseDecayStep`: for `0 < h₀` and `1 ≤ i ≤ j`, `h_j ≤ h_i`. -/
theorem inverseDecayStep_antitone {h₀ : ℝ} (hh₀ : 0 < h₀) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    inverseDecayStep h₀ j ≤ inverseDecayStep h₀ i := by
  rw [inverseDecayStep_def, inverseDecayStep_def, one_div, one_div]
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hij_cast : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  exact inv_anti₀ (mul_pos hi_pos hh₀) (mul_le_mul_of_nonneg_right hij_cast hh₀.le)

/-- Extremal bounds $h_M \le h_i \le h_1$ for `1 ≤ i ≤ M` under `inverseDecayStep`. -/
theorem inverseDecayStep_bounds {h₀ : ℝ} (hh₀ : 0 < h₀) {i M : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) :
    inverseDecayStep h₀ M ≤ inverseDecayStep h₀ i ∧
      inverseDecayStep h₀ i ≤ inverseDecayStep h₀ 1 :=
  ⟨inverseDecayStep_antitone hh₀ hi hiM, inverseDecayStep_antitone hh₀ le_rfl hi⟩

/-- Exponential-decay step size schedule $h_i = 1 / h_0^i$ (`i ≥ 1`, Section 3.1.1). -/
noncomputable def expDecayStep (h₀ : ℝ) (i : ℕ) : ℝ :=
  1 / h₀ ^ i

/-- Defining formula for `expDecayStep`. -/
theorem expDecayStep_def (h₀ : ℝ) (i : ℕ) :
    expDecayStep h₀ i = 1 / h₀ ^ i := rfl

/-- Positivity of `expDecayStep` for `0 < h₀`. -/
theorem expDecayStep_pos {h₀ : ℝ} (hh₀ : 0 < h₀) (i : ℕ) :
    0 < expDecayStep h₀ i := by
  rw [expDecayStep_def]
  positivity

/-- Antitonicity of `expDecayStep`: for `1 ≤ h₀` and `i ≤ j`, `h_j ≤ h_i`. -/
theorem expDecayStep_antitone {h₀ : ℝ} (hh₀ : 1 ≤ h₀) {i j : ℕ} (hij : i ≤ j) :
    expDecayStep h₀ j ≤ expDecayStep h₀ i := by
  rw [expDecayStep_def, expDecayStep_def, one_div, one_div]
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀
  exact inv_anti₀ (pow_pos hh₀_pos i) (pow_le_pow_right₀ hh₀ hij)

/-- Extremal bounds $h_M \le h_i \le h_1$ for `1 ≤ i ≤ M` under `expDecayStep`. -/
theorem expDecayStep_bounds {h₀ : ℝ} (hh₀ : 1 ≤ h₀) {i M : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) :
    expDecayStep h₀ M ≤ expDecayStep h₀ i ∧ expDecayStep h₀ i ≤ expDecayStep h₀ 1 :=
  ⟨expDecayStep_antitone hh₀ hiM, expDecayStep_antitone hh₀ hi⟩

/-- Degree $N_{\mathrm{degree}} = 2 N + 1$ of a SincKAN activation with half-width `N`
(Section 3.1.2). -/
def sincDegree (N : ℕ) : ℕ :=
  2 * N + 1

/-- Defining formula for `sincDegree`. -/
theorem sincDegree_def (N : ℕ) : sincDegree N = 2 * N + 1 := rfl

/-- `sincDegree N` equals the number of symmetric Sinc summation indices `{-N, ..., N}`. -/
theorem sincDegree_eq_card_Icc (N : ℕ) :
    sincDegree N = (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := by
  rw [sincDegree_def, Int.card_Icc]
  omega

end Schedules

/-! ### 2. Baseline Networks and Parameter Counts (Appendices F & G) -/

section BaselinesAndParams

/-- Multilayer Perceptron (MLP, Appendix F.1) realized directly via `NeuralNetwork.ANN` and
scalar activation `σ : ℝ → ℝ`. -/
@[ext]
structure MLPNetwork where
  /-- Underlying `NeuralNetwork.ANN` layer chain. -/
  ann : NeuralNetwork.ANN
  /-- Scalar activation function `σ : ℝ → ℝ` (e.g. `Real.tanh`). -/
  act : ℝ → ℝ

namespace MLPNetwork

/-- Input dimension of an `MLPNetwork`. -/
def inDim (Φ : MLPNetwork) : ℕ := Φ.ann.inDim

/-- Output dimension of an `MLPNetwork`. -/
def outDim (Φ : MLPNetwork) : ℕ := Φ.ann.outDim

/-- Realization `(W^{L-1} ∘ σ ∘ ⋯ ∘ W^0)(x)` of an `MLPNetwork`. -/
def realize (Φ : MLPNetwork) : (Fin Φ.ann.inDim → ℝ) → (Fin Φ.ann.outDim → ℝ) :=
  Φ.ann.realize Φ.act

/-- Defining formula for `MLPNetwork.realize`. -/
theorem realize_def (Φ : MLPNetwork) : Φ.realize = Φ.ann.realize Φ.act := rfl

/-- Total trainable parameter count of an `MLPNetwork`. -/
def paramCount (Φ : MLPNetwork) : ℕ := Φ.ann.paramCount

/-- Defining formula for `MLPNetwork.paramCount`. -/
@[simp]
theorem paramCount_def (Φ : MLPNetwork) : Φ.paramCount = Φ.ann.paramCount := rfl

/-- Smoothness `ContDiff ℝ k` of `Φ.realize` when `Φ.act` is `ContDiff ℝ k`. -/
theorem contDiff_realize (Φ : MLPNetwork) {k : WithTop ℕ∞} (hact : ContDiff ℝ k Φ.act) :
    ContDiff ℝ k Φ.realize :=
  Φ.ann.contDiff_realize hact

/-- Smoothness `ContDiff ℝ ⊤` of `tanh`-activated MLPs. -/
theorem contDiff_realize_tanh (ann : NeuralNetwork.ANN) :
    ContDiff ℝ ⊤ (MLPNetwork.mk ann Real.tanh).realize :=
  ann.contDiff_realize_tanh

end MLPNetwork

/-- Parameter count of a `10 × 100` MLP (`9` hidden layers of width `100`, i.e., `10` affine
layers `[inDim, 100, ..., 100, outDim]`). -/
def mlp10x100ParamCount (inDim outDim : ℕ) : ℕ :=
  let zeroLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n := ⟨0, 0⟩
  let tail8 : NeuralNetwork.ANNChain 100 outDim :=
    NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
      (NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
        (NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
          (NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
            (NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
              (NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
                (NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
                  (NeuralNetwork.ANNChain.cons (zeroLayer 100 100)
                    (NeuralNetwork.ANNChain.single (zeroLayer 100 outDim)))))))))
  (NeuralNetwork.ANN.mk inDim outDim
    (NeuralNetwork.ANNChain.cons (zeroLayer inDim 100) tail8)).paramCount

/-- Exact algebraic formula `100 * (inDim + 1) + 8 * (100 * 101) + outDim * 101` for
`mlp10x100ParamCount`. -/
@[simp]
theorem mlp10x100ParamCount_eq (inDim outDim : ℕ) :
    mlp10x100ParamCount inDim outDim =
      100 * (inDim + 1) + 8 * (100 * 101) + outDim * 101 := by
  dsimp only [mlp10x100ParamCount]
  simp only [NeuralNetwork.ANN.paramCount_mk, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single]
  ring

/-- Verification of the `10 × 100` MLP parameter counts in Appendix G (`Tables 5–6`):
`81101` for 1D (`1 → 1`), `81201` for 2D steady (`2 → 1`), and `81503` for 2D time-dependent
Navier–Stokes (`3 → 3`). -/
theorem mlp10x100_paramCount_values :
    mlp10x100ParamCount 1 1 = 81101 ∧
    mlp10x100ParamCount 2 1 = 81201 ∧
    mlp10x100ParamCount 3 3 = 81503 := by
  rw [mlp10x100ParamCount_eq, mlp10x100ParamCount_eq, mlp10x100ParamCount_eq]
  norm_num

/-- Modified MLP (Appendix F.2, Eq. `(220)–(225)`) introducing two feature encoders
$U = \sigma(W^{L+1} \boldsymbol{x})$, $V = \sigma(W^{L+2} \boldsymbol{x})$ and gated hidden updates
$H^{i+1} = (1 - \sigma(W^i H^i)) * U + \sigma(W^i H^i) * V$. -/
@[ext]
structure ModifiedMLP (inDim width outDim numHidden : ℕ) where
  /-- Feature encoder layer `W^{L+1}`. -/
  uLayer : NeuralNetwork.AffineLayer inDim width
  /-- Feature encoder layer `W^{L+2}`. -/
  vLayer : NeuralNetwork.AffineLayer inDim width
  /-- Input hidden layer `W^0`. -/
  h1Layer : NeuralNetwork.AffineLayer inDim width
  /-- Gated hidden layers `W^1, ..., W^{numHidden}`. -/
  hiddenLayers : Fin numHidden → NeuralNetwork.AffineLayer width width
  /-- Final linear output layer `W^{L+3}`. -/
  outLayer : NeuralNetwork.AffineLayer width outDim
  /-- Scalar activation function `σ : ℝ → ℝ`. -/
  act : ℝ → ℝ

namespace ModifiedMLP

/-- Recursive hidden-state update $H^{k+1} = (1 - \sigma(W^k H^k)) * U + \sigma(W^k H^k) * V$
for `ModifiedMLP`. -/
def hiddenRec {width numHidden : ℕ} (hn : 0 < numHidden)
    (layers : Fin numHidden → NeuralNetwork.AffineLayer width width)
    (act : ℝ → ℝ) (uVec vVec : Fin width → ℝ) : ℕ → (Fin width → ℝ) → (Fin width → ℝ)
  | 0, h => h
  | k + 1, h =>
      let prev := hiddenRec hn layers act uVec vVec k h
      let gate := NeuralNetwork.multidimAct act
        ((layers ⟨k % numHidden, Nat.mod_lt k hn⟩).eval prev)
      fun j ↦ (1 - gate j) * uVec j + gate j * vVec j

/-- Realization `ℝ^inDim → ℝ^outDim` of a `ModifiedMLP` (`numHidden ≥ 1`). -/
def realize {inDim width outDim numHidden : ℕ} (hn : 0 < numHidden)
    (Φ : ModifiedMLP inDim width outDim numHidden) (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  let uVec := NeuralNetwork.multidimAct Φ.act (Φ.uLayer.eval x)
  let vVec := NeuralNetwork.multidimAct Φ.act (Φ.vLayer.eval x)
  let h1 := NeuralNetwork.multidimAct Φ.act (Φ.h1Layer.eval x)
  Φ.outLayer.eval (hiddenRec hn Φ.hiddenLayers Φ.act uVec vVec numHidden h1)

private theorem contDiff_hiddenRec {inDim width numHidden : ℕ} (hn : 0 < numHidden)
    (layers : Fin numHidden → NeuralNetwork.AffineLayer width width)
    {act : ℝ → ℝ} {k : WithTop ℕ∞} (hact : ContDiff ℝ k act)
    {uVec vVec h1 : (Fin inDim → ℝ) → (Fin width → ℝ)}
    (hu : ContDiff ℝ k uVec) (hv : ContDiff ℝ k vVec) (hh1 : ContDiff ℝ k h1) (m : ℕ) :
    ContDiff ℝ k
      (fun x : Fin inDim → ℝ ↦ hiddenRec hn layers act (uVec x) (vVec x) m (h1 x)) := by
  induction m with
  | zero => exact hh1
  | succ m ih =>
    have hgate : ContDiff ℝ k (fun x : Fin inDim → ℝ ↦
        NeuralNetwork.multidimAct act
          ((layers ⟨m % numHidden, Nat.mod_lt m hn⟩).eval
            (hiddenRec hn layers act (uVec x) (vVec x) m (h1 x)))) :=
      (NeuralNetwork.contDiff_multidimAct hact).comp
        ((layers ⟨m % numHidden, Nat.mod_lt m hn⟩).contDiff_eval.comp ih)
    have hfun : (fun x : Fin inDim → ℝ ↦
        hiddenRec hn layers act (uVec x) (vVec x) (m + 1) (h1 x)) =
        fun x : Fin inDim → ℝ ↦ fun j : Fin width ↦
          (1 - NeuralNetwork.multidimAct act
            ((layers ⟨m % numHidden, Nat.mod_lt m hn⟩).eval
              (hiddenRec hn layers act (uVec x) (vVec x) m (h1 x))) j) * uVec x j +
          NeuralNetwork.multidimAct act
            ((layers ⟨m % numHidden, Nat.mod_lt m hn⟩).eval
              (hiddenRec hn layers act (uVec x) (vVec x) m (h1 x))) j * vVec x j := rfl
    rw [hfun]
    refine contDiff_pi.mpr fun j ↦ ?_
    have hg_j := (contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) j).comp hgate
    have hu_j := (contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) j).comp hu
    have hv_j := (contDiff_apply ℝ (fun _ : Fin width ↦ ℝ) j).comp hv
    exact ((contDiff_const.sub hg_j).mul hu_j).add (hg_j.mul hv_j)

/-- Smoothness `ContDiff ℝ k` of `ModifiedMLP.realize` whenever `Φ.act` is `ContDiff ℝ k`. -/
theorem contDiff_realize {inDim width outDim numHidden : ℕ} (hn : 0 < numHidden)
    (Φ : ModifiedMLP inDim width outDim numHidden) {k : WithTop ℕ∞}
    (hact : ContDiff ℝ k Φ.act) :
    ContDiff ℝ k (Φ.realize hn) := by
  have hu : ContDiff ℝ k (fun x : Fin inDim → ℝ ↦
      NeuralNetwork.multidimAct Φ.act (Φ.uLayer.eval x)) :=
    (NeuralNetwork.contDiff_multidimAct hact).comp Φ.uLayer.contDiff_eval
  have hv : ContDiff ℝ k (fun x : Fin inDim → ℝ ↦
      NeuralNetwork.multidimAct Φ.act (Φ.vLayer.eval x)) :=
    (NeuralNetwork.contDiff_multidimAct hact).comp Φ.vLayer.contDiff_eval
  have hh1 : ContDiff ℝ k (fun x : Fin inDim → ℝ ↦
      NeuralNetwork.multidimAct Φ.act (Φ.h1Layer.eval x)) :=
    (NeuralNetwork.contDiff_multidimAct hact).comp Φ.h1Layer.contDiff_eval
  exact Φ.outLayer.contDiff_eval.comp
    (contDiff_hiddenRec hn Φ.hiddenLayers hact hu hv hh1 numHidden)

/-- Total trainable parameter count of a `ModifiedMLP inDim width outDim numHidden`:
`3 * (width * (inDim + 1)) + numHidden * (width * (width + 1)) + outDim * (width + 1)`. -/
def paramCount {inDim width outDim numHidden : ℕ}
    (Φ : ModifiedMLP inDim width outDim numHidden) : ℕ :=
  Φ.uLayer.paramCount + Φ.vLayer.paramCount + Φ.h1Layer.paramCount +
    (∑ i : Fin numHidden, (Φ.hiddenLayers i).paramCount) + Φ.outLayer.paramCount

/-- Closed-form parameter count of `ModifiedMLP inDim width outDim numHidden`. -/
@[simp]
theorem paramCount_eq {inDim width outDim numHidden : ℕ}
    (Φ : ModifiedMLP inDim width outDim numHidden) :
    Φ.paramCount =
      3 * (width * (inDim + 1)) + numHidden * (width * (width + 1)) + outDim * (width + 1) := by
  rw [paramCount]
  simp only [NeuralNetwork.AffineLayer.paramCount_eq, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]
  ring

end ModifiedMLP

/-- Verification of the `10 × 100` Modified MLP parameter counts in Appendix G (`Tables 5–6`,
`width = 100`, `numHidden = 8`): `81501` for 1D (`1 → 1`), `81801` for 2D steady (`2 → 1`), and
`82303` for 2D time-dependent Navier–Stokes (`3 → 3`). -/
theorem modifiedMLP10x100_paramCount_values :
    (3 * (100 * (1 + 1)) + 8 * (100 * (100 + 1)) + 1 * (100 + 1) = 81501) ∧
    (3 * (100 * (2 + 1)) + 8 * (100 * (100 + 1)) + 1 * (100 + 1) = 81801) ∧
    (3 * (100 * (3 + 1)) + 8 * (100 * (100 + 1)) + 3 * (100 + 1) = 82303) := by
  norm_num

/-- `i`-th Chebyshev polynomial of the first kind $T_i(x)$ evaluated on `ℝ`
(`Polynomial.Chebyshev.T`). -/
noncomputable def chebyBasis (i : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval x

/-- Defining formula for `chebyBasis`. -/
theorem chebyBasis_def (i : ℕ) (x : ℝ) :
    chebyBasis i x = (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval x := rfl

/-- Every Chebyshev polynomial basis function `chebyBasis i` is `ContDiff ℝ k` for every
regularity order `k`. -/
theorem contDiff_chebyBasis (i : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (chebyBasis i) := by
  set p : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (i : ℤ)
  have hfun : chebyBasis i =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * x ^ j := by
    ext x
    rw [chebyBasis_def]
    exact Polynomial.eval_eq_sum_range x
  rw [hfun]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow j)

/-- Univariate Chebyshev edge activation $\phi(x) = \sum_{i=0}^D c_i T_i(x)$ (Appendix F.4). -/
@[ext]
structure ChebyKANEdge (degree : ℕ) where
  /-- Chebyshev expansion coefficients `c_0, ..., c_degree`. -/
  coeff : Fin (degree + 1) → ℝ

namespace ChebyKANEdge

/-- Evaluation of a `ChebyKANEdge` at `x : ℝ`. -/
noncomputable def eval {D : ℕ} (e : ChebyKANEdge D) (x : ℝ) : ℝ :=
  ∑ i : Fin (D + 1), e.coeff i * chebyBasis i.1 x

/-- Defining formula for `ChebyKANEdge.eval`. -/
theorem eval_def {D : ℕ} (e : ChebyKANEdge D) (x : ℝ) :
    e.eval x = ∑ i : Fin (D + 1), e.coeff i * chebyBasis i.1 x := rfl

/-- Smoothness `ContDiff ℝ k` of `ChebyKANEdge.eval`. -/
theorem contDiff_eval {D : ℕ} (e : ChebyKANEdge D) {k : WithTop ℕ∞} :
    ContDiff ℝ k e.eval := by
  have hfun : e.eval = fun x : ℝ ↦ ∑ i : Fin (D + 1), e.coeff i * chebyBasis i.1 x := rfl
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_chebyBasis i.1)

/-- Number of trainable parameters `degree + 1` in a `ChebyKANEdge degree`. -/
def paramCount {D : ℕ} (_ : ChebyKANEdge D) : ℕ := D + 1

end ChebyKANEdge

/-- A layer of a Chebyshev KAN mapping `ℝ^inDim` to `ℝ^outDim`. -/
@[ext]
structure ChebyKANLayer (inDim outDim degree : ℕ) where
  /-- Matrix of Chebyshev univariate edge activations. -/
  edges : Fin outDim → Fin inDim → ChebyKANEdge degree

namespace ChebyKANLayer

/-- Evaluation of a `ChebyKANLayer` on `x : Fin inDim → ℝ`. -/
noncomputable def eval {m n D : ℕ} (L : ChebyKANLayer m n D) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ i : Fin m, (L.edges j i).eval (x i)

/-- Coordinatewise evaluation of `ChebyKANLayer.eval`. -/
@[simp, grind =]
theorem eval_apply {m n D : ℕ} (L : ChebyKANLayer m n D) (x : Fin m → ℝ) (j : Fin n) :
    L.eval x j = ∑ i : Fin m, (L.edges j i).eval (x i) := rfl

/-- Smoothness `ContDiff ℝ k` of `ChebyKANLayer.eval`. -/
theorem contDiff_eval {m n D : ℕ} (L : ChebyKANLayer m n D) {k : WithTop ℕ∞} :
    ContDiff ℝ k L.eval := by
  refine contDiff_pi.mpr fun j ↦ ?_
  change ContDiff ℝ k fun x : Fin m → ℝ ↦ ∑ i : Fin m, (L.edges j i).eval (x i)
  exact ContDiff.sum fun i _ ↦
    (L.edges j i).contDiff_eval.comp (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i)

/-- Number of trainable parameters `inDim * outDim * (degree + 1)` in a `ChebyKANLayer`. -/
def paramCount {m n D : ℕ} (_ : ChebyKANLayer m n D) : ℕ :=
  m * n * (D + 1)

end ChebyKANLayer

/-- Two-layer modified Chebyshev KAN $\mathbf{\Phi}_1 \circ \tanh \circ \mathbf{\Phi}_0 \circ
\tanh$ (Appendix F.4, Eq. `(246)`). -/
@[ext]
structure ModifiedChebyKAN (inDim width outDim degree : ℕ) where
  /-- Input Chebyshev KAN layer `Φ₀ : ℝ^inDim → ℝ^width`. -/
  layer0 : ChebyKANLayer inDim width degree
  /-- Output Chebyshev KAN layer `Φ₁ : ℝ^width → ℝ^outDim`. -/
  layer1 : ChebyKANLayer width outDim degree

namespace ModifiedChebyKAN

/-- Realization `(\mathbf{\Phi}_1 \circ \tanh \circ \mathbf{\Phi}_0 \circ \tanh)(x)` of a
two-layer `ModifiedChebyKAN`. -/
noncomputable def realize {inDim width outDim degree : ℕ}
    (Φ : ModifiedChebyKAN inDim width outDim degree) (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  Φ.layer1.eval (NeuralNetwork.multidimAct Real.tanh
    (Φ.layer0.eval (NeuralNetwork.multidimAct Real.tanh x)))

/-- Smoothness `ContDiff ℝ ⊤` of `ModifiedChebyKAN.realize`. -/
theorem contDiff_realize {inDim width outDim degree : ℕ}
    (Φ : ModifiedChebyKAN inDim width outDim degree) :
    ContDiff ℝ ⊤ Φ.realize :=
  Φ.layer1.contDiff_eval.comp ((NeuralNetwork.contDiff_multidimAct NeuralNetwork.contDiff_tanh).comp
    (Φ.layer0.contDiff_eval.comp (NeuralNetwork.contDiff_multidimAct NeuralNetwork.contDiff_tanh)))

/-- Total trainable parameter count `(inDim * width + width * outDim) * (degree + 1)` of a
two-layer `ModifiedChebyKAN`. -/
def paramCount {inDim width outDim degree : ℕ}
    (Φ : ModifiedChebyKAN inDim width outDim degree) : ℕ :=
  Φ.layer0.paramCount + Φ.layer1.paramCount

/-- Closed-form parameter count of a two-layer `ModifiedChebyKAN`. -/
@[simp]
theorem paramCount_eq {inDim width outDim degree : ℕ}
    (Φ : ModifiedChebyKAN inDim width outDim degree) :
    Φ.paramCount = (inDim * width + width * outDim) * (degree + 1) := by
  rw [paramCount, ChebyKANLayer.paramCount, ChebyKANLayer.paramCount]
  ring

end ModifiedChebyKAN

/-- Verification of the `40 × 40` Modified ChebyKAN parameter counts in Appendix G (`Tables 5–6`,
`width = 40`, `degree = 40`): `3280` for 1D (`1 → 1`), `4920` for 2D steady (`2 → 1`), and
`9840` for 2D time-dependent Navier–Stokes (`3 → 3`). -/
theorem chebyKAN40x40_paramCount_values :
    ((1 * 40 + 40 * 1) * (40 + 1) = 3280) ∧
    ((2 * 40 + 40 * 1) * (40 + 1) = 4920) ∧
    ((3 * 40 + 40 * 3) * (40 + 1) = 9840) := by
  norm_num

/-- Parameter count of the implemented two-layer SincKAN architecture (`[inDim, width, outDim]`,
with `width * (inDim + outDim)` edges, `degree` Sinc terms per step size, `M` step sizes, and
layer-wise linear skip connections `w₁ ∈ ℝ^{n_in × n_out}, w₂ ∈ ℝ^{n_out}`) reported in Appendix G
(`Tables 5–6`). -/
def sincKANLayerwiseParamCount (inDim width outDim degree M : ℕ) : ℕ :=
  let edges := inDim * width + width * outDim
  edges * (M * degree + 3) + 2 * (width + outDim) + 6 * (M - 1)

/-- Verification of all five SincKAN parameter counts in Appendix G (`Tables 5–6`):
`9696` (`8 × 100 × 6`, 1D approx), `194` (`8 × 8 × 1`, 1D boundary layer / perturbed),
`130` (`8 × 4 × 1`, 1D nonlinear), `570` (`8 × 20 × 1`, 2D boundary layer), and
`550` (`8 × 8 × 1`, 2D time-dependent Navier–Stokes). -/
theorem sincKAN_table_paramCount_values :
    sincKANLayerwiseParamCount 1 8 1 100 6 = 9696 ∧
    sincKANLayerwiseParamCount 1 8 1 8 1 = 194 ∧
    sincKANLayerwiseParamCount 1 8 1 4 1 = 130 ∧
    sincKANLayerwiseParamCount 2 8 1 20 1 = 570 ∧
    sincKANLayerwiseParamCount 3 8 3 8 1 = 550 := by
  dsimp only [sincKANLayerwiseParamCount]
  norm_num

end BaselinesAndParams

/-! ### 3. Evaluation Metrics: RMSE and Relative $\ell^2$ Error (Appendix K) -/

section Metrics

/-- Root mean square error
$\mathrm{RMSE} = \sqrt{\frac{1}{N} \sum_{i=1}^N (y_i - \hat{y}_i)^2}$ (Appendix K). -/
noncomputable def rmse {N : ℕ} (y yHat : Fin N → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin N, (y i - yHat i) ^ 2) / (N : ℝ))

/-- Defining formula for `rmse`. -/
theorem rmse_def {N : ℕ} (y yHat : Fin N → ℝ) :
    rmse y yHat = Real.sqrt ((∑ i : Fin N, (y i - yHat i) ^ 2) / (N : ℝ)) := rfl

/-- Exact bridge between `rmse` and `NumericalAnalysis.rootMeanSquareError`. -/
theorem rmse_eq_rootMeanSquareError {N : ℕ} (y yHat : Fin N → ℝ) :
    rmse y yHat = NumericalAnalysis.rootMeanSquareError yHat y := by
  rw [rmse_def, NumericalAnalysis.rootMeanSquareError_def]
  simp only [Fintype.card_fin]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `rmse`. -/
theorem rmse_nonneg {N : ℕ} (y yHat : Fin N → ℝ) : 0 ≤ rmse y yHat :=
  Real.sqrt_nonneg _

/-- Reflexivity `rmse y y = 0`. -/
@[simp, grind =]
theorem rmse_self {N : ℕ} (y : Fin N → ℝ) : rmse y y = 0 := by
  rw [rmse_eq_rootMeanSquareError, NumericalAnalysis.rootMeanSquareError_self]

/-- `rmse y yHat = 0` if and only if `yHat = y`. -/
theorem rmse_eq_zero_iff {N : ℕ} (y yHat : Fin N → ℝ) :
    rmse y yHat = 0 ↔ yHat = y := by
  rw [rmse_eq_rootMeanSquareError]
  exact NumericalAnalysis.rootMeanSquareError_eq_zero_iff yHat y

/-- Relative discrete $\ell^2$ error
$\mathrm{Relative\ L2} = \frac{\|\boldsymbol{y} - \hat{\boldsymbol{y}}\|_2}{\|\boldsymbol{y}\|_2}$
(Appendix K). -/
noncomputable def relativeL2 {N : ℕ} (y yHat : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (y i - yHat i) ^ 2) / Real.sqrt (∑ i : Fin N, (y i) ^ 2)

/-- Defining formula for `relativeL2`. -/
theorem relativeL2_def {N : ℕ} (y yHat : Fin N → ℝ) :
    relativeL2 y yHat =
      Real.sqrt (∑ i : Fin N, (y i - yHat i) ^ 2) / Real.sqrt (∑ i : Fin N, (y i) ^ 2) := rfl

/-- Exact bridge between `relativeL2` and `NumericalAnalysis.relativeL2Error`. -/
theorem relativeL2_eq_relativeL2Error {N : ℕ} (y yHat : Fin N → ℝ) :
    relativeL2 y yHat = NumericalAnalysis.relativeL2Error y yHat := by
  rw [relativeL2_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  rfl

/-- Nonnegativity of `relativeL2`. -/
theorem relativeL2_nonneg {N : ℕ} (y yHat : Fin N → ℝ) : 0 ≤ relativeL2 y yHat :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Reflexivity `relativeL2 y y = 0`. -/
@[simp, grind =]
theorem relativeL2_self {N : ℕ} (y : Fin N → ℝ) : relativeL2 y y = 0 := by
  rw [relativeL2_eq_relativeL2Error, NumericalAnalysis.relativeL2Error_self]

/-- For any nonzero reference vector `y ≠ 0`, `relativeL2 y yHat = 0` if and only if `yHat = y`.
-/
theorem relativeL2_eq_zero_iff {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0) (yHat : Fin N → ℝ) :
    relativeL2 y yHat = 0 ↔ yHat = y := by
  rw [relativeL2_eq_relativeL2Error]
  exact @NumericalAnalysis.relativeL2Error_eq_zero_iff (Fin N) _ y yHat hy

/-- Relation between `relativeL2` and `rmse` on a nonempty grid (`0 < N`):
`relativeL2 y yHat = (√N * rmse y yHat) / ‖WithLp.toLp 2 y‖`. -/
theorem relativeL2_eq_rmse_div {N : ℕ} (hN : 0 < N) (y yHat : Fin N → ℝ) :
    relativeL2 y yHat =
      (Real.sqrt N * rmse y yHat) / ‖WithLp.toLp 2 y‖ := by
  rw [relativeL2_eq_relativeL2Error,
    @NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div (Fin N) _ ⟨⟨0, hN⟩⟩,
    NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card y 0,
    zero_sub, NumericalAnalysis.l2GridNorm_neg, ← rmse_eq_rootMeanSquareError,
    NumericalAnalysis.l2GridNorm_eq_norm_euclideanSpace]
  simp only [Fintype.card_fin]
  have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  field_simp [hsqrt]

end Metrics

end Papers.arxiv_2410_04096

end
