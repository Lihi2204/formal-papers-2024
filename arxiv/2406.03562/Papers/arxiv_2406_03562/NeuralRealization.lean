module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hirsch, Federico Pichi, Jan S.
   Hesthaven, "Neural Empirical Interpolation Method for Nonlinear Model Reduction",
   arXiv:2406.03562, https://arxiv.org/abs/2406.03562, DOI: https://doi.org/10.1137/24m1681434.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03562.GreedyTraining
public import Papers.arxiv_2406_03562.LocalErrorEstimate
public import PaperLib.NumericalAnalysis.DeepOperator.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Feedforward Neural Realization, Stacked DeepONet Equivalence, and Constant-Mode Exactness

This module connects the Neural Empirical Interpolation Method (NEIM) expansion to
`NeuralNetwork.ANN` and `DeepOperator.DeepONet` under standard Lean axioms, proving `ContDiff`
smoothness, exact equivalence with stacked vector-valued DeepONets, zero-loss constant-mode
realizations for solution-independent nonlinearities, and a non-degenerate witness.

## Main declarations

- `Papers.arxiv_2406_03562.neimANNMode`, `neimANNApprox`, `continuous_neimANNApprox_left`,
  `continuous_neimANNApprox_uncurry`, `contDiff_neimANNApprox_left`,
  `contDiff_neimROMResidual_left`.
- `Papers.arxiv_2406_03562.blockTransposeMatrix`, `neimToDeepONet`,
  `neimToDeepONet_branch_length`, `neimToDeepONet_trunk_length`,
  `neimToDeepONet_eval_eq_neimANNApprox`.
- `Papers.arxiv_2406_03562.constVecANN`, `constUniformANN`,
  `neimGramSchmidt_projNonlin_eq_of_solIndep`, `neimGramSchmidt_projNonlin_indep_of_solIndep`,
  `neimModeLoss_constVecANN_eq_zero`, `neimModeLoss_constUniformANN_eq_zero`,
  `neimModeLoss_solIndep_eq_zero`.
- `Papers.arxiv_2406_03562.exists_nondegenerate_neim_deepONet_instance`,
  `neim_end_to_end_compact_witness`.

## Source correspondence

From `NEIM.tex` (`arXiv:2406.03562`):

- `\label{eq:neim_approx}`, `\label{eq:network_first_mode}` (`NEIM.tex:85-95`, `172-193`,
  `656-665`): `neimANNMode`, `neimANNApprox`, `continuous_neimANNApprox_left`,
  `continuous_neimANNApprox_uncurry`, `contDiff_neimANNApprox_left`,
  `contDiff_neimROMResidual_left`.
- `\label{fig:deeponet-diagram}` (`NEIM.tex:102-104`, `458-465`): `blockTransposeMatrix`,
  `neimToDeepONet`, `neimToDeepONet_branch_length`, `neimToDeepONet_trunk_length`,
  `neimToDeepONet_eval_eq_neimANNApprox`.
- `\label{tab:architecture}`, `\label{subsection:solution_independent_function_approximation}`
  (`NEIM.tex:93`, `471-490`, `539`): `constVecANN`, `constUniformANN`,
  `neimGramSchmidt_projNonlin_eq_of_solIndep`, `neimGramSchmidt_projNonlin_indep_of_solIndep`,
  `neimModeLoss_constVecANN_eq_zero`, `neimModeLoss_constUniformANN_eq_zero`,
  `neimModeLoss_solIndep_eq_zero`.
- Nonlocal nonlinearities and elliptic exponential reaction (`NEIM.tex:78-85`, `668-675`):
  `witnessPodBasis`, `witnessNonlocalNonlin`, `witnessBranchNets`,
  `exists_nondegenerate_neim_deepONet_instance`, `neim_end_to_end_compact_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_03562

open scoped InnerProductSpace
open Matrix NeuralNetwork

/-! ### Feedforward Neural Mode Realization, Continuity, and Smoothness -/

section ANNModeRealization
/-- Realization of a feedforward neural network `Φ` with input and output dimension `r` and
scalar activation `a : ℝ → ℝ` as a reduced-space mode `ℝ^r → ℝ^r`. -/
noncomputable def neimANNMode {r : ℕ} (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r)
    (hout : Φ.outDim = r) : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
  Φ.realizeEuclidVec a hin hout

lemma neimANNMode_def {r : ℕ} (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r) (hout : Φ.outDim = r) :
    neimANNMode Φ a hin hout = Φ.realizeEuclidVec a hin hout := by rfl

@[simp, grind =]
lemma neimANNMode_apply {r : ℕ} (Φ : ANN) (a : ℝ → ℝ) (hin : Φ.inDim = r) (hout : Φ.outDim = r)
    (vTilde : EuclideanSpace ℝ (Fin r)) :
    neimANNMode Φ a hin hout vTilde = Φ.realizeEuclidVec a hin hout vTilde := by rfl

/-- For every continuous activation `a : ℝ → ℝ`, `neimANNMode Φ a hin hout` is continuous. -/
theorem continuous_neimANNMode {r : ℕ} (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : Φ.inDim = r) (hout : Φ.outDim = r) : Continuous (neimANNMode Φ a hin hout) :=
  Φ.continuous_realizeEuclidVec ha hin hout

/-- For every `ContDiff ℝ n` activation `a : ℝ → ℝ`, `neimANNMode Φ a hin hout` is
`ContDiff ℝ n`. -/
theorem contDiff_neimANNMode {r : ℕ} (Φ : ANN) {n : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ n a) (hin : Φ.inDim = r) (hout : Φ.outDim = r) :
    ContDiff ℝ n (neimANNMode Φ a hin hout) :=
  Φ.contDiff_realizeEuclidVec ha hin hout

/-- Neural `k`-mode NEIM expansion `∑ ℓ : Fin k, θ(μ)_ℓ • M_ℓ(ṽ)` realized by `k` feedforward
branch networks `branchNets : Fin k → ANN` with input and output dimension `r`. -/
noncomputable def neimANNApprox {k r : ℕ} {P : Type*} (θ : P → Fin k → ℝ)
    (branchNets : Fin k → ANN) (a : ℝ → ℝ) (hin : ∀ ℓ, (branchNets ℓ).inDim = r)
    (hout : ∀ ℓ, (branchNets ℓ).outDim = r) :
    EuclideanSpace ℝ (Fin r) → P → EuclideanSpace ℝ (Fin r) :=
  neimApprox θ (fun ℓ ↦ neimANNMode (branchNets ℓ) a (hin ℓ) (hout ℓ))

lemma neimANNApprox_def {k r : ℕ} {P : Type*} (θ : P → Fin k → ℝ) (branchNets : Fin k → ANN)
    (a : ℝ → ℝ) (hin : ∀ ℓ, (branchNets ℓ).inDim = r) (hout : ∀ ℓ, (branchNets ℓ).outDim = r) :
    neimANNApprox θ branchNets a hin hout =
      neimApprox θ (fun ℓ ↦ neimANNMode (branchNets ℓ) a (hin ℓ) (hout ℓ)) := by rfl

@[simp, grind =]
lemma neimANNApprox_apply {k r : ℕ} {P : Type*} (θ : P → Fin k → ℝ) (branchNets : Fin k → ANN)
    (a : ℝ → ℝ) (hin : ∀ ℓ, (branchNets ℓ).inDim = r) (hout : ∀ ℓ, (branchNets ℓ).outDim = r)
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    neimANNApprox θ branchNets a hin hout vTilde μ =
      ∑ ℓ : Fin k, θ μ ℓ • (branchNets ℓ).realizeEuclidVec a (hin ℓ) (hout ℓ) vTilde := by
  rw [neimANNApprox_def, neimApprox_def]; rfl

private theorem continuous_finset_sum_euclid {X ι : Type*} [TopologicalSpace X] {r : ℕ}
    (s : Finset ι) {f : ι → X → EuclideanSpace ℝ (Fin r)} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x : X ↦ ∑ i ∈ (∅ : Finset ι), f i x) = fun _ ↦ 0 from
      funext fun _ ↦ Finset.sum_empty]
    exact continuous_const
  | insert i s hi ih =>
    rw [show (fun x : X ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- State-space continuity of `neimANNApprox` at any parameter `μ` when `Continuous a`. -/
theorem continuous_neimANNApprox_left {k r : ℕ} {P : Type*} (θ : P → Fin k → ℝ)
    (branchNets : Fin k → ANN) {a : ℝ → ℝ} (ha : Continuous a)
    (hin : ∀ ℓ, (branchNets ℓ).inDim = r) (hout : ∀ ℓ, (branchNets ℓ).outDim = r) (μ : P) :
    Continuous (fun vTilde ↦ neimANNApprox θ branchNets a hin hout vTilde μ) := by
  rw [funext fun vTilde ↦ neimANNApprox_apply θ branchNets a hin hout vTilde μ]
  exact continuous_finset_sum_euclid Finset.univ fun ℓ _ ↦
    (continuous_const (y := θ μ ℓ)).smul
      ((branchNets ℓ).continuous_realizeEuclidVec ha (hin ℓ) (hout ℓ))

/-- Joint continuity of `(ṽ, μ) ↦ neimANNApprox θ branchNets a hin hout ṽ μ` when `a` and `θ`
are continuous. -/
theorem continuous_neimANNApprox_uncurry {k r : ℕ} {P : Type*} [TopologicalSpace P]
    {θ : P → Fin k → ℝ} (hθ : Continuous θ) (branchNets : Fin k → ANN)
    {a : ℝ → ℝ} (ha : Continuous a) (hin : ∀ ℓ, (branchNets ℓ).inDim = r)
    (hout : ∀ ℓ, (branchNets ℓ).outDim = r) :
    Continuous (fun q : EuclideanSpace ℝ (Fin r) × P ↦
      neimANNApprox θ branchNets a hin hout q.1 q.2) := by
  rw [funext fun q : EuclideanSpace ℝ (Fin r) × P ↦
    neimANNApprox_apply θ branchNets a hin hout q.1 q.2]
  exact continuous_finset_sum_euclid Finset.univ fun ℓ _ ↦
    (((continuous_apply ℓ).comp (hθ.comp continuous_snd)).smul
      (((branchNets ℓ).continuous_realizeEuclidVec ha (hin ℓ) (hout ℓ)).comp continuous_fst))

/-- Smoothness (`ContDiff ℝ n`) of `ṽ ↦ neimANNApprox θ branchNets a hin hout ṽ μ` when
`ContDiff ℝ n a`. -/
theorem contDiff_neimANNApprox_left {k r : ℕ} {P : Type*} {n : WithTop ℕ∞}
    (θ : P → Fin k → ℝ) (branchNets : Fin k → ANN) {a : ℝ → ℝ} (ha : ContDiff ℝ n a)
    (hin : ∀ ℓ, (branchNets ℓ).inDim = r) (hout : ∀ ℓ, (branchNets ℓ).outDim = r) (μ : P) :
    ContDiff ℝ n (fun vTilde ↦ neimANNApprox θ branchNets a hin hout vTilde μ) := by
  rw [funext fun vTilde ↦ neimANNApprox_apply θ branchNets a hin hout vTilde μ]
  exact ContDiff.sum fun ℓ _ ↦ (contDiff_const (c := θ μ ℓ)).smul
    ((branchNets ℓ).contDiff_realizeEuclidVec ha (hin ℓ) (hout ℓ))

private theorem contDiff_matMulEuclid {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (matMulEuclid M) := by
  rw [funext (matMulEuclid_def M)]
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
  change ContDiff ℝ n fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, M i j * v.ofLp j
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Smoothness (`ContDiff ℝ d`) of the hyper-reduced Galerkin residual
`ṽ ↦ (Uᵀ A(μ) U) ṽ + N̂(ṽ; μ) - Uᵀ f(μ)` whenever the activation `a` is `ContDiff ℝ d`. -/
theorem contDiff_neimROMResidual_left {n r k : ℕ} {P : Type*} {d : WithTop ℕ∞}
    (U : Matrix (Fin n) (Fin r) ℝ) (A : P → Matrix (Fin n) (Fin n) ℝ)
    (f : P → EuclideanSpace ℝ (Fin n)) (θ : P → Fin k → ℝ) (branchNets : Fin k → ANN)
    {a : ℝ → ℝ} (ha : ContDiff ℝ d a) (hin : ∀ ℓ, (branchNets ℓ).inDim = r)
    (hout : ∀ ℓ, (branchNets ℓ).outDim = r) (μ : P) :
    ContDiff ℝ d (fun vTilde : EuclideanSpace ℝ (Fin r) ↦
      matMulEuclid (Uᵀ * A μ * U) vTilde +
        neimANNApprox θ branchNets a hin hout vTilde μ - podProj U (f μ)) :=
  ((contDiff_matMulEuclid (Uᵀ * A μ * U)).add
    (contDiff_neimANNApprox_left θ branchNets ha hin hout μ)).sub contDiff_const
end ANNModeRealization

/-! ### Stacked DeepONet Structural Equivalence -/

section StackedDeepONet
/-- Permutation matrix `Matrix (Fin (r * k)) (Fin (k * r)) ℝ` reindexing block-major stacked
branch outputs `finProdFinEquiv (j, i)` to coordinate-major blocks `finProdFinEquiv (i, j)`. -/
def blockTransposeMatrix (k r : ℕ) : Matrix (Fin (r * k)) (Fin (k * r)) ℝ :=
  Matrix.of fun row col ↦
    if col = finProdFinEquiv (finProdFinEquiv.symm row).swap then 1 else 0

lemma blockTransposeMatrix_apply (k r : ℕ) (row : Fin (r * k)) (col : Fin (k * r)) :
    blockTransposeMatrix k r row col =
      if col = finProdFinEquiv (finProdFinEquiv.symm row).swap then 1 else 0 := by rfl

/-- Multiplying `blockTransposeMatrix k r` against `concatVec w` extracts `w j i` at
`finProdFinEquiv (i, j)`. -/
theorem mulVec_blockTransposeMatrix_concatVec {k r : ℕ} (w : Fin k → Fin r → ℝ)
    (i : Fin r) (j : Fin k) :
    ((blockTransposeMatrix k r).mulVec (concatVec w)) (finProdFinEquiv (i, j)) = w j i := by
  simp only [blockTransposeMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Equiv.symm_apply_apply, Prod.swap_prod_mk, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact concatVec_apply w j i

/-- Canonical vector-valued `DeepONet` assembling `k` depth-`L` NEIM branch networks
`branchNets : Fin k → ANN` (`ℝ^r → ℝ^r`) and a trunk network `trunk : ANN` (`ℝ^p → ℝ^k`) into
`DeepOperator.DeepONet r p r k`. -/
def neimToDeepONet {r p k : ℕ} (L : ℕ) (branchNets : Fin k → ANN)
    (hL : ∀ j, (branchNets j).length = L) (hbi : ∀ j, (branchNets j).inDim = r)
    (hbo : ∀ j, (branchNets j).outDim = r) (trunk : ANN) (hti : trunk.inDim = p)
    (hto : trunk.outDim = k) : DeepOperator.DeepONet r p r k where
  branch := (ANN.matrixANN (blockTransposeMatrix k r)).comp
    ((ANN.parallelizeConstInOut L r r branchNets hL hbi hbo).comp (ANN.extensionANN r k)
      (by rw [ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN]))
    (by rw [ANN.inDim_matrixANN, ANN.outDim_comp, ANN.outDim_parallelizeConstInOut])
  trunk := (ANN.extensionANN k r).comp trunk (by rw [ANN.inDim_extensionANN, hto])
  branch_inDim := by simp
  trunk_inDim := by simp [hti]
  branch_outDim := by simp
  trunk_outDim := by simp

/-- Depth preservation for the stacked branch network of `neimToDeepONet`. -/
theorem neimToDeepONet_branch_length {r p k : ℕ} {L : ℕ} (hLpos : 1 ≤ L)
    (branchNets : Fin k → ANN) (hL : ∀ j, (branchNets j).length = L)
    (hbi : ∀ j, (branchNets j).inDim = r) (hbo : ∀ j, (branchNets j).outDim = r)
    (trunk : ANN) (hti : trunk.inDim = p) (hto : trunk.outDim = k) :
    (neimToDeepONet L branchNets hL hbi hbo trunk hti hto).branch.length = L := by
  simp only [neimToDeepONet, ANN.length_comp, ANN.length_matrixANN,
    ANN.length_extensionANN, ANN.length_parallelizeConstInOut hLpos]; omega

/-- Depth preservation for the trunk network of `neimToDeepONet`. -/
theorem neimToDeepONet_trunk_length {r p k : ℕ} (L : ℕ) (branchNets : Fin k → ANN)
    (hL : ∀ j, (branchNets j).length = L) (hbi : ∀ j, (branchNets j).inDim = r)
    (hbo : ∀ j, (branchNets j).outDim = r) (trunk : ANN) (hti : trunk.inDim = p)
    (hto : trunk.outDim = k) :
    (neimToDeepONet L branchNets hL hbi hbo trunk hti hto).trunk.length = trunk.length := by
  have h1 := trunk.one_le_length
  simp only [neimToDeepONet, ANN.length_comp, ANN.length_extensionANN]; omega

/-- Structural equivalence between neural NEIM and vector-valued DeepONets: when the `k`
parameter coefficients `θ_j(μ)` are predicted by `trunk : ANN`, evaluating `neimToDeepONet` at
`(ṽ, μ)` coincides identically with `neimANNApprox`. -/
theorem neimToDeepONet_eval_eq_neimANNApprox {r p k : ℕ} (L : ℕ) (branchNets : Fin k → ANN)
    (hL : ∀ j, (branchNets j).length = L) (hbi : ∀ j, (branchNets j).inDim = r)
    (hbo : ∀ j, (branchNets j).outDim = r) (trunk : ANN) (hti : trunk.inDim = p)
    (hto : trunk.outDim = k) (a : ℝ → ℝ) (vTilde : EuclideanSpace ℝ (Fin r))
    (μ : EuclideanSpace ℝ (Fin p)) :
    (neimToDeepONet L branchNets hL hbi hbo trunk hti hto).eval a vTilde.ofLp μ =
      neimANNApprox (fun μ' j ↦ trunk.realizeAt a hti hto μ'.ofLp j)
        branchNets a hbi hbo vTilde μ := by
  ext i
  rw [DeepOperator.DeepONet.eval_apply, neimANNApprox_def, neimApprox_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (neimToDeepONet L branchNets hL hbi hbo trunk hti hto).branchEval a vTilde.ofLp
      (finProdFinEquiv (i, j)) =
      (branchNets j).realizeAt a (hbi j) (hbo j) vTilde.ofLp i := by
    rw [DeepOperator.DeepONet.branchEval_def]
    set P := ANN.parallelizeConstInOut L r r branchNets hL hbi hbo
    set E := ANN.extensionANN r k
    set M := ANN.matrixANN (blockTransposeMatrix k r)
    have hPE : P.inDim = E.outDim := by
      rw [ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN]
    have hMPE : M.inDim = (P.comp E hPE).outDim := by
      rw [ANN.inDim_matrixANN, ANN.outDim_comp, ANN.outDim_parallelizeConstInOut]
    have h1 := ANN.realizeAt_comp M (P.comp E hPE) hMPE a (by simp [E])
      (ANN.outDim_parallelizeConstInOut L r r branchNets hL hbi hbo)
      (ANN.inDim_matrixANN _) (ANN.outDim_matrixANN _) vTilde.ofLp
    have h2 := ANN.realizeAt_comp P E hPE a (ANN.inDim_extensionANN r k)
      (ANN.outDim_extensionANN r k)
      (ANN.inDim_parallelizeConstInOut L r r branchNets hL hbi hbo)
      (ANN.outDim_parallelizeConstInOut L r r branchNets hL hbi hbo) vTilde.ofLp
    have hE : E.realizeAt a (ANN.inDim_extensionANN r k) (ANN.outDim_extensionANN r k)
        vTilde.ofLp = concatVec (fun _ : Fin k ↦ vTilde.ofLp) := by
      ext idx; simp [E, ANN.realizeAt_apply, ANN.realize_extensionANN]
    have hP : P.realizeAt a (ANN.inDim_parallelizeConstInOut L r r branchNets hL hbi hbo)
        (ANN.outDim_parallelizeConstInOut L r r branchNets hL hbi hbo)
        (concatVec (fun _ : Fin k ↦ vTilde.ofLp)) =
        concatVec (fun l : Fin k ↦ (branchNets l).realizeAt a (hbi l) (hbo l) vTilde.ofLp) := by
      ext idx
      simpa [P, ANN.realizeAt_apply, castVec_rfl] using congr_fun
        (ANN.realize_parallelizeConstInOut L r r branchNets hL hbi hbo a
          (fun _ : Fin k ↦ vTilde.ofLp)) idx
    have hM : ∀ u : Fin (k * r) → ℝ, M.realizeAt a (ANN.inDim_matrixANN _)
        (ANN.outDim_matrixANN _) u = (blockTransposeMatrix k r).mulVec u := fun u ↦ by
      ext idx; simp [M, ANN.realizeAt_apply, ANN.realize_matrixANN]
    change (M.comp (P.comp E hPE) hMPE).realizeAt a _ _ vTilde.ofLp
      (finProdFinEquiv (i, j)) = _
    rw [h1, h2, hE, hP, hM, mulVec_blockTransposeMatrix_concatVec]
  have ht : (neimToDeepONet L branchNets hL hbi hbo trunk hti hto).trunkEval a μ
      (finProdFinEquiv (i, j)) = trunk.realizeAt a hti hto μ.ofLp j := by
    rw [DeepOperator.DeepONet.trunkEval_def]
    have hcomp := ANN.realizeAt_comp (ANN.extensionANN k r) trunk
      (by rw [ANN.inDim_extensionANN, hto]) a hti hto
      (ANN.inDim_extensionANN k r) (ANN.outDim_extensionANN k r) μ.ofLp
    have hE : ∀ y : Fin k → ℝ, (ANN.extensionANN k r).realizeAt a (ANN.inDim_extensionANN k r)
        (ANN.outDim_extensionANN k r) y = concatVec (fun _ : Fin r ↦ y) := fun y ↦ by
      ext idx; simp [ANN.realizeAt_apply, ANN.realize_extensionANN]
    change ((ANN.extensionANN k r).comp trunk _).realizeAt a _ _ μ.ofLp
      (finProdFinEquiv (i, j)) = _
    rw [hcomp, hE, concatVec_apply]
  rw [hb, ht, neimANNMode_apply, ANN.realizeEuclidVec_apply, mul_comm]
end StackedDeepONet

/-! ### Exact Constant-Mode Realization for Solution-Independent Nonlinearities -/

section ConstantModeExactness
/-- Single-layer feedforward network `ℝ^r → ℝ^r` with zero weight matrix and output bias `c`. -/
@[expose] def constVecANN {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) : ANN :=
  ⟨r, r, ANNChain.single (⟨0, c.ofLp⟩ : AffineLayer r r)⟩

lemma constVecANN_eq_single {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) :
    constVecANN c = ANN.single (⟨0, c.ofLp⟩ : AffineLayer r r) := by ext <;> simp [constVecANN]

/-- Every activation realizes `constVecANN c` as the constant vector `c`. -/
theorem neimANNMode_constVecANN {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) (a : ℝ → ℝ)
    (hin : (constVecANN c).inDim = r) (hout : (constVecANN c).outDim = r)
    (vTilde : EuclideanSpace ℝ (Fin r)) :
    neimANNMode (constVecANN c) a hin hout vTilde = c := by
  ext i; rw [neimANNMode_apply, ANN.realizeEuclidVec_apply, ANN.realizeAt_apply]
  simp [constVecANN, AffineLayer.eval_apply]

/-- Uniform one-hidden-layer MLP `ℝ^r → ℝ^width → ℝ^r` with zero weights, zero hidden bias, and
output bias `c`. -/
@[expose] def constUniformANN {r : ℕ} (width : ℕ) (c : EuclideanSpace ℝ (Fin r)) : ANN :=
  ⟨r, r, ANNChain.cons (⟨0, 0⟩ : AffineLayer r width)
    (ANNChain.single (⟨0, c.ofLp⟩ : AffineLayer width r))⟩

lemma hiddenDim_constUniformANN {r : ℕ} (width : ℕ) (c : EuclideanSpace ℝ (Fin r)) :
    (constUniformANN width c).hiddenDim = [width] := by rfl

/-- Every activation realizes `constUniformANN width c` as the constant vector `c`. -/
theorem neimANNMode_constUniformANN {r : ℕ} (width : ℕ) (c : EuclideanSpace ℝ (Fin r))
    (a : ℝ → ℝ) (hin : (constUniformANN width c).inDim = r)
    (hout : (constUniformANN width c).outDim = r) (vTilde : EuclideanSpace ℝ (Fin r)) :
    neimANNMode (constUniformANN width c) a hin hout vTilde = c := by
  ext i; rw [neimANNMode_apply, ANN.realizeEuclidVec_apply, ANN.realizeAt_apply]
  simp [constUniformANN, AffineLayer.eval_apply]

/-- For a solution-independent nonlinearity `N(v; μ)` and constant previous modes `c_prev`, the
orthogonalized Gram–Schmidt target at `μ_sel` equals `neimGramSchmidt (projNonlin U N 0 μ_sel)
c_prev` for every snapshot `vs i`. -/
theorem neimGramSchmidt_projNonlin_eq_of_solIndep {n r m j : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ) {N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n)}
    (hN : ∀ v₁ v₂ μ, N v₁ μ = N v₂ μ)
    {M_prev : Fin j → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    {c_prev : Fin j → EuclideanSpace ℝ (Fin r)} (hM : ∀ ℓ vTilde, M_prev ℓ vTilde = c_prev ℓ)
    (vs : Fin m → EuclideanSpace ℝ (Fin n)) (μ_sel : P) (i : Fin m) :
    neimGramSchmidt (projNonlin U N (vs i) μ_sel) (fun ℓ ↦ M_prev ℓ (podProj U (vs i))) =
      neimGramSchmidt (projNonlin U N 0 μ_sel) c_prev := by
  rw [projNonlin_def, projNonlin_def, hN (vs i) 0 μ_sel,
    show (fun ℓ ↦ M_prev ℓ (podProj U (vs i))) = c_prev from funext fun ℓ ↦ hM ℓ _]

/-- Snapshot-index invariance of the Gram–Schmidt target under solution-independent
nonlinearities and constant previous modes. -/
theorem neimGramSchmidt_projNonlin_indep_of_solIndep {n r m j : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ) {N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n)}
    (hN : ∀ v₁ v₂ μ, N v₁ μ = N v₂ μ)
    {M_prev : Fin j → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    {c_prev : Fin j → EuclideanSpace ℝ (Fin r)} (hM : ∀ ℓ vTilde, M_prev ℓ vTilde = c_prev ℓ)
    (vs : Fin m → EuclideanSpace ℝ (Fin n)) (μ_sel : P) (i₁ i₂ : Fin m) :
    neimGramSchmidt (projNonlin U N (vs i₁) μ_sel) (fun ℓ ↦ M_prev ℓ (podProj U (vs i₁))) =
      neimGramSchmidt (projNonlin U N (vs i₂) μ_sel) (fun ℓ ↦ M_prev ℓ (podProj U (vs i₂))) := by
  rw [neimGramSchmidt_projNonlin_eq_of_solIndep U hN hM vs μ_sel i₁,
    neimGramSchmidt_projNonlin_eq_of_solIndep U hN hM vs μ_sel i₂]

/-- Constant targets yield exact zero weighted mode-training loss for `constVecANN`. -/
theorem neimModeLoss_constVecANN_eq_zero {r m : ℕ} (w_t : Fin m → ℝ)
    (vTildes : Fin m → EuclideanSpace ℝ (Fin r))
    {targets : Fin m → EuclideanSpace ℝ (Fin r)} {z_const : EuclideanSpace ℝ (Fin r)}
    (htargets : ∀ i, targets i = z_const) (a : ℝ → ℝ) :
    neimModeLoss w_t vTildes targets (neimANNMode (constVecANN z_const) a rfl rfl) = 0 := by
  rw [neimModeLoss_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [neimANNMode_constVecANN z_const a rfl rfl (vTildes i), htargets i]; simp

/-- Constant targets yield exact zero weighted mode-training loss for `constUniformANN`. -/
theorem neimModeLoss_constUniformANN_eq_zero {r m : ℕ} (width : ℕ) (w_t : Fin m → ℝ)
    (vTildes : Fin m → EuclideanSpace ℝ (Fin r))
    {targets : Fin m → EuclideanSpace ℝ (Fin r)} {z_const : EuclideanSpace ℝ (Fin r)}
    (htargets : ∀ i, targets i = z_const) (a : ℝ → ℝ) :
    neimModeLoss w_t vTildes targets
      (neimANNMode (constUniformANN width z_const) a rfl rfl) = 0 := by
  rw [neimModeLoss_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [neimANNMode_constUniformANN width z_const a rfl rfl (vTildes i), htargets i]; simp

/-- For any solution-independent nonlinearity `N(v; μ)` and constant previous modes `c_prev`,
both `constVecANN z_const` and `constUniformANN width z_const` achieve exact zero weighted
mode-training loss at `z_const = neimGramSchmidt (projNonlin U N 0 μ_sel) c_prev`. -/
theorem neimModeLoss_solIndep_eq_zero {n r m j : ℕ} {P : Type*} (U : Matrix (Fin n) (Fin r) ℝ)
    {N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n)}
    (hN : ∀ v₁ v₂ μ, N v₁ μ = N v₂ μ)
    {M_prev : Fin j → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    {c_prev : Fin j → EuclideanSpace ℝ (Fin r)} (hM : ∀ ℓ vTilde, M_prev ℓ vTilde = c_prev ℓ)
    (w_t : Fin m → ℝ) (vs : Fin m → EuclideanSpace ℝ (Fin n)) (μ_sel : P) (width : ℕ)
    (a : ℝ → ℝ) :
    let z_const := neimGramSchmidt (projNonlin U N 0 μ_sel) c_prev
    let targets := fun i : Fin m ↦
      neimGramSchmidt (projNonlin U N (vs i) μ_sel) (fun ℓ ↦ M_prev ℓ (podProj U (vs i)))
    neimModeLoss w_t (fun i ↦ podProj U (vs i)) targets
        (neimANNMode (constVecANN z_const) a rfl rfl) = 0 ∧
      neimModeLoss w_t (fun i ↦ podProj U (vs i)) targets
        (neimANNMode (constUniformANN width z_const) a rfl rfl) = 0 := by
  have h := neimGramSchmidt_projNonlin_eq_of_solIndep U hN hM vs μ_sel
  exact ⟨neimModeLoss_constVecANN_eq_zero w_t _ h a,
    neimModeLoss_constUniformANN_eq_zero width w_t _ h a⟩
end ConstantModeExactness

/-! ### Non-Degenerate Intended-Domain Instantiation -/

section ConcreteInstantiation
/-- Explicit `4 × 2` POD basis matrix with dense orthonormal columns `(1/2, 1/2, 1/2, 1/2)` and
`(1/2, 1/2, -1/2, -1/2)`. -/
noncomputable def witnessPodBasis : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then (1 / 2 : ℝ) else if i.val < 2 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

theorem witnessPodBasis_orthonormal : witnessPodBasisᵀ * witnessPodBasis = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [witnessPodBasis, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Nonlocal coupled parameterized nonlinearity on `ℝ^4` with parameter in `ℝ^2`, combining an
exponential reaction `μ₀ (exp(μ₁ v_i) - 1)` with all-to-all cubic coupling `(∑ j, v_j)³`. -/
noncomputable def witnessNonlocalNonlin (v : EuclideanSpace ℝ (Fin 4))
    (μ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ μ 0 * (Real.exp (μ 1 * v i) - 1) + (∑ j : Fin 4, v j) ^ 3

/-- Two depth-`2` (`1`-hidden-layer) feedforward branch networks `ℝ^2 → ℝ^2 → ℝ^2` isolating
the first and second `ReLU`-activated coordinates. -/
noncomputable def witnessBranchNets (ℓ : Fin 2) : ANN :=
  ⟨2, 2, ANNChain.cons (⟨1, 0⟩ : AffineLayer 2 2) (ANNChain.single
    (⟨Matrix.of fun i j ↦ if i = ℓ ∧ j = ℓ then 1 else 0, 0⟩ : AffineLayer 2 2))⟩

@[simp] lemma length_witnessBranchNets (ℓ : Fin 2) : (witnessBranchNets ℓ).length = 2 := by rfl
@[simp] lemma inDim_witnessBranchNets (ℓ : Fin 2) : (witnessBranchNets ℓ).inDim = 2 := by rfl
@[simp] lemma outDim_witnessBranchNets (ℓ : Fin 2) : (witnessBranchNets ℓ).outDim = 2 := by rfl

private lemma witnessBranchNets_mode_apply (ℓ : Fin 2) (u : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : neimANNMode (witnessBranchNets ℓ) relu
      (inDim_witnessBranchNets ℓ) (outDim_witnessBranchNets ℓ) u i =
      if i = ℓ then relu (u ℓ) else 0 := by
  rw [neimANNMode_apply, ANN.realizeEuclidVec_apply, ANN.realizeAt_apply]
  fin_cases ℓ <;> fin_cases i <;> simp [witnessBranchNets, AffineLayer.eval_apply,
    multidimAct_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Joint non-vacuity and structural-equivalence theorem on a concrete `n = 4, r = 2, p = 2,
k = 2` system: `witnessPodBasis` has orthonormal columns, `witnessNonlocalNonlin` is genuinely
nonlocal and nonlinear, `witnessBranchNets` has depth `2` and realizes two non-constant
linearly independent `ReLU` modes on `ℝ^2`, and the stacked `DeepONet` evaluation coincides
identically with `neimANNApprox` across all reduced states and parameters. -/
theorem exists_nondegenerate_neim_deepONet_instance :
    ∃ (hL : ∀ j : Fin 2, (witnessBranchNets j).length = 2)
      (hbi : ∀ j : Fin 2, (witnessBranchNets j).inDim = 2)
      (hbo : ∀ j : Fin 2, (witnessBranchNets j).outDim = 2),
      let D := neimToDeepONet 2 witnessBranchNets hL hbi hbo (ANN.idRelu 2)
        (ANN.inDim_idRelu 2) (ANN.outDim_idRelu 2)
      witnessPodBasisᵀ * witnessPodBasis = 1 ∧
        (∃ v₁ v₂ : EuclideanSpace ℝ (Fin 4), ∃ μ : EuclideanSpace ℝ (Fin 2),
          v₁ 0 = v₂ 0 ∧ witnessNonlocalNonlin v₁ μ 0 ≠ witnessNonlocalNonlin v₂ μ 0) ∧
        D.branch.length = 2 ∧ D.trunk.length = 2 ∧
        (∀ j : Fin 2, ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2),
          neimANNMode (witnessBranchNets j) relu (hbi j) (hbo j) u₁ ≠
            neimANNMode (witnessBranchNets j) relu (hbi j) (hbo j) u₂) ∧
        LinearIndependent ℝ (fun j : Fin 2 ↦
          neimANNMode (witnessBranchNets j) relu (hbi j) (hbo j)) ∧
        (∀ (vTilde : EuclideanSpace ℝ (Fin 2)) (μ : EuclideanSpace ℝ (Fin 2)),
          D.eval relu vTilde.ofLp μ = neimANNApprox
            (fun μ' j ↦ (ANN.idRelu 2).realizeAt relu
              (ANN.inDim_idRelu 2) (ANN.outDim_idRelu 2) μ'.ofLp j)
            witnessBranchNets relu hbi hbo vTilde μ) := by
  refine ⟨length_witnessBranchNets, inDim_witnessBranchNets, outDim_witnessBranchNets,
    witnessPodBasis_orthonormal, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 3 then 1 else 0), 0, rfl, fun h0 ↦ ?_⟩
    have h1 : witnessNonlocalNonlin
        (WithLp.toLp 2 fun i : Fin 4 ↦ if i = 3 then 1 else 0) 0 0 = 1 := by
      simp [witnessNonlocalNonlin]
    have h2 : witnessNonlocalNonlin 0 0 0 = 0 := by simp [witnessNonlocalNonlin]
    linarith
  · exact neimToDeepONet_branch_length (by decide) witnessBranchNets _ _ _ (ANN.idRelu 2) _ _
  · rw [neimToDeepONet_trunk_length]; exact ANN.length_idRelu 2
  · intro j; refine ⟨0, WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun h ↦ ?_⟩
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w j) h
    rw [witnessBranchNets_mode_apply, witnessBranchNets_mode_apply] at hj; simp [relu_def] at hj
  · rw [Fintype.linearIndependent_iff]; intro g hg j
    have heval := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w j)
      (congrFun hg (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))))
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at heval
    rw [witnessBranchNets_mode_apply, witnessBranchNets_mode_apply] at heval
    fin_cases j <;> simpa [relu_def] using heval
  · exact neimToDeepONet_eval_eq_neimANNApprox 2 witnessBranchNets _ _ _ (ANN.idRelu 2) _ _ relu

/-- End-to-end non-vacuity theorem on `P_box = Metric.closedBall 0 1 ⊆ ℝ^2`, jointly instantiating
`witnessPodBasis`, `witnessNonlocalNonlin`, offline greedy `neimTrainSteps` (`m = 3` distinct
points in `P_box`, positive initial error, injective selection, and non-increasing error),
`neimExactModes` with zero `L^2` projection error, and the compact-domain `L^2` error bound. -/
theorem neim_end_to_end_compact_witness :
    let P_box : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ν := MeasureTheory.volume.restrict P_box
    let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i : Fin 4 ↦ if i = 0 then 1 else 0
    let μs : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 fun j : Fin 2 ↦
      if k.val = 1 ∧ j.val = 0 then (1 / 2 : ℝ)
      else if k.val = 2 ∧ j.val = 1 then (1 / 2 : ℝ) else 0
    let vs : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ v₀
    let hbi := inDim_witnessBranchNets; let hbo := outDim_witnessBranchNets
    let fitANN := fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 3 → EuclideanSpace ℝ (Fin 2)) ↦
      neimANNMode (witnessBranchNets 0) relu (hbi 0) (hbo 0)
    let hw (i : Fin 3) (μ : EuclideanSpace ℝ (Fin 2)) := kroneckerWeight_nonneg (μs i) μ
    let st₂ := neimTrainSteps witnessPodBasis witnessNonlocalNonlin kroneckerWeight μs vs hw
      fitANN 2 (by decide)
    let st₀ := neimTrainSteps witnessPodBasis witnessNonlocalNonlin kroneckerWeight μs vs hw
      fitANN 0 (by decide)
    let N_red (μ : EuclideanSpace ℝ (Fin 2)) :=
      projNonlin witnessPodBasis witnessNonlocalNonlin v₀ μ
    let y (a : Fin 2) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun b ↦ if a = b then 1 else 0
    let z := neimExactModes y
    let M_net (j : Fin 2) := neimANNMode (witnessBranchNets j) relu (hbi j) (hbo j)
    let θ_hat (μ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :=
      (ANN.idRelu 2).realizeAt relu (ANN.inDim_idRelu 2) (ANN.outDim_idRelu 2) μ.ofLp j
    let θ_exact (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) := ⟪z i, N_red μ⟫_ℝ
    0 < MeasureTheory.volume.real P_box ∧ (∀ k : Fin 3, μs k ∈ P_box) ∧ Function.Injective μs ∧
      Function.Injective st₂.selIdx ∧
      0 < neimWeightedSqError witnessPodBasis witnessNonlocalNonlin kroneckerWeight μs vs
        st₀.approx (μs 0) ∧
      neimWeightedSqError witnessPodBasis witnessNonlocalNonlin kroneckerWeight μs vs
        st₂.approx (μs 0) ≤ neimWeightedSqError witnessPodBasis witnessNonlocalNonlin
          kroneckerWeight μs vs st₀.approx (μs 0) ∧
      l2Norm ν (fun μ ↦ N_red μ - exactModeAction z (θ_exact μ)) = 0 ∧
      neimGenError ν N_red M_net id θ_hat ≤
        l2Norm ν (fun μ ↦ N_red μ - exactModeAction z (θ_exact μ)) +
        ∑ i : Fin 2, l2Norm ν (fun μ ↦ z i - M_net i μ) * linfNorm ν (fun μ ↦ θ_exact μ i) +
        Real.sqrt (MeasureTheory.volume.real P_box) *
          ∑ i : Fin 2, linfNorm ν (fun μ ↦ θ_exact μ i - θ_hat μ i) +
        ∑ i : Fin 2, l2Norm ν (fun μ ↦ M_net i μ - z i) *
          linfNorm ν (fun μ ↦ θ_exact μ i - θ_hat μ i) := by
  intro P_box ν v₀ μs vs hbi hbo fitANN hw st₂ st₀ N_red y z M_net θ_hat θ_exact
  have hP_comp : IsCompact P_box := isCompact_closedBall 0 1
  have hP_meas : MeasurableSet P_box := measurableSet_closedBall
  have hvol_pos : 0 < MeasureTheory.volume.real P_box := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos MeasureTheory.volume 0 zero_lt_one).ne' hP_comp.measure_lt_top.ne
  have hμs_mem (k : Fin 3) : μs k ∈ P_box := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖μs k‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; fin_cases k <;> simp [μs, Fin.sum_univ_two] <;> norm_num
    nlinarith [norm_nonneg (μs k)]
  have hμs_inj : Function.Injective μs := fun a b hab ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hab
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hab
    fin_cases a <;> fin_cases b <;> simp [μs] at h0 h1 ⊢
  have herr_pos : 0 < neimWeightedSqError witnessPodBasis witnessNonlocalNonlin kroneckerWeight
      μs vs st₀.approx (μs 0) := by
    rw [neimWeightedSqError_kroneckerWeight_of_injective witnessPodBasis witnessNonlocalNonlin
      μs vs hμs_inj st₀.approx 0, show st₀.approx = fun _ _ ↦ 0 from by
      rw [NeimIterate.approx_def]; exact funext₂ fun u μ ↦ neimApprox_zero _ _ u μ,
      neimPointwiseError_zero_approx]
    have hc : projNonlin witnessPodBasis witnessNonlocalNonlin (vs 0) (μs 0) 0 = 2 := by
      simp [projNonlin_def, podProj_def, matMulEuclid_apply, witnessPodBasis,
        witnessNonlocalNonlin, vs, v₀, μs, Matrix.mulVec, dotProduct]; norm_num
    exact sq_pos_of_pos (norm_pos_iff.mpr fun hz ↦ by rw [hz] at hc; norm_num at hc)
  have hy_li : LinearIndependent ℝ y := Fintype.linearIndependent_iff.mpr fun g hg a ↦ by
    have ha := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w a) hg
    fin_cases a <;> simpa [y, Fin.sum_univ_two] using ha
  have hN_cont : Continuous N_red := by
    rw [show N_red = fun μ ↦ podProj witnessPodBasis (witnessNonlocalNonlin v₀ μ) from
      funext fun μ ↦ projNonlin_def _ _ _ μ]
    exact (continuous_podProj witnessPodBasis).comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).mul
        ((Real.continuous_exp.comp (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).mul
          continuous_const)).sub continuous_const)).add continuous_const))
  have hθ_cont (i : Fin 2) : Continuous (fun μ : EuclideanSpace ℝ (Fin 2) ↦ θ_hat μ i) :=
    (continuous_apply i).comp
      (((ANN.idRelu 2).continuous_realizeAt continuous_relu
        (ANN.inDim_idRelu 2) (ANN.outDim_idRelu 2)).comp (PiLp.continuous_ofLp 2 _))
  exact ⟨hvol_pos, hμs_mem, hμs_inj,
    neimTrainSteps_selIdx_injective _ _ _ _ _ hw fitANN 2 (by decide), herr_pos,
    neimTrainSteps_weightedSqError_le _ _ _ _ _ hw fitANN (μs 0) (Nat.zero_le 2) (by decide),
    (projection_error_neimExactModes_eq_zero ν hy_li N_red).2.2.2,
    neim_local_error_estimate_compact hP_comp hP_meas (orthonormal_neimExactModes hy_li)
      hN_cont.continuousOn (fun i ↦ continuous_neimANNMode _ continuous_relu _ _)
      continuousOn_id (fun i ↦ (hθ_cont i).continuousOn)⟩
end ConcreteInstantiation
end Papers.arxiv_2406_03562
