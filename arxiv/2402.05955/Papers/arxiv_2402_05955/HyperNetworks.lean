module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc
   Thang, "A Hyper-Transformer model for Controllable Pareto Front Learning with Split
   Feasibility Constraints", arXiv:2402.05955 (v1), https://arxiv.org/abs/2402.05955. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import PaperLib.NumericalAnalysis.Transformer.UniversalApproximation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hyper-MLP, Hyper-Trans, Universal Approximation, and Constraint Layers

Formalization of the neural architectures, universal approximation theorems, solution constraint
layers, and Appendix A parameter counts from Sections 4.1–4.3 and Appendix A.1–A.2 of Tran Anh
Tuan, Nguyen Viet Dung, and Tran Ngoc Thang, *"A Hyper-Transformer model for Controllable Pareto
Front Learning with Split Feasibility Constraints"* (`arXiv:2402.05955v1`).

All Hyper-MLP, Cybenko (1989), Hanin (2017), GeLU, Hyper-Trans equivariance, smoothness, and
universal approximation (`hyperTrans_universal_approx_lp`), solution constraint layer, and
Appendix A.1/A.2 parameter-count results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Hyper-MLP & UATs (Sec. 4.1)**: `unitHyperCube`, `unitCoordCube`, `hyperMlpEval`,
  `IsSigmoidal`, `cybenko_sigmoidal_universal_approx`, `not_isPolynomialFun_relu`,
  `hanin_relu_universal_approx`.
- **GeLU, Hyper-Trans & Yun et al. (Sec. 4.2)**: `gelu`, `contDiff_gelu`, `HyperTransBlock`,
  `HyperTransPipeline`, `exists_nontrivial_hyperTransPipeline`, `hyperTrans_universal_approx_lp`.
- **Constraint layers (Sec. 4.3)**: `reluConstraint`, `sigmoidConstraint`,
  `boxSigmoidConstraint`, `softmaxConstraint`, with range, simplex, continuity, and smoothness
  APIs.
- **Appendix A.1/A.2 & Table 1**: `hyperMlpCore`, `hyperMlpPipeline`, `hyperTransTableFormula`,
  `hyperTransStatedFormula`, gap/discrepancy theorems, and `table1_paramCounts_verify`.

## Source correspondence & notes

Anchored to `cas-sc-template.tex` (`arXiv:2402.05955v1`): Secs.
4.1–4.3, Fig. `\ref{fig:wo_join_input}`, Table 1, and
Appendix A.1–A.2. Typographical notes: (1) `(\ref{Hyper-MLP})` writes `W^1 a + b^1` for
`W^1 r + b^1` and omits final bias `b^k`; (2) `\ref{theorem_mlp}` writes `h(r)` in the sup over
`x ∈ [0, 1]^{d_in}`; (3) `(\ref{Hyper-Trans})` writes `h`, `r`, `1_n^T` for `e`, `l`, `1_m^T`;
(4) softmax writes `e^{x_r^i}` in the denominator instead of `e^{x_r^j}`; (5) Appendix A.1 states
`4d^2 + 4d` for the Hyper-Trans core while Eq. (A.1) and Table 1 evaluate
`6d^2 + 6d + 2md + (d + 1)n`.
-/

public section

namespace Papers.arxiv_2402_05955

open Filter Topology

/-! ### 1. Hyper-MLP Architecture, Cybenko (1989), and Hanin (2017) -/

section HyperMLP

/-- The closed unit hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitHyperCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional equality for `unitHyperCube`. -/
theorem unitHyperCube_def (d : ℕ) : unitHyperCube d =
    {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl
/-- Membership characterization for `unitHyperCube`. -/
@[simp, grind =] theorem mem_unitHyperCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHyperCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- `unitHyperCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitHyperCube (d : ℕ) : IsCompact (unitHyperCube d) := by
  have himg : unitHyperCube d =
      (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_unitHyperCube_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ i ↦ hyx ▸ hy i⟩
  rw [himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The closed unit hypercube `[0, 1]^d` in coordinate space `Fin d → ℝ`. -/
def unitCoordCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional equality for `unitCoordCube`. -/
theorem unitCoordCube_def (d : ℕ) :
    unitCoordCube d = {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl
/-- Membership characterization for `unitCoordCube`. -/
@[simp, grind =] theorem mem_unitCoordCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCoordCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- `unitCoordCube d` is compact in `Fin d → ℝ`. -/
theorem isCompact_unitCoordCube (d : ℕ) : IsCompact (unitCoordCube d) := by
  have heq : unitCoordCube d = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [mem_unitCoordCube_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Hyper-MLP evaluation `h_mlp(r; [W, b])` of `Φ : NeuralNetwork.ANN` with activation `σ`
(`(\ref{Hyper-MLP})`, correcting `W^1 a + b^1` to `W^1 r + b^1`). -/
def hyperMlpEval (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (r : Fin m → ℝ) : Fin n → ℝ :=
  Φ.realizeAt σ hin hout r
/-- Function-level definitional equality for `hyperMlpEval`. -/
theorem hyperMlpEval_def (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    hyperMlpEval Φ σ hin hout = Φ.realizeAt σ hin hout := by rfl
/-- Pointwise evaluation formula for `hyperMlpEval`. -/
@[simp, grind =] theorem hyperMlpEval_apply (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (r : Fin m → ℝ) :
    hyperMlpEval Φ σ hin hout r = Φ.realizeAt σ hin hout r := by rfl
/-- Hyper-MLP evaluation is continuous for any continuous activation `σ`. -/
theorem continuous_hyperMlpEval (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    Continuous (hyperMlpEval Φ σ hin hout) := by
  rw [hyperMlpEval_def]; exact Φ.continuous_realizeAt hσ hin hout
/-- Hyper-MLP evaluation is `ContDiff ℝ r` whenever `σ` is `ContDiff ℝ r`. -/
theorem contDiff_hyperMlpEval (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ} {r : WithTop ℕ∞}
    (hσ : ContDiff ℝ r σ) {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    ContDiff ℝ r (hyperMlpEval Φ σ hin hout) := by
  rw [hyperMlpEval_def]; exact Φ.contDiff_realizeAt hσ hin hout

/-- Cybenko (1989) sigmoidal condition: `σ t → 0` as `t → -∞` and `σ t → 1` as `t → +∞`. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Filter.Tendsto σ Filter.atBot (nhds 0) ∧ Filter.Tendsto σ Filter.atTop (nhds 1)
/-- Definitional equality for `IsSigmoidal`. -/
theorem isSigmoidal_def (σ : ℝ → ℝ) : IsSigmoidal σ =
    (Filter.Tendsto σ Filter.atBot (nhds 0) ∧ Filter.Tendsto σ Filter.atTop (nhds 1)) := by rfl
/-- Logical characterization of `IsSigmoidal`. -/
@[simp, grind =] theorem isSigmoidal_iff {σ : ℝ → ℝ} : IsSigmoidal σ ↔
    Filter.Tendsto σ Filter.atBot (nhds 0) ∧ Filter.Tendsto σ Filter.atTop (nhds 1) := by rfl
/-- Positive witness: `Real.sigmoid` is sigmoidal. -/
theorem isSigmoidal_sigmoid : IsSigmoidal Real.sigmoid :=
  ⟨Real.tendsto_sigmoid_atBot, Real.tendsto_sigmoid_atTop⟩

/-- Negative witness: `NeuralNetwork.relu` is not sigmoidal. -/
theorem not_isSigmoidal_relu : ¬ IsSigmoidal NeuralNetwork.relu := by
  rintro ⟨_, htop⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htop (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  have hlt := hM (max M 2) (le_max_left M 2)
  rw [NeuralNetwork.relu_eq_self_of_nonneg (by positivity)] at hlt
  exact (Set.mem_Iio.mp hlt).not_ge (le_max_right M 2)

/-- Every sigmoidal function `σ` is non-polynomial (`¬ NeuralNetwork.IsPolynomialFun σ`). -/
theorem IsSigmoidal.not_isPolynomialFun {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) :
    ¬ NeuralNetwork.IsPolynomialFun σ := by
  intro hpoly; obtain ⟨p, hp⟩ := (NeuralNetwork.isPolynomialFun_iff σ).mp hpoly
  by_cases hdeg : p.natDegree = 0
  · let c : ℝ := p.coeff 0
    have hpC : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hconst : σ = fun _ ↦ c := funext fun x ↦ by rw [← hp x, hpC, Polynomial.eval_C]
    rw [isSigmoidal_iff, hconst] at hσ
    exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds hσ.1).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hσ.2))
  · have hnorm : Filter.Tendsto (fun x : ℝ ↦ ‖p.eval x‖) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_norm_atTop p
        (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg))
        (by simpa [Real.norm_eq_abs] using tendsto_abs_atTop_atTop)
    have heq : (fun x : ℝ ↦ ‖p.eval x‖) = fun x : ℝ ↦ |σ x| :=
      funext fun x ↦ by rw [hp x, Real.norm_eq_abs]
    rw [heq] at hnorm
    have hlim : Filter.Tendsto (fun x : ℝ ↦ |σ x|) Filter.atTop (nhds 1) := by
      simpa using hσ.2.abs
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, |σ x| < 2 :=
      hlim (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ |σ x| := hnorm (Filter.mem_atTop 2)
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists; linarith

private lemma singleHiddenLayerZeroBias_inner_eq {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    (W₁.mulVec x.ofLp) j = @inner ℝ _ _ (WithLp.toLp 2 (fun i ↦ W₁ j i)) x := by
  simp only [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Cybenko (1989) Universal Approximation Theorem** (`cas-sc-template.tex:492-501`, standard
Lean axioms): any continuous sigmoidal `σ` gives single-hidden-layer Hyper-MLP sums
`∑ j, α j * σ (⟪y j, x⟫ + θ j)` uniformly `ε`-dense in `C(unitHyperCube d)`. -/
theorem cybenko_sigmoidal_universal_approx {d : ℕ} {σ : ℝ → ℝ}
    (hcont : Continuous σ) (hsig : IsSigmoidal σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (unitHyperCube d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (θ α : Fin N → ℝ)
      (y : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ j x, (W₁.mulVec x.ofLp) j = @inner ℝ _ _ (y j) x) ∧
      ∀ x ∈ unitHyperCube d,
        |(hyperMlpEval (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ θ α)
            σ rfl rfl x.ofLp) 0 - f x| < ε ∧
        |∑ j : Fin N, α j * σ (@inner ℝ _ _ (y j) x + θ j) - f x| < ε := by
  obtain ⟨N, W₁, θ, α, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerZeroBias_approx_compact_of_not_polynomial
      hcont hsig.not_isPolynomialFun (isCompact_unitHyperCube d) hf hε
  refine ⟨N, W₁, θ, α, fun j ↦ WithLp.toLp 2 (fun i ↦ W₁ j i),
    fun j x ↦ singleHiddenLayerZeroBias_inner_eq W₁ x j, fun x hx ↦ ?_⟩
  have h1 := happrox x hx
  rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias] at h1
  have heval : (hyperMlpEval (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ θ α)
      σ rfl rfl x.ofLp) 0 = ∑ j : Fin N, α j * σ ((W₁.mulVec x.ofLp) j + θ j) :=
    NeuralNetwork.ANN.realize_singleHiddenLayerZeroBias W₁ θ α σ x.ofLp
  have hsum : (∑ j : Fin N, α j * σ (@inner ℝ _ _ (WithLp.toLp 2 fun i ↦ W₁ j i) x + θ j)) =
      ∑ j : Fin N, α j * σ ((W₁.mulVec x.ofLp) j + θ j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [singleHiddenLayerZeroBias_inner_eq W₁ x j]
  rw [heval, hsum]; exact ⟨h1, h1⟩

/-- The ReLU activation `NeuralNetwork.relu` is not a polynomial function. -/
theorem not_isPolynomialFun_relu : ¬ NeuralNetwork.IsPolynomialFun NeuralNetwork.relu := by
  intro hpoly; obtain ⟨p, hp⟩ := (NeuralNetwork.isPolynomialFun_iff NeuralNetwork.relu).mp hpoly
  have hinf : Set.Infinite {x : ℝ | p.IsRoot x} := by
    refine Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ Nat.cast_injective (neg_inj.mp hab)) fun n ↦ ?_
    change p.eval (-(n : ℝ)) = 0
    rw [hp, NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n))]
  have h1 : p.eval 1 = NeuralNetwork.relu 1 := hp 1
  rw [Polynomial.eq_zero_of_infinite_isRoot p hinf, Polynomial.eval_zero,
    NeuralNetwork.relu_eq_self_of_nonneg zero_le_one] at h1
  exact zero_ne_one h1

private lemma singleHiddenLayerMulti_pad_eq {d_in d_out N : ℕ}
    (W₁ : Matrix (Fin N) (Fin d_in) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d_out) (Fin N) ℝ)
    (a : ℝ → ℝ) (x : Fin d_in → ℝ) :
    (NeuralNetwork.ANN.singleHiddenLayerMulti
      (Matrix.of fun k j ↦ Fin.lastCases 0 (fun i ↦ W₁ i j) k) (Fin.lastCases 0 b₁)
      (Matrix.of fun r k ↦ Fin.lastCases 0 (fun i ↦ W₂ r i) k)).realize a x =
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize a x := by
  rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti,
    NeuralNetwork.ANN.realize_singleHiddenLayerMulti]
  ext r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.of_apply,
    Fin.lastCases_last, zero_mul, add_zero, Fin.lastCases_castSucc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmv : ((Matrix.of fun k' j ↦ Fin.lastCases 0 (fun i ↦ W₁ i j) k').mulVec x) k.castSucc =
      (W₁.mulVec x) k := by simp [Matrix.mulVec, dotProduct]
  simp [hmv]

/-- **Hanin (2017) Universal Approximation Theorem for ReLU Networks** (`\label{theorem_mlp}`,
`cas-sc-template.tex:503-508`, standard Lean axioms): for continuous `f` on `unitCoordCube d_in`,
`ε > 0`, and depth `L ≥ 2`, there exists a ReLU `ANN` of depth `L` (positive dims when
`0 < d_in`, `0 < d_out`) `ε`-approximating `f` in Euclidean norm (correcting `h(r)` to `h(x)`). -/
theorem hanin_relu_universal_approx {d_in d_out : ℕ}
    {f : (Fin d_in → ℝ) → (Fin d_out → ℝ)} (hf : ContinuousOn f (unitCoordCube d_in))
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 2 ≤ L) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d_in) (hout : Φ.outDim = d_out),
      Φ.length = L ∧ (0 < d_in → 0 < d_out → Φ.HasPosDims) ∧
      ∀ x ∈ unitCoordCube d_in,
        ‖WithLp.toLp 2 (f x) - WithLp.toLp 2 (hyperMlpEval Φ NeuralNetwork.relu hin hout x)‖ <
          ε := by
  have hfE : ∀ j : Fin d_out,
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin d_in) ↦ f x.ofLp j) (unitHyperCube d_in) :=
    fun j ↦ (continuous_apply j).continuousOn.comp
      (hf.comp (PiLp.continuous_ofLp 2 _).continuousOn fun _ hx ↦ hx) (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      NeuralNetwork.continuous_relu not_isPolynomialFun_relu (isCompact_unitHyperCube d_in) hfE hε
  let Φ₀ := NeuralNetwork.ANN.singleHiddenLayerMulti
    (Matrix.of fun k j ↦ Fin.lastCases 0 (fun i ↦ W₁ i j) k) (Fin.lastCases 0 b₁)
    (Matrix.of fun r k ↦ Fin.lastCases 0 (fun i ↦ W₂ r i) k)
  let Φ := Φ₀.extendDepth L
  have hin : Φ.inDim = d_in := by
    rw [NeuralNetwork.ANN.inDim_extendDepth, NeuralNetwork.ANN.inDim_singleHiddenLayerMulti]
  have hout : Φ.outDim = d_out := by
    rw [NeuralNetwork.ANN.outDim_extendDepth, NeuralNetwork.ANN.outDim_singleHiddenLayerMulti]
  refine ⟨Φ, hin, hout, NeuralNetwork.ANN.length_extendDepth Φ₀ (by simpa [Φ₀] using hL),
    fun hdin hdout ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos₀ : Φ₀.HasPosDims := by
      rw [NeuralNetwork.ANN.hasPosDims_def, NeuralNetwork.ANN.dims_singleHiddenLayerMulti]
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> omega
    exact NeuralNetwork.ANN.hasPosDims_extendDepth hpos₀ L
  · have hnorm := (happrox (WithLp.toLp 2 x) (fun i ↦ hx i)).1
    have hreal : hyperMlpEval Φ NeuralNetwork.relu hin hout x =
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize NeuralNetwork.relu x := by
      rw [hyperMlpEval_apply, NeuralNetwork.ANN.realizeAt_def]
      have h1 : (Φ₀.extendDepth L).realize NeuralNetwork.relu (NeuralNetwork.castVec hin x) =
          Φ₀.realize NeuralNetwork.relu (NeuralNetwork.castVec hin x) :=
        NeuralNetwork.ANN.realize_extendDepth Φ₀ L (NeuralNetwork.castVec hin x)
      have h2 : NeuralNetwork.castVec hout.symm
          ((Φ₀.extendDepth L).realize NeuralNetwork.relu (NeuralNetwork.castVec hin x)) =
          Φ₀.realize NeuralNetwork.relu x := by rw [h1]; rfl
      exact h2.trans (singleHiddenLayerMulti_pad_eq W₁ b₁ W₂ NeuralNetwork.relu x)
    rw [hreal, norm_sub_rev]; exact hnorm

end HyperMLP

/-! ### 2. GeLU, Hyper-Trans Architecture, and Yun et al. (2019/2020) -/

section HyperTrans

/-- Gaussian Error Linear Unit (GeLU) activation `gelu x = (1 / 2) * x * (1 + erf (x / √2))`. -/
noncomputable def gelu (x : ℝ) : ℝ := (1 / 2 : ℝ) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 2))
/-- Function-level definitional equality for `gelu`. -/
theorem gelu_def :
    gelu = fun x : ℝ ↦ (1 / 2 : ℝ) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) := by rfl
/-- Pointwise evaluation formula for `gelu`. -/
@[simp, grind =] theorem gelu_apply (x : ℝ) :
    gelu x = (1 / 2 : ℝ) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) := by rfl
/-- `gelu 0 = 0`. -/
@[grind =] theorem gelu_zero : gelu 0 = 0 := by simp [gelu_apply]
/-- `gelu x` is strictly positive whenever `0 < x`. -/
theorem gelu_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x := by
  rw [gelu_apply]
  have herf := TauCeti.Real.erf_pos (div_pos hx (Real.sqrt_pos.mpr zero_lt_two)); positivity
/-- `gelu x` is nonnegative whenever `0 ≤ x`. -/
theorem gelu_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gelu x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact gelu_zero.ge
  · exact (gelu_pos_of_pos hpos).le

private lemma analyticOnNhd_erf_real : AnalyticOnNhd ℝ TauCeti.Real.erf Set.univ := by
  intro x _
  have hc : AnalyticAt ℝ Complex.erf (x : ℂ) := (Complex.analyticAt_erf (x : ℂ)).restrictScalars
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ (Complex.erf (t : ℂ)).re) x :=
    (Complex.reCLM.analyticAt _).comp (hc.comp (Complex.ofRealCLM.analyticAt x))
  have heq : (fun t : ℝ ↦ (Complex.erf (t : ℂ)).re) = TauCeti.Real.erf :=
    funext fun t ↦ by rw [Complex.erf_ofReal, Complex.ofReal_re]
  rwa [heq] at hcomp

/-- `gelu` is `ContDiff ℝ r` for every regularity order `r : WithTop ℕ∞` (including `r = ⊤`). -/
theorem contDiff_gelu {r : WithTop ℕ∞} : ContDiff ℝ r gelu := by
  rw [gelu_def]
  exact (contDiff_const.mul contDiff_id).mul
    (contDiff_const.add (analyticOnNhd_erf_real.contDiff.comp (contDiff_id.div_const _)))
/-- `gelu` is globally continuous on `ℝ`. -/
theorem continuous_gelu : Continuous gelu := (contDiff_gelu (r := 0)).continuous

/-- Hyper-Trans Transformer block generalizing `NeuralNetwork.TransformerBlock` to an arbitrary
FFN activation `act : ℝ → ℝ` (such as `NeuralNetwork.relu` or `gelu`). -/
@[ext] structure HyperTransBlock (d e k l : ℕ) extends NeuralNetwork.TransformerBlock d e k l

namespace HyperTransBlock

section Eval

variable {d e k l : ℕ}

/-- Evaluate a `HyperTransBlock` with activation `act` on `X : Fin m → Fin d → ℝ`
(`(\ref{Hyper-Trans})`, with `e` heads, head size `k`, FFN hidden width `l`, and `m` tokens). -/
noncomputable def eval (act : ℝ → ℝ) (B : HyperTransBlock d e k l) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  let Y := B.toTransformerBlock.attnSublayer X
  Y + B.toTransformerBlock.ffn.evalSeq act Y
/-- Function-level definitional equality for `HyperTransBlock.eval`. -/
theorem eval_def (act : ℝ → ℝ) (B : HyperTransBlock d e k l) {m : ℕ} :
    B.eval act (m := m) = fun X ↦ B.toTransformerBlock.attnSublayer X +
      B.toTransformerBlock.ffn.evalSeq act (B.toTransformerBlock.attnSublayer X) := by rfl
/-- Pointwise evaluation formula for `HyperTransBlock.eval`. -/
@[simp, grind =] theorem eval_apply (act : ℝ → ℝ) (B : HyperTransBlock d e k l) {m : ℕ}
    (X : Fin m → Fin d → ℝ) (i : Fin m) (r : Fin d) :
    B.eval act X i r = B.toTransformerBlock.attnSublayer X i r +
      B.toTransformerBlock.ffn.eval act (B.toTransformerBlock.attnSublayer X i) r := by rfl
/-- Under `NeuralNetwork.relu`, `HyperTransBlock.eval` equals `TransformerBlock.eval`. -/
@[simp, grind =] theorem eval_relu (B : HyperTransBlock d e k l) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : B.eval NeuralNetwork.relu X = B.toTransformerBlock.eval X := by
  rw [eval_def, NeuralNetwork.TransformerBlock.eval_def]
/-- Every `HyperTransBlock.eval act B` is permutation-equivariant in token index `Fin m`. -/
theorem isPermEquivariant_eval (act : ℝ → ℝ) (B : HyperTransBlock d e k l) {m : ℕ} :
    Function.IsPermEquivariant (B.eval act (m := m)) := by
  have hattn := B.toTransformerBlock.isPermEquivariant_attnSublayer (m := m)
  have hffn : Function.IsPermEquivariant (B.toTransformerBlock.ffn.evalSeq act (m := m)) := by
    have heq : B.toTransformerBlock.ffn.evalSeq act (m := m) =
        Function.tokenwiseMap (B.toTransformerBlock.ffn.eval act) := by
      ext X i r; simp [NeuralNetwork.FeedForwardSublayer.evalSeq_apply]
    rw [heq]; exact Function.isPermEquivariant_tokenwiseMap (B.toTransformerBlock.ffn.eval act)
  exact hattn.add (hffn.comp hattn)
/-- Every `HyperTransBlock.eval act B` is continuous whenever `act` is continuous. -/
theorem continuous_eval {act : ℝ → ℝ} (ha : Continuous act) (B : HyperTransBlock d e k l)
    {m : ℕ} : Continuous (B.eval act (m := m)) := by
  rw [eval_def]
  have hffn : Continuous (B.toTransformerBlock.ffn.evalSeq act (m := m)) := by
    refine continuous_pi fun i ↦ ?_
    have hev := B.toTransformerBlock.ffn.fc2.continuous_eval.comp
      ((NeuralNetwork.continuous_multidimAct ha).comp
        B.toTransformerBlock.ffn.fc1.continuous_eval)
    have hrow : (fun X : Fin m → Fin d → ℝ ↦ B.toTransformerBlock.ffn.evalSeq act X i) =
        fun X ↦ B.toTransformerBlock.ffn.eval act (X i) :=
      funext fun X ↦ B.toTransformerBlock.ffn.evalSeq_apply act X i
    rw [hrow]; exact hev.comp (continuous_apply i)
  exact B.toTransformerBlock.continuous_attnSublayer.add
    (hffn.comp B.toTransformerBlock.continuous_attnSublayer)

private lemma contDiff_attnSublayer_of_pos (B : NeuralNetwork.TransformerBlock d e k l)
    {m : ℕ} (hm : 0 < m) {r : WithTop ℕ∞} : ContDiff ℝ r (B.attnSublayer (m := m)) := by
  have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hdef : B.attnSublayer (m := m) =
      fun X ↦ X + Function.multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1) X :=
    funext fun X ↦ B.attnSublayer_def X
  rw [hdef]; exact contDiff_id.add
    ((Function.contDiff_multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1)).of_le le_top)

/-- Whenever `0 < m` and `act` is `ContDiff ℝ r`, `B.eval act` is `ContDiff ℝ r`. -/
theorem contDiff_eval {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    (B : HyperTransBlock d e k l) {m : ℕ} (hm : 0 < m) : ContDiff ℝ r (B.eval act (m := m)) := by
  rw [eval_def]; have hattn := contDiff_attnSublayer_of_pos B.toTransformerBlock hm (r := r)
  exact hattn.add ((B.toTransformerBlock.ffn.contDiff_evalSeq ha).comp hattn)
/-- With `gelu` activation and `0 < m`, `B.eval gelu` is `ContDiff ℝ r` (including `r = ⊤`). -/
theorem contDiff_eval_gelu (B : HyperTransBlock d e k l) {m : ℕ} (hm : 0 < m)
    {r : WithTop ℕ∞} : ContDiff ℝ r (B.eval gelu (m := m)) := contDiff_eval contDiff_gelu B hm

/-- Sequentially evaluate a finite list of `HyperTransBlock` layers with activation `act`. -/
noncomputable def evalStack (act : ℝ → ℝ) (blocks : List (HyperTransBlock d e k l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ := blocks.foldl (fun Z B ↦ B.eval act Z) X
/-- Function-level definitional equality for `HyperTransBlock.evalStack`. -/
theorem evalStack_def (act : ℝ → ℝ) (blocks : List (HyperTransBlock d e k l)) {m : ℕ} :
    evalStack act blocks (m := m) = fun X ↦ blocks.foldl (fun Z B ↦ B.eval act Z) X := by rfl
/-- Evaluating an empty `HyperTransBlock` stack is the identity. -/
@[simp, grind =] theorem evalStack_nil (act : ℝ → ℝ) {m : ℕ} (X : Fin m → Fin d → ℝ) :
    evalStack act ([] : List (HyperTransBlock d e k l)) X = X := by rfl
/-- Evaluating a `cons` stack evaluates the head block then the remaining stack. -/
@[simp, grind =] theorem evalStack_cons (act : ℝ → ℝ) (B : HyperTransBlock d e k l)
    (blocks : List (HyperTransBlock d e k l)) {m : ℕ} (X : Fin m → Fin d → ℝ) :
    evalStack act (B :: blocks) X = evalStack act blocks (B.eval act X) := by rfl
/-- Evaluating a concatenated `HyperTransBlock` stack equals sequential evaluation. -/
theorem evalStack_append (act : ℝ → ℝ) (l₁ l₂ : List (HyperTransBlock d e k l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) :
    evalStack act (l₁ ++ l₂) X = evalStack act l₂ (evalStack act l₁ X) := by simp [evalStack_def]
/-- Under `NeuralNetwork.relu`, `HyperTransBlock.evalStack` agrees with
`NeuralNetwork.TransformerBlock.evalStack`. -/
@[simp, grind =] theorem evalStack_relu (blocks : List (HyperTransBlock d e k l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : evalStack NeuralNetwork.relu blocks X =
      NeuralNetwork.TransformerBlock.evalStack
        (blocks.map HyperTransBlock.toTransformerBlock) X := by
  induction blocks generalizing X <;> simp [evalStack_cons, eval_relu, *]
/-- Every finite `HyperTransBlock` stack is permutation-equivariant in token index `Fin m`. -/
theorem isPermEquivariant_evalStack (act : ℝ → ℝ) (blocks : List (HyperTransBlock d e k l))
    {m : ℕ} : Function.IsPermEquivariant (evalStack act blocks (m := m)) := by
  induction blocks with
  | nil => exact Function.isPermEquivariant_id
  | cons B rest ih => exact ih.comp (B.isPermEquivariant_eval act)
/-- Every finite `HyperTransBlock` stack is continuous whenever `act` is continuous. -/
theorem continuous_evalStack {act : ℝ → ℝ} (ha : Continuous act)
    (blocks : List (HyperTransBlock d e k l)) {m : ℕ} :
    Continuous (evalStack act blocks (m := m)) := by
  induction blocks with
  | nil => exact continuous_id
  | cons B rest ih => exact ih.comp (B.continuous_eval ha)
/-- Whenever `0 < m` and `act` is `ContDiff ℝ r`, `evalStack act blocks` is `ContDiff ℝ r`. -/
theorem contDiff_evalStack {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    (blocks : List (HyperTransBlock d e k l)) {m : ℕ} (hm : 0 < m) :
    ContDiff ℝ r (evalStack act blocks (m := m)) := by
  induction blocks with
  | nil => exact contDiff_id
  | cons B rest ih => exact ih.comp (B.contDiff_eval ha hm)
/-- With `gelu` activation and `0 < m`, `evalStack gelu blocks` is `ContDiff ℝ r`. -/
theorem contDiff_evalStack_gelu (blocks : List (HyperTransBlock d e k l)) {m : ℕ}
    (hm : 0 < m) {r : WithTop ℕ∞} : ContDiff ℝ r (evalStack gelu blocks (m := m)) :=
  contDiff_evalStack contDiff_gelu blocks hm

end Eval

end HyperTransBlock

/-- Full Hyper-Trans pipeline from Figure `\ref{fig:wo_join_input}`b and Appendix A.2
(`cas-sc-template.tex:1107-1127`). -/
@[ext] structure HyperTransPipeline (m d e k l n : ℕ) where
  /-- Coordinatewise linear embedding layers `Linear(1, d)` for each preference coordinate. -/
  embedIn : Fin m → NeuralNetwork.AffineLayer 1 d
  /-- Stack of Hyper-Trans self-attention and FFN residual blocks. -/
  blocks : List (HyperTransBlock d e k l)
  /-- Final linear output projection `Linear(d, n)`. -/
  outProj : NeuralNetwork.AffineLayer d n

namespace HyperTransPipeline

/-- Parameter-free token mean pooling `(∑ i, Z i j) / m` reducing `Fin m → Fin d → ℝ` to
`Fin d → ℝ` before `outProj`. -/
noncomputable def poolMean {m d : ℕ} (Z : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (∑ i : Fin m, Z i j) / m
/-- Function-level definitional equality for `HyperTransPipeline.poolMean`. -/
theorem poolMean_def (m d : ℕ) : (poolMean (m := m) (d := d)) =
    fun (Z : Fin m → Fin d → ℝ) (j : Fin d) ↦ (∑ i : Fin m, Z i j) / m := by rfl
/-- Coordinate evaluation formula for `HyperTransPipeline.poolMean`. -/
@[simp, grind =] theorem poolMean_apply {m d : ℕ} (Z : Fin m → Fin d → ℝ) (j : Fin d) :
    poolMean Z j = (∑ i : Fin m, Z i j) / m := by rfl
private lemma contDiff_poolMean (m d : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (poolMean (m := m) (d := d)) := by
  rw [poolMean_def]
  refine contDiff_pi.mpr fun j ↦ (ContDiff.sum fun i _ ↦ ?_).div_const (m : ℝ)
  exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp
    (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d → ℝ) i)

section
variable {m d e k l n : ℕ}
/-- Embed preference vector `r : Fin m → ℝ` into a `d`-dimensional sequence of `m` tokens. -/
def embed (P : HyperTransPipeline m d e k l n) (r : Fin m → ℝ) : Fin m → Fin d → ℝ :=
  fun i ↦ (P.embedIn i).eval (fun _ ↦ r i)
/-- Function-level definitional equality for `HyperTransPipeline.embed`. -/
theorem embed_def (P : HyperTransPipeline m d e k l n) :
    P.embed = fun r i ↦ (P.embedIn i).eval (fun _ ↦ r i) := by rfl
/-- Pointwise evaluation formula for `HyperTransPipeline.embed`. -/
@[simp, grind =] theorem embed_apply (P : HyperTransPipeline m d e k l n) (r : Fin m → ℝ)
    (i : Fin m) : P.embed r i = (P.embedIn i).eval (fun _ ↦ r i) := by rfl
/-- Evaluate a `HyperTransPipeline` with activation `act` on preference `r : Fin m → ℝ`. -/
noncomputable def eval (P : HyperTransPipeline m d e k l n) (act : ℝ → ℝ)
    (r : Fin m → ℝ) : Fin n → ℝ :=
  P.outProj.eval (poolMean (HyperTransBlock.evalStack act P.blocks (P.embed r)))
/-- Function-level definitional equality for `HyperTransPipeline.eval`. -/
theorem eval_def (P : HyperTransPipeline m d e k l n) (act : ℝ → ℝ) : P.eval act =
    fun r ↦ P.outProj.eval (poolMean (HyperTransBlock.evalStack act P.blocks (P.embed r))) := by
  rfl
/-- Pointwise evaluation formula for `HyperTransPipeline.eval`. -/
@[simp, grind =] theorem eval_apply (P : HyperTransPipeline m d e k l n) (act : ℝ → ℝ)
    (r : Fin m → ℝ) : P.eval act r =
      P.outProj.eval (poolMean (HyperTransBlock.evalStack act P.blocks (P.embed r))) := by rfl
private lemma contDiff_embed (P : HyperTransPipeline m d e k l n) {r : WithTop ℕ∞} :
    ContDiff ℝ r P.embed := by
  rw [embed_def]
  exact contDiff_pi.mpr fun i ↦ (P.embedIn i).contDiff_eval.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i)
/-- Every `HyperTransPipeline` defines a continuous map whenever `act` is continuous. -/
theorem continuous_eval (P : HyperTransPipeline m d e k l n) {act : ℝ → ℝ}
    (ha : Continuous act) : Continuous (P.eval act) := by
  rw [eval_def]
  exact P.outProj.continuous_eval.comp ((contDiff_poolMean m d (r := 0)).continuous.comp
    ((HyperTransBlock.continuous_evalStack ha P.blocks).comp
      (P.contDiff_embed (r := 0)).continuous))
/-- Whenever `0 < m` and `act` is `ContDiff ℝ r`, `P.eval act` is `ContDiff ℝ r`. -/
theorem contDiff_eval (P : HyperTransPipeline m d e k l n) {act : ℝ → ℝ}
    {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) (hm : 0 < m) : ContDiff ℝ r (P.eval act) := by
  rw [eval_def]
  exact P.outProj.contDiff_eval.comp ((contDiff_poolMean m d).comp
    ((HyperTransBlock.contDiff_evalStack ha P.blocks hm).comp P.contDiff_embed))
/-- With `gelu` activation and `0 < m`, `P.eval gelu` is `ContDiff ℝ r` (including `r = ⊤`). -/
theorem contDiff_eval_gelu (P : HyperTransPipeline m d e k l n) (hm : 0 < m)
    {r : WithTop ℕ∞} : ContDiff ℝ r (P.eval gelu) := P.contDiff_eval contDiff_gelu hm
/-- Exact parameter count of the `m` coordinatewise `Linear(1, d)` embedding layers:
`2 * m * d`. -/
theorem embedParamCount_eq (P : HyperTransPipeline m d e k l n) :
    ∑ i : Fin m, (P.embedIn i).paramCount = 2 * m * d := by
  simp [NeuralNetwork.AffineLayer.paramCount_eq]; ring
/-- Exact parameter count of the output projection `Linear(d, n)`: `(d + 1) * n`. -/
theorem outProjParamCount_eq (P : HyperTransPipeline m d e k l n) :
    P.outProj.paramCount = (d + 1) * n := by
  rw [NeuralNetwork.AffineLayer.paramCount_eq]; ring
end

end HyperTransPipeline

/-- Non-vacuity witness: there exists a nontrivial `HyperTransPipeline 2 2 2 1 4 1` with nonzero
attention/FFN weights whose `gelu` map is smooth (`ContDiff ℝ ⊤`), whose `relu` map is
nonconstant, and whose embedding and output parameter counts equal `8` and `3`. -/
theorem exists_nontrivial_hyperTransPipeline :
    ∃ P : HyperTransPipeline 2 2 2 1 4 1, P.blocks.length = 1 ∧
      (∑ i : Fin 2, (P.embedIn i).paramCount) = 8 ∧ P.outProj.paramCount = 3 ∧
      ContDiff ℝ ⊤ (P.eval gelu) ∧
      P.eval NeuralNetwork.relu ![0, 0] ≠ P.eval NeuralNetwork.relu ![1, 0] := by
  let B0 : NeuralNetwork.TransformerBlock 2 2 1 4 :=
    ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1,
      ⟨⟨Matrix.of fun _ _ ↦ 1, 0⟩, ⟨Matrix.of fun _ _ ↦ 1, 0⟩⟩⟩
  let P : HyperTransPipeline 2 2 2 1 4 1 :=
    ⟨fun _ ↦ ⟨Matrix.of fun _ _ ↦ 1, 0⟩, [⟨B0⟩], ⟨Matrix.of fun _ _ ↦ 1, 0⟩⟩
  refine ⟨P, rfl, P.embedParamCount_eq, P.outProjParamCount_eq, P.contDiff_eval_gelu zero_lt_two,
    fun heq ↦ ?_⟩
  have h0 := congr_fun heq 0
  have hstack : ∀ X : Fin 2 → Fin 2 → ℝ,
      HyperTransBlock.evalStack NeuralNetwork.relu P.blocks X = B0.eval X := fun X ↦ by
    dsimp [P]
    rw [HyperTransBlock.evalStack_cons, HyperTransBlock.evalStack_nil, HyperTransBlock.eval_relu]
  have hemb0 : P.embed ![0, 0] = 0 := by
    ext i j; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]
  have hz_attn : B0.attnSublayer (P.embed ![0, 0]) = 0 := by
    ext i r; simp [B0, Function.multiHeadAttention_apply, Function.selfAttention_apply, hemb0]
  have hz : P.eval NeuralNetwork.relu ![0, 0] 0 = 0 := by
    rw [HyperTransPipeline.eval_apply, hstack, NeuralNetwork.TransformerBlock.eval_def, hz_attn]
    simp [P, B0, Matrix.mulVec, dotProduct, NeuralNetwork.relu_zero]
  have hattn_ge : ∀ i r, P.embed ![1, 0] i r ≤ B0.attnSublayer (P.embed ![1, 0]) i r := by
    intro i r
    rw [NeuralNetwork.TransformerBlock.attnSublayer_apply, le_add_iff_nonneg_right,
      Function.multiHeadAttention_apply]
    refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (by norm_num)
    rw [Function.selfAttention_apply]
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (Function.attentionWeight_nonneg _ _ _ _ _ _)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (by norm_num))
    fin_cases j <;> simp [P, Matrix.mulVec, dotProduct]
  have hffn_nn : ∀ Y : Fin 2 → ℝ, ∀ r : Fin 2, 0 ≤ B0.ffn.eval NeuralNetwork.relu Y r :=
    fun Y r ↦ by simp [B0, Matrix.mulVec, dotProduct, NeuralNetwork.relu_nonneg]
  have hblk_nn : ∀ i r, 0 ≤ B0.eval (P.embed ![1, 0]) i r := fun i r ↦ by
    have hemb1 : 0 ≤ P.embed ![1, 0] i r := by
      fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]
    rw [NeuralNetwork.TransformerBlock.eval_apply]
    exact add_nonneg (hemb1.trans (hattn_ge i r)) (hffn_nn _ r)
  have hblk00 : 1 ≤ B0.eval (P.embed ![1, 0]) 0 0 := by
    have hemb10 : P.embed ![1, 0] 0 0 = 1 := by simp [P, Matrix.mulVec, dotProduct]
    rw [NeuralNetwork.TransformerBlock.eval_apply]
    linarith [hemb10, hattn_ge 0 0, hffn_nn (B0.attnSublayer (P.embed ![1, 0]) 0) 0]
  have hpos : 0 < P.eval NeuralNetwork.relu ![1, 0] 0 := by
    rw [HyperTransPipeline.eval_apply, hstack]
    simp only [P, NeuralNetwork.AffineLayer.eval_apply, HyperTransPipeline.poolMean_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero, one_mul,
      Fin.sum_univ_two, Fin.isValue, Nat.cast_ofNat]
    linarith [hblk00, hblk_nn 0 1, hblk_nn 1 0, hblk_nn 1 1]
  linarith [hz, hpos]

/-- **Transformer Sequence-to-Sequence Universal Approximation Theorem** (Yun et al., ICLR 2020;
`\label{theorem_trans}`, `cas-sc-template.tex:537-542`): continuous, permutation-equivariant,
compactly supported maps `(Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)` can be approximated in
`L^p` (`1 ≤ p`) within any `ε > 0` by a finite stack of `HyperTransBlock d 2 1 4` layers with
`NeuralNetwork.relu` activation.

Proved via `NeuralNetwork.exists_transformerStack_seqLpDist_lt` (derived from the constructive
theorem `NeuralNetwork.yun_transformer_universal_approx_lp`) under standard Lean axioms. -/
theorem hyperTrans_universal_approx_lp {d m : ℕ} {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)}
    (hcont : Continuous f) (hpe : Function.IsPermEquivariant f)
    (hsupp : HasCompactSupport f) :
    ∃ layers : List (HyperTransBlock d 2 1 4),
      HasCompactSupport (HyperTransBlock.evalStack NeuralNetwork.relu layers (m := m)) ∧
        NeuralNetwork.seqLpDist p
          (HyperTransBlock.evalStack NeuralNetwork.relu layers (m := m)) f < ε := by
  obtain ⟨blocks, hcs, hdist⟩ :=
    NeuralNetwork.exists_transformerStack_seqLpDist_lt hp hε hcont hpe hsupp
  have hmap :
      (blocks.map HyperTransBlock.mk).map HyperTransBlock.toTransformerBlock = blocks := by
    rw [List.map_map]; exact List.map_id'' (fun _ ↦ rfl) blocks
  have heq :
      HyperTransBlock.evalStack NeuralNetwork.relu (blocks.map HyperTransBlock.mk) (m := m) =
        NeuralNetwork.TransformerBlock.evalStack blocks (m := m) := by
    ext X i r; rw [HyperTransBlock.evalStack_relu, hmap]
  refine ⟨blocks.map HyperTransBlock.mk, ?_, ?_⟩ <;> rwa [heq]

end HyperTrans

/-! ### 3. Solution Constraint Layers -/

section ConstraintLayers

variable {n : ℕ}

/-- Non-negative decision-variable constraint layer via coordinatewise ReLU (`[0, ∞)^n`). -/
def reluConstraint (x : Fin n → ℝ) : Fin n → ℝ := NeuralNetwork.multidimAct NeuralNetwork.relu x
/-- Function-level definitional equality for `reluConstraint`. -/
theorem reluConstraint_def : (reluConstraint : (Fin n → ℝ) → Fin n → ℝ) =
    NeuralNetwork.multidimAct NeuralNetwork.relu := by rfl
/-- Coordinatewise evaluation formula for `reluConstraint`. -/
@[simp, grind =] theorem reluConstraint_apply (x : Fin n → ℝ) (i : Fin n) :
    reluConstraint x i = NeuralNetwork.relu (x i) := by rfl
/-- Every output coordinate of `reluConstraint` is nonnegative. -/
theorem reluConstraint_nonneg (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ reluConstraint x i := NeuralNetwork.relu_nonneg (x i)
/-- `reluConstraint` fixes already nonnegative vectors. -/
theorem reluConstraint_eq_self_of_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    reluConstraint x = x := by ext i; exact NeuralNetwork.relu_eq_self_of_nonneg (hx i)
/-- `reluConstraint` is globally continuous on `Fin n → ℝ`. -/
theorem continuous_reluConstraint : Continuous (reluConstraint (n := n)) :=
  NeuralNetwork.continuous_multidimAct NeuralNetwork.continuous_relu

/-- Unit-box constraint layer via coordinatewise logistic sigmoid (`(0, 1)^n`). -/
noncomputable def sigmoidConstraint (x : Fin n → ℝ) : Fin n → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid x
/-- Function-level definitional equality for `sigmoidConstraint`. -/
theorem sigmoidConstraint_def : (sigmoidConstraint : (Fin n → ℝ) → Fin n → ℝ) =
    NeuralNetwork.multidimAct Real.sigmoid := by rfl
/-- Coordinatewise evaluation formula for `sigmoidConstraint`. -/
@[simp, grind =] theorem sigmoidConstraint_apply (x : Fin n → ℝ) (i : Fin n) :
    sigmoidConstraint x i = Real.sigmoid (x i) := by rfl
/-- Every output coordinate of `sigmoidConstraint` lies in `Set.Ioo (0 : ℝ) 1`. -/
theorem sigmoidConstraint_mem_Ioo (x : Fin n → ℝ) (i : Fin n) :
    sigmoidConstraint x i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos (x i), Real.sigmoid_lt_one (x i)⟩
/-- Every output coordinate of `sigmoidConstraint` lies in `Set.Icc (0 : ℝ) 1`. -/
theorem sigmoidConstraint_mem_Icc (x : Fin n → ℝ) (i : Fin n) :
    sigmoidConstraint x i ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (sigmoidConstraint_mem_Ioo x i)
/-- `sigmoidConstraint` is `ContDiff ℝ r` for every regularity order `r : WithTop ℕ∞`. -/
theorem contDiff_sigmoidConstraint {r : WithTop ℕ∞} :
    ContDiff ℝ r (sigmoidConstraint (n := n)) :=
  NeuralNetwork.contDiff_multidimAct NeuralNetwork.contDiff_sigmoid'
/-- `sigmoidConstraint` is globally continuous on `Fin n → ℝ`. -/
theorem continuous_sigmoidConstraint : Continuous (sigmoidConstraint (n := n)) :=
  (contDiff_sigmoidConstraint (r := 0)).continuous

/-- Box-bounded sigmoid constraint layer mapping `ℝ^n` into `[a, b]` (or `(a, b)` when `a < b`)
via `x i ↦ a i + (b i - a i) * Real.sigmoid (x i)`. -/
noncomputable def boxSigmoidConstraint (a b x : Fin n → ℝ) (i : Fin n) : ℝ :=
  a i + (b i - a i) * Real.sigmoid (x i)
/-- Function-level definitional equality for `boxSigmoidConstraint`. -/
theorem boxSigmoidConstraint_def (a b : Fin n → ℝ) :
    boxSigmoidConstraint a b = fun x i ↦ a i + (b i - a i) * Real.sigmoid (x i) := by rfl
/-- Coordinatewise evaluation formula for `boxSigmoidConstraint`. -/
@[simp, grind =] theorem boxSigmoidConstraint_apply (a b x : Fin n → ℝ) (i : Fin n) :
    boxSigmoidConstraint a b x i = a i + (b i - a i) * Real.sigmoid (x i) := by rfl
/-- Whenever `a i ≤ b i`, `boxSigmoidConstraint a b x i ∈ Set.Icc (a i) (b i)`. -/
theorem boxSigmoidConstraint_mem_Icc {a b : Fin n → ℝ} (x : Fin n → ℝ) {i : Fin n}
    (hab : a i ≤ b i) : boxSigmoidConstraint a b x i ∈ Set.Icc (a i) (b i) := by
  have hs0 := Real.sigmoid_nonneg (x i); have hs1 := Real.sigmoid_le_one (x i)
  have hba : 0 ≤ b i - a i := sub_nonneg.mpr hab
  rw [boxSigmoidConstraint_apply, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩
/-- Whenever `a i < b i`, `boxSigmoidConstraint a b x i ∈ Set.Ioo (a i) (b i)`. -/
theorem boxSigmoidConstraint_mem_Ioo {a b : Fin n → ℝ} (x : Fin n → ℝ) {i : Fin n}
    (hab : a i < b i) : boxSigmoidConstraint a b x i ∈ Set.Ioo (a i) (b i) := by
  have hs0 := Real.sigmoid_pos (x i); have hs1 := Real.sigmoid_lt_one (x i)
  have hba : 0 < b i - a i := sub_pos.mpr hab
  rw [boxSigmoidConstraint_apply, Set.mem_Ioo]; exact ⟨by nlinarith, by nlinarith⟩
/-- `boxSigmoidConstraint a b` is `ContDiff ℝ r` for every regularity order `r : WithTop ℕ∞`. -/
theorem contDiff_boxSigmoidConstraint (a b : Fin n → ℝ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (boxSigmoidConstraint a b) := by
  rw [boxSigmoidConstraint_def]
  exact contDiff_pi.mpr fun i ↦ contDiff_const.add (contDiff_const.mul
    (NeuralNetwork.contDiff_sigmoid'.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)))
/-- `boxSigmoidConstraint a b` is globally continuous on `Fin n → ℝ`. -/
theorem continuous_boxSigmoidConstraint (a b : Fin n → ℝ) :
    Continuous (boxSigmoidConstraint a b) :=
  (contDiff_boxSigmoidConstraint a b (r := 0)).continuous

/-- Simplex constraint layer via `Finset.univ.softmax` (correcting the denominator index typo
`e^{x_r^i}` to `e^{x_r^j}` in `cas-sc-template.tex:567`). -/
noncomputable def softmaxConstraint (x : Fin n → ℝ) : Fin n → ℝ := Finset.univ.softmax x
/-- Function-level definitional equality for `softmaxConstraint`. -/
theorem softmaxConstraint_def :
    (softmaxConstraint : (Fin n → ℝ) → Fin n → ℝ) = fun x ↦ Finset.univ.softmax x := by rfl
/-- Coordinatewise evaluation formula for `softmaxConstraint`. -/
@[simp, grind =] theorem softmaxConstraint_apply (x : Fin n → ℝ) (i : Fin n) :
    softmaxConstraint x i = Finset.univ.softmax x i := by rfl
/-- Every output coordinate of `softmaxConstraint` is nonnegative. -/
theorem softmaxConstraint_nonneg (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ softmaxConstraint x i := Finset.univ.softmax_nonneg x i
/-- Whenever `0 < n`, every output coordinate of `softmaxConstraint` is strictly positive. -/
theorem softmaxConstraint_pos (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    0 < softmaxConstraint x i :=
  Finset.univ.softmax_pos (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x i
/-- Every output coordinate of `softmaxConstraint` is at most `1`. -/
theorem softmaxConstraint_le_one (x : Fin n → ℝ) (i : Fin n) :
    softmaxConstraint x i ≤ 1 := Finset.univ.softmax_le_one x (Finset.mem_univ i)
/-- Whenever `0 < n`, the output coordinates of `softmaxConstraint` sum to `1`. -/
theorem sum_softmaxConstraint_eq_one (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, softmaxConstraint x i = 1 :=
  Finset.sum_softmax (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) x
/-- Whenever `0 < n`, `softmaxConstraint x` is a canonical simplex weight on `Finset.univ`. -/
theorem isSimplexWeightOn_softmaxConstraint (hn : 0 < n) (x : Fin n → ℝ) :
    Finset.univ.IsSimplexWeightOn (softmaxConstraint x) :=
  ⟨fun i _ ↦ softmaxConstraint_nonneg x i, sum_softmaxConstraint_eq_one hn x⟩
/-- `softmaxConstraint` is `ContDiff ℝ r` for every `r : WithTop ℕ∞` and all `n : ℕ`. -/
theorem contDiff_softmaxConstraint {r : WithTop ℕ∞} :
    ContDiff ℝ r (softmaxConstraint (n := n)) := by
  cases n with
  | zero => exact contDiff_pi.mpr fun i ↦ i.elim0
  | succ k =>
    refine contDiff_pi.mpr fun i ↦ ?_
    have heq : (fun x : Fin (k + 1) → ℝ ↦ softmaxConstraint x i) =
        fun x ↦ Real.exp (x i) / ∑ j : Fin (k + 1), Real.exp (x j) := by
      ext x; rw [softmaxConstraint_apply, Finset.softmax_apply]
    rw [heq]
    have hc : ∀ j : Fin (k + 1), ContDiff ℝ r (fun x : Fin (k + 1) → ℝ ↦ Real.exp (x j)) :=
      fun j ↦ (Real.contDiff_exp (n := r)).comp (contDiff_apply ℝ (fun _ : Fin (k + 1) ↦ ℝ) j)
    exact (hc i).div (ContDiff.sum fun j _ ↦ hc j) fun x ↦
      (Finset.sum_exp_pos (Finset.univ_nonempty (α := Fin (k + 1))) x).ne'
/-- `softmaxConstraint` is globally continuous on `Fin n → ℝ`. -/
theorem continuous_softmaxConstraint : Continuous (softmaxConstraint (n := n)) :=
  (contDiff_softmaxConstraint (r := 0)).continuous

end ConstraintLayers

/-! ### 4. Appendix A.1/A.2 Parameter Counts, Table 1 Verification, and Discrepancy Analysis -/

section AppendixA

/-- Six-layer `d`-width hidden core of Hyper-MLP (`[d, d, d, d, d, d, d]`). -/
def hyperMlpCore (d : ℕ) (W : Fin 6 → Matrix (Fin d) (Fin d) ℝ := 0)
    (b : Fin 6 → Fin d → ℝ := 0) : NeuralNetwork.ANN :=
  ⟨d, d, .cons ⟨W 0, b 0⟩ (.cons ⟨W 1, b 1⟩ (.cons ⟨W 2, b 2⟩
    (.cons ⟨W 3, b 3⟩ (.cons ⟨W 4, b 4⟩ (.single ⟨W 5, b 5⟩)))))⟩

section
variable (d : ℕ) (W : Fin 6 → Matrix (Fin d) (Fin d) ℝ) (b : Fin 6 → Fin d → ℝ)
/-- Definitional equality for `hyperMlpCore`. -/
theorem hyperMlpCore_def : hyperMlpCore d W b = ⟨d, d, .cons ⟨W 0, b 0⟩ (.cons ⟨W 1, b 1⟩
    (.cons ⟨W 2, b 2⟩ (.cons ⟨W 3, b 3⟩ (.cons ⟨W 4, b 4⟩ (.single ⟨W 5, b 5⟩)))))⟩ := by rfl
/-- Exact dimension tuple `[d, d, d, d, d, d, d]` of `hyperMlpCore d W b`. -/
@[simp, grind =] theorem dims_hyperMlpCore :
    (hyperMlpCore d W b).dims = [d, d, d, d, d, d, d] := by rfl
/-- Exact layer count `6` of `hyperMlpCore d W b`. -/
@[simp, grind =] theorem length_hyperMlpCore : (hyperMlpCore d W b).length = 6 := by rfl
/-- Exact parameter count `6 * d ^ 2 + 6 * d` of `hyperMlpCore d W b` (Appendix A.1). -/
@[simp, grind =] theorem paramCount_hyperMlpCore :
    (hyperMlpCore d W b).paramCount = 6 * d ^ 2 + 6 * d := by
  simp only [hyperMlpCore, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]; ring
end

/-- Full eight-layer Hyper-MLP pipeline `[m, d, d, d, d, d, d, d, n]` (Appendix A.2,
`cas-sc-template.tex:1094-1105`). -/
def hyperMlpPipeline (m d n : ℕ) (L_in : NeuralNetwork.AffineLayer m d := ⟨0, 0⟩)
    (W : Fin 6 → Matrix (Fin d) (Fin d) ℝ := 0) (b : Fin 6 → Fin d → ℝ := 0)
    (L_out : NeuralNetwork.AffineLayer d n := ⟨0, 0⟩) : NeuralNetwork.ANN :=
  ⟨m, n, .cons L_in (.cons ⟨W 0, b 0⟩ (.cons ⟨W 1, b 1⟩ (.cons ⟨W 2, b 2⟩
    (.cons ⟨W 3, b 3⟩ (.cons ⟨W 4, b 4⟩ (.cons ⟨W 5, b 5⟩ (.single L_out)))))))⟩

section
variable (m d n : ℕ) (L_in : NeuralNetwork.AffineLayer m d)
  (W : Fin 6 → Matrix (Fin d) (Fin d) ℝ) (b : Fin 6 → Fin d → ℝ)
  (L_out : NeuralNetwork.AffineLayer d n)
/-- Definitional equality for `hyperMlpPipeline`. -/
theorem hyperMlpPipeline_def : hyperMlpPipeline m d n L_in W b L_out =
    ⟨m, n, .cons L_in (.cons ⟨W 0, b 0⟩ (.cons ⟨W 1, b 1⟩ (.cons ⟨W 2, b 2⟩
      (.cons ⟨W 3, b 3⟩ (.cons ⟨W 4, b 4⟩ (.cons ⟨W 5, b 5⟩ (.single L_out)))))))⟩ := by rfl
/-- Exact input dimension `m` of `hyperMlpPipeline`. -/
@[simp, grind =] theorem inDim_hyperMlpPipeline :
    (hyperMlpPipeline m d n L_in W b L_out).inDim = m := by rfl
/-- Exact output dimension `n` of `hyperMlpPipeline`. -/
@[simp, grind =] theorem outDim_hyperMlpPipeline :
    (hyperMlpPipeline m d n L_in W b L_out).outDim = n := by rfl
/-- Exact dimension tuple `[m, d, d, d, d, d, d, d, n]` of `hyperMlpPipeline`. -/
@[simp, grind =] theorem dims_hyperMlpPipeline :
    (hyperMlpPipeline m d n L_in W b L_out).dims = [m, d, d, d, d, d, d, d, n] := by rfl
/-- Exact layer count `8` of `hyperMlpPipeline`. -/
@[simp, grind =] theorem length_hyperMlpPipeline :
    (hyperMlpPipeline m d n L_in W b L_out).length = 8 := by rfl
/-- Positive-dimension characterization of `hyperMlpPipeline`. -/
theorem hasPosDims_hyperMlpPipeline_iff :
    (hyperMlpPipeline m d n L_in W b L_out).HasPosDims ↔ 0 < m ∧ 0 < d ∧ 0 < n := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_hyperMlpPipeline]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; tauto
/-- Exact parameter count `6 * d ^ 2 + 6 * d + (m + 1) * d + (d + 1) * n` of
`hyperMlpPipeline` (Appendix A.1, `cas-sc-template.tex:1037`). -/
@[simp, grind =] theorem paramCount_hyperMlpPipeline :
    (hyperMlpPipeline m d n L_in W b L_out).paramCount =
      6 * d ^ 2 + 6 * d + (m + 1) * d + (d + 1) * n := by
  simp only [hyperMlpPipeline, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, NeuralNetwork.ANNChain.paramCount_single]; ring
end

/-- Appendix A.1 / Table 1 Hyper-Trans parameter count `6d^2 + 6d + 2md + (d + 1)n`. -/
def hyperTransTableFormula (m d n : ℕ) : ℕ := 6 * d ^ 2 + 6 * d + 2 * m * d + (d + 1) * n
/-- Definitional equality for `hyperTransTableFormula`. -/
theorem hyperTransTableFormula_def (m d n : ℕ) :
    hyperTransTableFormula m d n = 6 * d ^ 2 + 6 * d + 2 * m * d + (d + 1) * n := by rfl
/-- Evaluation formula for `hyperTransTableFormula`. -/
@[simp, grind =] theorem hyperTransTableFormula_apply (m d n : ℕ) :
    hyperTransTableFormula m d n = 6 * d ^ 2 + 6 * d + 2 * m * d + (d + 1) * n := by rfl

/-- Parameter formula `4d^2 + 4d + 2md + (d + 1)n` from Appendix A.1 prose claim `4d^2 + 4d`. -/
def hyperTransStatedFormula (m d n : ℕ) : ℕ := 4 * d ^ 2 + 4 * d + 2 * m * d + (d + 1) * n
/-- Definitional equality for `hyperTransStatedFormula`. -/
theorem hyperTransStatedFormula_def (m d n : ℕ) :
    hyperTransStatedFormula m d n = 4 * d ^ 2 + 4 * d + 2 * m * d + (d + 1) * n := by rfl
/-- Evaluation formula for `hyperTransStatedFormula`. -/
@[simp, grind =] theorem hyperTransStatedFormula_apply (m d n : ℕ) :
    hyperTransStatedFormula m d n = 4 * d ^ 2 + 4 * d + 2 * m * d + (d + 1) * n := by rfl

/-- Exact parameter-count gap `hyperTransTableFormula - hyperMlpPipeline.paramCount = (m - 1) * d`
for `1 ≤ m` (`cas-sc-template.tex:1039`). -/
theorem hyperTransTableFormula_sub_hyperMlpPipeline {m d n : ℕ} (hm : 1 ≤ m)
    (L_in : NeuralNetwork.AffineLayer m d) (W : Fin 6 → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin 6 → Fin d → ℝ) (L_out : NeuralNetwork.AffineLayer d n) :
    hyperTransTableFormula m d n - (hyperMlpPipeline m d n L_in W b L_out).paramCount =
      (m - 1) * d := by
  rw [hyperTransTableFormula_apply, paramCount_hyperMlpPipeline]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp only [Nat.add_sub_cancel]; ring_nf; omega

/-- For `1 ≤ m`, `(hyperMlpPipeline m d n L_in W b L_out).paramCount ≤ hyperTransTableFormula`. -/
theorem hyperMlpPipeline_paramCount_le_hyperTransTableFormula {m d n : ℕ} (hm : 1 ≤ m)
    (L_in : NeuralNetwork.AffineLayer m d) (W : Fin 6 → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin 6 → Fin d → ℝ) (L_out : NeuralNetwork.AffineLayer d n) :
    (hyperMlpPipeline m d n L_in W b L_out).paramCount ≤ hyperTransTableFormula m d n := by
  rw [paramCount_hyperMlpPipeline, hyperTransTableFormula_apply]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; ring_nf; omega

/-- Exact gap `2 * d ^ 2 + 2 * d` between `hyperTransTableFormula` and
`hyperTransStatedFormula`. -/
theorem hyperTransTableFormula_sub_hyperTransStatedFormula (m d n : ℕ) :
    hyperTransTableFormula m d n - hyperTransStatedFormula m d n = 2 * d ^ 2 + 2 * d := by
  rw [hyperTransTableFormula_apply, hyperTransStatedFormula_apply]; ring_nf; omega

/-- Internal Appendix A.1 discrepancy: for `0 < d`, `hyperTransStatedFormula` strictly differs
from `hyperTransTableFormula` (used by Table 1). -/
theorem hyperTransStatedFormula_ne_hyperTransTableFormula {m d n : ℕ} (hd : 0 < d) :
    hyperTransStatedFormula m d n ≠ hyperTransTableFormula m d n := by
  rw [hyperTransStatedFormula_apply, hyperTransTableFormula_apply]; nlinarith

/-- Exact Table 1 (`wo_join_input`, `cas-sc-template.tex:917-942`) parameter-count checks for
`CVX1`, `CVX2`, `CVX3`, `ZDT1`, `ZDT2`, `ZDT3`, `DTLZ2`, and `DTLZ7`. -/
theorem table1_paramCounts_verify :
    ((hyperMlpPipeline 2 30 1).paramCount = 5701 ∧ hyperTransTableFormula 2 30 1 = 5731) ∧
    ((hyperMlpPipeline 2 30 2).paramCount = 5732 ∧ hyperTransTableFormula 2 30 2 = 5762) ∧
    ((hyperMlpPipeline 3 30 3).paramCount = 5793 ∧ hyperTransTableFormula 3 30 3 = 5853) ∧
    ((hyperMlpPipeline 2 30 30).paramCount = 6600 ∧ hyperTransTableFormula 2 30 30 = 6630) ∧
    ((hyperMlpPipeline 2 20 30).paramCount = 3210 ∧ hyperTransTableFormula 2 20 30 = 3230) ∧
    ((hyperMlpPipeline 3 20 10).paramCount = 2810 ∧ hyperTransTableFormula 3 20 10 = 2850) ∧
    ((hyperMlpPipeline 3 30 10).paramCount = 6010 ∧ hyperTransTableFormula 3 30 10 = 6070) ∧
    hyperTransStatedFormula 2 30 1 = 3871 := by
  norm_num [paramCount_hyperMlpPipeline, hyperTransTableFormula_apply,
    hyperTransStatedFormula_apply]

end AppendixA

end Papers.arxiv_2402_05955
