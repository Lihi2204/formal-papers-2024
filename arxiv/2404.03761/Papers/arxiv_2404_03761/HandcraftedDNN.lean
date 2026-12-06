module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03761.OrthogonalPoly
public import Papers.arxiv_2404_03761.TanhEmulation
public import Papers.arxiv_2404_03761.WeightedCSCore

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Handcrafted Tanh DNN Class, Regularizer Norm Equivalence, LASSO Equivalence, and Pruning

Formalizes the handcrafted polynomial-emulating tanh DNN architecture, invertible output-layer
weight extraction, regularized training equivalence with Hilbert-valued weighted square-root
LASSO, sampling-matrix perturbation bounds, and post-training top-`s` pruning from Sections 6.5,
8.1–8.3, and 9.4 of Adcock, Brugiapaglia, Dexter, and Moraga (`arXiv:2404.03761v1`), under
standard Lean axioms.

## Source correspondence
`adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
* Section 6.5 (`\label{rem:postprocess-sparse}`): `topSupport`, `hilbertL2Norm_sub_topSupport_le`,
  `hilbertL2Norm_pruneVec_topSupport_sub_le`.
* Sections 8.1–8.3 (`\label{f-app-dnn}`, `\label{thm:main-res-dnn}`, `\label{trainingprob1}`,
  `\label{ss:pract-exist-steps}`, `\label{zZrelation}`): `vecTanhIdANN`, `extractOutputWeights`,
  `handcraftedFeatureDNN`, `handcraftedDNNClass`, `dnnApproxFunc`, `dnnSamplingMatrix`,
  `dnnRegularizer`, `exists_norm_equiv_dnnRegularizer`, `dnnTrainingObj`, `IsDNNGammaMinimizer`,
  `dnnTrainingObj_handcrafted_eq_weightedSqrtLassoObj`,
  `isDNNGammaMinimizer_tanhLinearReadout_iff`.
* Section 9.4: `prunedIndexSet`, `prunedOutputWeights`, `prunedHandcraftedDNN`,
  `dnnWidth_prunedHandcraftedDNN_le_mul_sq`,
  `l2BochnerNorm_legendreSum_pruneVec_sub_prunedHandcraftedDNN_le`.
-/

public section
namespace Papers.arxiv_2404_03761
open NeuralNetwork
open scoped BigOperators Matrix

/-! ### 1. Coordinatewise `vecTanhIdANN`, Feature Network, and Invertible Readout Extraction -/

/-- Coordinatewise 1-hidden-layer tanh approximate-identity network with output weights `h⁻¹`. -/
noncomputable def vecTanhIdANN (N : ℕ) (h : Fin N → ℝ) : ANN :=
  ANN.mk N N (ANNChain.cons ⟨Matrix.diagonal h, 0⟩
    (ANNChain.single ⟨Matrix.diagonal (fun j ↦ (h j)⁻¹), 0⟩))
theorem vecTanhIdANN_def (N : ℕ) (h : Fin N → ℝ) : vecTanhIdANN N h =
    ANN.mk N N (ANNChain.cons ⟨Matrix.diagonal h, 0⟩
      (ANNChain.single ⟨Matrix.diagonal (fun j ↦ (h j)⁻¹), 0⟩)) := by rfl
@[simp, grind =] theorem inDim_vecTanhIdANN (N : ℕ) (h : Fin N → ℝ) :
    (vecTanhIdANN N h).inDim = N := by rfl
@[simp, grind =] theorem outDim_vecTanhIdANN (N : ℕ) (h : Fin N → ℝ) :
    (vecTanhIdANN N h).outDim = N := by rfl
@[simp, grind =] theorem length_vecTanhIdANN (N : ℕ) (h : Fin N → ℝ) :
    (vecTanhIdANN N h).length = 2 := by rfl
@[simp, grind =] theorem dnnWidth_vecTanhIdANN (N : ℕ) (h : Fin N → ℝ) :
    dnnWidth (vecTanhIdANN N h) = N := dnnWidth_cons_single _ _
@[simp, grind =] theorem dnnDepth_vecTanhIdANN (N : ℕ) (h : Fin N → ℝ) :
    dnnDepth (vecTanhIdANN N h) = 0 := by
  rw [dnnDepth_def, ANN.hiddenLength_def, length_vecTanhIdANN]
theorem realizeAt_vecTanhIdANN (N : ℕ) (h : Fin N → ℝ) (v : Fin N → ℝ) (j : Fin N) :
    (vecTanhIdANN N h).realizeAt Real.tanh (inDim_vecTanhIdANN N h) (outDim_vecTanhIdANN N h)
      v j = (h j)⁻¹ * Real.tanh (h j * v j) := by
  change (ANNChain.cons ⟨Matrix.diagonal h, 0⟩
    (ANNChain.single ⟨Matrix.diagonal (fun i ↦ (h i)⁻¹), 0⟩)).realize Real.tanh v j = _
  simp [ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
    Matrix.mulVec_diagonal, multidimAct_apply]
theorem abs_realizeAt_vecTanhIdANN_sub_le {N : ℕ} {M : Fin N → ℝ} {η : ℝ} (j : Fin N)
    (hMj : 0 < M j) (hη : 0 < η) {v : Fin N → ℝ} (hv : |v j| ≤ M j) :
    let h : Fin N → ℝ := fun i ↦ Real.sqrt (η / (M i) ^ 3)
    |(vecTanhIdANN N h).realizeAt Real.tanh (inDim_vecTanhIdANN N h) (outDim_vecTanhIdANN N h)
        v j - v j| ≤ η := by
  intro h; have hj : 0 < h j := Real.sqrt_pos.mpr (by positivity)
  rw [realizeAt_vecTanhIdANN, show (h j)⁻¹ * Real.tanh (h j * v j) - v j =
      (h j)⁻¹ * (Real.tanh (h j * v j) - h j * v j) by field_simp [hj.ne'],
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hj.le)]
  calc (h j)⁻¹ * |Real.tanh (h j * v j) - h j * v j|
      ≤ (h j)⁻¹ * |h j * v j| ^ 3 :=
        mul_le_mul_of_nonneg_left (abs_tanh_sub_self_le _) (inv_nonneg.mpr hj.le)
    _ = (h j) ^ 2 * |v j| ^ 3 := by rw [abs_mul, abs_of_pos hj, mul_pow]; field_simp [hj.ne']
    _ ≤ (h j) ^ 2 * (M j) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv 3) (sq_nonneg _)
    _ = η := by rw [Real.sq_sqrt (by positivity)]; field_simp [hMj.ne']

/-- Final affine layer weight matrix of an `ANNChain`, bundled with its penultimate dimension. -/
def lastLayerWeight {m n : ℕ} : ANNChain m n → Σ r : ℕ, Matrix (Fin n) (Fin r) ℝ
  | ANNChain.single L => ⟨m, L.weight⟩
  | ANNChain.cons _ tail => lastLayerWeight tail
@[simp, grind =] theorem lastLayerWeight_single {m n : ℕ} (L : AffineLayer m n) :
    lastLayerWeight (ANNChain.single L) = ⟨m, L.weight⟩ := by rfl
@[simp, grind =] theorem lastLayerWeight_cons {m k n : ℕ} (head : AffineLayer m k)
    (tail : ANNChain k n) : lastLayerWeight (ANNChain.cons head tail) = lastLayerWeight tail := by
  rfl
theorem lastLayerWeight_single_comp {m k n : ℕ} (L₀ : AffineLayer k n) (c : ANNChain m k) :
    lastLayerWeight ((ANNChain.single L₀).comp c) =
      ⟨(lastLayerWeight c).1, L₀.weight * (lastLayerWeight c).2⟩ := by
  induction c with | single _ => rfl | cons _ _ ih => exact ih L₀
theorem lastLayerWeight_cons_comp {m k r n : ℕ} (head₁ : AffineLayer k r)
    (tail₁ : ANNChain r n) (c₂ : ANNChain m k) :
    lastLayerWeight ((ANNChain.cons head₁ tail₁).comp c₂) = lastLayerWeight tail₁ := by
  induction c₂ with | single _ => rfl | cons _ _ ih => exact ih head₁

private def extractMatAux (N K : ℕ) :
    ∀ {n : ℕ}, (Σ r : ℕ, Matrix (Fin n) (Fin r) ℝ) → Matrix (Fin K) (Fin N) ℝ
  | n, ⟨r, W⟩ => if hn : n = K then
      if hr : r = N then Matrix.of fun i j ↦ W (i.cast hn.symm) (j.cast hr.symm) else 0 else 0
private lemma extractMatAux_eq {N K : ℕ} (p : Σ r : ℕ, Matrix (Fin K) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin N) ℝ) (hp : p = ⟨N, W⟩) : extractMatAux N K p = W := by
  subst hp; ext i j; simp [extractMatAux]
/-- Left-inverse extractor recovering `Z ∈ ℝ^{N × K}` from `tanhLinearReadout Φ_feat hout Z`. -/
def extractOutputWeights (N K : ℕ) (h : Fin N → ℝ) (Φ : ANN) : Matrix (Fin N) (Fin K) ℝ :=
  (extractMatAux N K (lastLayerWeight Φ.chain) * Matrix.diagonal h).transpose

/-- Positive diagonal scaling factors `h_j = √((δ / 2) / M_j^3)` for `handcraftedFeatureDNN`. -/
noncomputable def handcraftedScale (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ) (δ : ℝ)
    (j : Fin Λ.card) : ℝ := Real.sqrt ((δ / 2) / (legendreWeight (e j).1 + δ / 2 + 1) ^ 3)
theorem handcraftedScale_def (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ) (δ : ℝ) :
    handcraftedScale Λ e δ =
      fun j ↦ Real.sqrt ((δ / 2) / (legendreWeight (e j).1 + δ / 2 + 1) ^ 3) := by rfl
@[simp, grind =] theorem handcraftedScale_apply (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ)
    (δ : ℝ) (j : Fin Λ.card) : handcraftedScale Λ e δ j =
      Real.sqrt ((δ / 2) / (legendreWeight (e j).1 + δ / 2 + 1) ^ 3) := by rfl
theorem handcraftedScale_pos (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ) {δ : ℝ} (hδ : 0 < δ)
    (j : Fin Λ.card) : 0 < handcraftedScale Λ e δ j :=
  Real.sqrt_pos.mpr (div_pos (half_pos hδ)
    (pow_pos (by linarith [one_le_legendreWeight (e j).1]) 3))

section FeatureAPI
variable (Λ : Finset (ℕ →₀ ℕ)) (Θ : Finset ℕ) (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ)
  (e : Fin Λ.card ≃ Λ) {δ : ℝ} (hδ : 0 < δ)

private noncomputable abbrev baseEmulDNN : ANN :=
  (exists_tanh_dnn_emulate_legendre Λ Θ hsupp e (half_pos hδ)).choose
private lemma inDim_baseEmulDNN : (baseEmulDNN Λ Θ hsupp e hδ).inDim = Θ.card :=
  (exists_tanh_dnn_emulate_legendre Λ Θ hsupp e (half_pos hδ)).choose_spec.choose
private lemma outDim_baseEmulDNN : (baseEmulDNN Λ Θ hsupp e hδ).outDim = Λ.card :=
  (exists_tanh_dnn_emulate_legendre Λ Θ hsupp e (half_pos hδ)).choose_spec.choose_spec.choose

/-- Handcrafted tanh feature network `Φ_{Λ, δ} : ℝ^{|Θ|} → ℝ^{|Λ|}` emulating `(Ψ_{e(j)})`. -/
noncomputable def handcraftedFeatureDNN : ANN :=
  (vecTanhIdANN Λ.card (handcraftedScale Λ e δ)).comp (baseEmulDNN Λ Θ hsupp e hδ)
    ((inDim_vecTanhIdANN _ _).trans (outDim_baseEmulDNN Λ Θ hsupp e hδ).symm)
@[simp, grind =] theorem inDim_handcraftedFeatureDNN :
    (handcraftedFeatureDNN Λ Θ hsupp e hδ).inDim = Θ.card := inDim_baseEmulDNN Λ Θ hsupp e hδ
@[simp, grind =] theorem outDim_handcraftedFeatureDNN :
    (handcraftedFeatureDNN Λ Θ hsupp e hδ).outDim = Λ.card := by rfl
/-- Handcrafted tanh network `Z^⊤ Φ_{Λ, δ}` with frozen feature layers and linear readout `Z`. -/
noncomputable abbrev handcraftedDNN {K : ℕ} (Z : Matrix (Fin Λ.card) (Fin K) ℝ) : ANN :=
  tanhLinearReadout (handcraftedFeatureDNN Λ Θ hsupp e hδ)
    (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ) Z

@[simp] theorem extractOutputWeights_handcrafted {K : ℕ} (Z : Matrix (Fin Λ.card) (Fin K) ℝ) :
    extractOutputWeights Λ.card K (handcraftedScale Λ e δ)
      (handcraftedDNN Λ Θ hsupp e hδ Z) = Z := by
  let h := handcraftedScale Λ e δ
  have hdiag : Matrix.diagonal (fun j : Fin Λ.card ↦ (h j)⁻¹) * Matrix.diagonal h = 1 := by
    rw [Matrix.diagonal_mul_diagonal, show (fun j : Fin Λ.card ↦ (h j)⁻¹ * h j) = fun _ ↦ (1 : ℝ)
      from funext fun j ↦ inv_mul_cancel₀ (handcraftedScale_pos Λ e hδ j).ne',
      Matrix.diagonal_one]
  have hlast : lastLayerWeight (handcraftedDNN Λ Θ hsupp e hδ Z).chain =
      ⟨Λ.card, Z.transpose * Matrix.diagonal (fun j ↦ (h j)⁻¹)⟩ := by
    set Φ₀ : ANN := baseEmulDNN Λ Θ hsupp e hδ
    have hout₀ : Φ₀.outDim = Λ.card := outDim_baseEmulDNN Λ Θ hsupp e hδ
    change lastLayerWeight (tanhLinearReadout
      ((vecTanhIdANN Λ.card h).comp Φ₀ ((inDim_vecTanhIdANN _ _).trans hout₀.symm))
      rfl Z).chain = _
    rcases Φ₀ with ⟨m₀, n₀, c₀⟩; dsimp only at hout₀; subst hout₀
    change lastLayerWeight ((ANNChain.single ⟨Z.transpose, 0⟩).comp
      ((ANNChain.cons ⟨Matrix.diagonal h, 0⟩
        (ANNChain.single ⟨Matrix.diagonal (fun j ↦ (h j)⁻¹), 0⟩)).comp c₀)) = _
    rw [lastLayerWeight_single_comp, lastLayerWeight_cons_comp]; rfl
  exact (congrArg (fun M ↦ (M * Matrix.diagonal h).transpose)
    (extractMatAux_eq (K := K) _ _ hlast)).trans
    (by rw [Matrix.mul_assoc, hdiag, Matrix.mul_one, Matrix.transpose_transpose])

theorem tanhLinearReadout_handcraftedFeatureDNN_injective (K : ℕ) :
    Function.Injective (handcraftedDNN Λ Θ hsupp e hδ (K := K)) :=
  Function.LeftInverse.injective (extractOutputWeights_handcrafted Λ Θ hsupp e hδ)

theorem abs_legendreMultiCube_sub_handcraftedFeatureDNN_le (j : Fin Λ.card) (y : UnitCubeInf) :
    |legendreMultiCube (e j).1 y - (handcraftedFeatureDNN Λ Θ hsupp e hδ).realizeAt Real.tanh
      (inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ) (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
      (variableRestriction Θ (unitCubeToReal y)) j| ≤ δ := by
  let yR := unitCubeToReal y; have hy : ∀ i, yR i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ (y i).2
  set h := handcraftedScale Λ e δ
  set v := (baseEmulDNN Λ Θ hsupp e hδ).realizeAt Real.tanh (inDim_baseEmulDNN Λ Θ hsupp e hδ)
    (outDim_baseEmulDNN Λ Θ hsupp e hδ) (variableRestriction Θ yR)
  have hcomp := congrFun (ANN.realizeAt_comp (vecTanhIdANN Λ.card h) _
    ((inDim_vecTanhIdANN _ _).trans (outDim_baseEmulDNN Λ Θ hsupp e hδ).symm) Real.tanh
    (inDim_baseEmulDNN Λ Θ hsupp e hδ) (outDim_baseEmulDNN Λ Θ hsupp e hδ)
    (inDim_vecTanhIdANN Λ.card h) (outDim_vecTanhIdANN Λ.card h) (variableRestriction Θ yR)) j
  have herr₀ : |legendreMulti (e j).1 yR - v j| ≤ δ / 2 :=
    (exists_tanh_dnn_emulate_legendre Λ Θ hsupp e
      (half_pos hδ)).choose_spec.choose_spec.choose_spec.1 j yR hy
  have hψ : |legendreMulti (e j).1 yR| ≤ legendreWeight (e j).1 := by
    rw [legendreWeight_def]; exact abs_legendreMulti_le (e j).1 hy
  have hv : |v j| ≤ legendreWeight (e j).1 + δ / 2 + 1 := by
    have := abs_sub_abs_le_abs_sub (v j) (legendreMulti (e j).1 yR)
    rw [abs_sub_comm] at herr₀; linarith
  have herr₁ : |(vecTanhIdANN Λ.card h).realizeAt Real.tanh (inDim_vecTanhIdANN Λ.card h)
      (outDim_vecTanhIdANN Λ.card h) v j - v j| ≤ δ / 2 :=
    abs_realizeAt_vecTanhIdANN_sub_le (M := fun i ↦ legendreWeight (e i).1 + δ / 2 + 1) j
      (by linarith [one_le_legendreWeight (e j).1]) (half_pos hδ) hv
  change |legendreMulti (e j).1 yR - _| ≤ δ
  rw [show (handcraftedFeatureDNN Λ Θ hsupp e hδ).realizeAt Real.tanh
    (inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ) (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
    (variableRestriction Θ yR) j = _ from hcomp]
  rw [abs_sub_comm] at herr₁
  linarith [abs_sub_le (legendreMulti (e j).1 yR) (v j) ((vecTanhIdANN Λ.card h).realizeAt
    Real.tanh (inDim_vecTanhIdANN Λ.card h) (outDim_vecTanhIdANN Λ.card h) v j)]

theorem dnnWidth_handcraftedFeatureDNN_le : dnnWidth (handcraftedFeatureDNN Λ Θ hsupp e hδ) ≤
    4 * Λ.card * max 1 (Λ.sup multiIndexL1Norm) := by
  have hw₀ : (dnnWidth (baseEmulDNN Λ Θ hsupp e hδ) : ℝ) ≤
      4 * (Λ.card : ℝ) * ((Λ.sup multiIndexL1Norm : ℕ) : ℝ) :=
    (exists_tanh_dnn_emulate_legendre Λ Θ hsupp e
      (half_pos hδ)).choose_spec.choose_spec.choose_spec.2.1
  have hmax : dnnWidth (handcraftedFeatureDNN Λ Θ hsupp e hδ) ≤
      max Λ.card (4 * Λ.card * Λ.sup multiIndexL1Norm) := by
    change dnnWidth ((vecTanhIdANN Λ.card _).comp (baseEmulDNN Λ Θ hsupp e hδ) _) ≤ _
    rw [dnnWidth_comp, dnnWidth_vecTanhIdANN]; exact max_le_max_left _ (by exact_mod_cast hw₀)
  refine hmax.trans (max_le ?_ (Nat.mul_le_mul_left _ (le_max_right _ _)))
  calc Λ.card = 1 * Λ.card * 1 := by ring
    _ ≤ 4 * Λ.card * max 1 (Λ.sup multiIndexL1Norm) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (le_max_left _ _)

theorem dnnDepth_handcraftedFeatureDNN_le :
    (dnnDepth (handcraftedFeatureDNN Λ Θ hsupp e hδ) : ℝ) ≤
      2 * Real.logb 2 ((Λ.sup multiIndexL1Norm : ℕ) : ℝ) + 1 := by
  have hd : dnnDepth (handcraftedFeatureDNN Λ Θ hsupp e hδ) ≤
      dnnDepth (baseEmulDNN Λ Θ hsupp e hδ) + 1 := by
    change dnnDepth ((vecTanhIdANN Λ.card _).comp (baseEmulDNN Λ Θ hsupp e hδ) _) ≤ _
    rw [dnnDepth_def, dnnDepth_def, ANN.hiddenLength_comp,
      show (vecTanhIdANN Λ.card (handcraftedScale Λ e δ)).hiddenLength = 1 by
        rw [ANN.hiddenLength_def, length_vecTanhIdANN]]; omega
  have hdr : (dnnDepth (handcraftedFeatureDNN Λ Θ hsupp e hδ) : ℝ) ≤
      (dnnDepth (baseEmulDNN Λ Θ hsupp e hδ) : ℝ) + 1 := by exact_mod_cast hd
  have hd₀ : (dnnDepth (baseEmulDNN Λ Θ hsupp e hδ) : ℝ) ≤
      2 * Real.logb 2 ((Λ.sup multiIndexL1Norm : ℕ) : ℝ) :=
    (exists_tanh_dnn_emulate_legendre Λ Θ hsupp e
      (half_pos hδ)).choose_spec.choose_spec.choose_spec.2.2
  linarith
end FeatureAPI

theorem support_subset_range_of_mem_hyperbolicCross {n : ℕ} {ν : ℕ →₀ ℕ}
    (hν : ν ∈ hyperbolicCross n) : ν.support ⊆ Finset.range n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hν
  · intro k hk; rw [Finset.mem_range]; by_contra hnot
    exact (Finsupp.mem_support_iff.mp hk) (((mem_hyperbolicCross_iff hn).mp hν).2 k (by omega))
theorem dnnWidth_handcraftedFeatureDNN_le_of_subset_hyperbolicCross {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (ℕ →₀ ℕ)} (hS : S ⊆ hyperbolicCross n) (Θ : Finset ℕ)
    (hsupp : ∀ ν ∈ S, ν.support ⊆ Θ) (e : Fin S.card ≃ S) {δ : ℝ} (hδ : 0 < δ) :
    dnnWidth (handcraftedFeatureDNN S Θ hsupp e hδ) ≤ 4 * S.card * n :=
  (dnnWidth_handcraftedFeatureDNN_le S Θ hsupp e hδ).trans (Nat.mul_le_mul_left _ (max_le hn
    (Finset.sup_le fun _ hν ↦ multiIndexL1Norm_le_of_mem_hyperbolicCross (hS hν))))
theorem dnnDepth_handcraftedFeatureDNN_le_of_subset_hyperbolicCross {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (ℕ →₀ ℕ)} (hS : S ⊆ hyperbolicCross n) (Θ : Finset ℕ)
    (hsupp : ∀ ν ∈ S, ν.support ⊆ Θ) (e : Fin S.card ≃ S) {δ : ℝ} (hδ : 0 < δ) :
    (dnnDepth (handcraftedFeatureDNN S Θ hsupp e hδ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 1 := by
  have hm_le : S.sup multiIndexL1Norm ≤ n :=
    Finset.sup_le fun _ hν ↦ multiIndexL1Norm_le_of_mem_hyperbolicCross (hS hν)
  have hlog : Real.logb 2 ((S.sup multiIndexL1Norm : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (S.sup multiIndexL1Norm) with hm0 | hm_pos
    · rw [hm0, Nat.cast_zero, Real.logb_zero]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm_pos)
        (by exact_mod_cast hm_le)
  linarith [dnnDepth_handcraftedFeatureDNN_le S Θ hsupp e hδ]

/-! ### 2. Handcrafted DNN Class, Perturbed Sampling Matrix, Regularizer, and LASSO Equivalence -/

private lemma matActHilbert_eq {ι J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A : Matrix ι J ℝ) (z : J → V) (i : ι) :
    matActHilbert A z i = ∑ j, A i j • z j := rfl
private lemma hilbertL2Norm_eq {J V : Type*} [Fintype J] [NormedAddCommGroup V] (z : J → V) :
    hilbertL2Norm z = Real.sqrt (∑ j, ‖z j‖ ^ 2) := rfl
private lemma hilbertWeightedL1Norm_eq {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (w : J → ℝ) (z : J → V) : hilbertWeightedL1Norm w z = ∑ j, w j * ‖z j‖ := rfl
private lemma expandInBasis_eq {J V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} (φ : Fin K → V) (Z : Matrix J (Fin K) ℝ) (j : J) :
    expandInBasis φ Z j = ∑ k, Z j k • φ k := rfl
private lemma weightedSqrtLassoObj_eq {ι J V : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ)
    (f : ι → V) (z : J → V) : weightedSqrtLassoObj w lam A f z =
      lam * hilbertWeightedL1Norm w z + hilbertL2Norm (matActHilbert A z - f) := rfl

/-- Handcrafted tanh DNN class `{ Z^⊤ Φ_{Λ, δ} : Z ∈ ℝ^{|Λ| × K} }`. -/
noncomputable def handcraftedDNNClass (Λ : Finset (ℕ →₀ ℕ)) (Θ : Finset ℕ)
    (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ) (e : Fin Λ.card ≃ Λ) {δ : ℝ} (hδ : 0 < δ)
    (K : ℕ) : Set ANN := Set.range (handcraftedDNN Λ Θ hsupp e hδ (K := K))
theorem handcraftedDNNClass_def (Λ : Finset (ℕ →₀ ℕ)) (Θ : Finset ℕ)
    (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ) (e : Fin Λ.card ≃ Λ) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    handcraftedDNNClass Λ Θ hsupp e hδ K =
      Set.range (handcraftedDNN Λ Θ hsupp e hδ (K := K)) := by rfl

section ClassAPI
variable {Λ : Finset (ℕ →₀ ℕ)} {Θ : Finset ℕ} {hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ}
  {e : Fin Λ.card ≃ Λ} {δ : ℝ} {hδ : 0 < δ} {K : ℕ} {Φ : ANN}
@[simp] theorem mem_handcraftedDNNClass_iff : Φ ∈ handcraftedDNNClass Λ Θ hsupp e hδ K ↔
    ∃ Z : Matrix (Fin Λ.card) (Fin K) ℝ, handcraftedDNN Λ Θ hsupp e hδ Z = Φ := by rfl
theorem inDim_of_mem_handcraftedDNNClass (hΦ : Φ ∈ handcraftedDNNClass Λ Θ hsupp e hδ K) :
    Φ.inDim = Θ.card := by
  rcases mem_handcraftedDNNClass_iff.mp hΦ with ⟨Z, rfl⟩
  exact (inDim_tanhLinearReadout _ _ Z).trans (inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
theorem outDim_of_mem_handcraftedDNNClass (hΦ : Φ ∈ handcraftedDNNClass Λ Θ hsupp e hδ K) :
    Φ.outDim = K := by
  rcases mem_handcraftedDNNClass_iff.mp hΦ with ⟨Z, rfl⟩; exact outDim_tanhLinearReadout _ _ Z
theorem dnnWidth_of_mem_handcraftedDNNClass (hΦ : Φ ∈ handcraftedDNNClass Λ Θ hsupp e hδ K) :
    dnnWidth Φ = dnnWidth (handcraftedFeatureDNN Λ Θ hsupp e hδ) := by
  rcases mem_handcraftedDNNClass_iff.mp hΦ with ⟨Z, rfl⟩; exact dnnWidth_tanhLinearReadout _ _ Z
theorem dnnDepth_of_mem_handcraftedDNNClass (hΦ : Φ ∈ handcraftedDNNClass Λ Θ hsupp e hδ K) :
    dnnDepth Φ = dnnDepth (handcraftedFeatureDNN Λ Θ hsupp e hδ) := by
  rcases mem_handcraftedDNNClass_iff.mp hΦ with ⟨Z, rfl⟩; exact dnnDepth_tanhLinearReadout _ _ Z
theorem tanhLinearReadout_extractOutputWeights_of_mem
    (hΦ : Φ ∈ handcraftedDNNClass Λ Θ hsupp e hδ K) : handcraftedDNN Λ Θ hsupp e hδ
      (extractOutputWeights Λ.card K (handcraftedScale Λ e δ) Φ) = Φ := by
  rcases mem_handcraftedDNNClass_iff.mp hΦ with ⟨Z, rfl⟩; rw [extractOutputWeights_handcrafted]
end ClassAPI

section ApproxFunc
variable {V : Type*} [AddCommMonoid V] [Module ℝ V]
/-- Hilbert-valued DNN approximation `f_Φ(y) = ∑_{i = 1}^K (Φ(T_Θ(y)))_i φ_i` on `UnitCubeInf`. -/
noncomputable def dnnApproxFunc {K : ℕ} (φ : Fin K → V) (Θ : Finset ℕ) (Φ : ANN)
    (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = K) (y : UnitCubeInf) : V :=
  ∑ i : Fin K,
    (Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) i) • φ i
theorem dnnApproxFunc_def {K : ℕ} (φ : Fin K → V) (Θ : Finset ℕ) (Φ : ANN)
    (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = K) : dnnApproxFunc φ Θ Φ hin hout = fun y ↦
      ∑ i : Fin K, (Φ.realizeAt Real.tanh hin hout
        (variableRestriction Θ (unitCubeToReal y)) i) • φ i := by rfl
@[simp, grind =] theorem dnnApproxFunc_apply {K : ℕ} (φ : Fin K → V) (Θ : Finset ℕ) (Φ : ANN)
    (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = K) (y : UnitCubeInf) :
    dnnApproxFunc φ Θ Φ hin hout y = ∑ i : Fin K,
      (Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) i) • φ i := by
  rfl
/-- Prefix specialization `f_Φ(y) = ∑_{i = 1}^K (Φ(T_n(y)))_i φ_i` on `n` coordinates. -/
noncomputable def dnnApproxFuncPrefix {n K : ℕ} (φ : Fin K → V) (Φ : ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = K) (y : UnitCubeInf) : V :=
  ∑ i : Fin K,
    (Φ.realizeAt Real.tanh hin hout (variableRestrictionPrefix n (unitCubeToReal y)) i) • φ i
theorem dnnApproxFuncPrefix_def {n K : ℕ} (φ : Fin K → V) (Φ : ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = K) : dnnApproxFuncPrefix φ Φ hin hout = fun y ↦ ∑ i : Fin K,
      (Φ.realizeAt Real.tanh hin hout (variableRestrictionPrefix n (unitCubeToReal y)) i) •
        φ i := by rfl
@[simp, grind =] theorem dnnApproxFuncPrefix_apply {n K : ℕ} (φ : Fin K → V) (Φ : ANN)
    (hin : Φ.inDim = n) (hout : Φ.outDim = K) (y : UnitCubeInf) :
    dnnApproxFuncPrefix φ Φ hin hout y = ∑ i : Fin K,
      (Φ.realizeAt Real.tanh hin hout (variableRestrictionPrefix n (unitCubeToReal y)) i) •
        φ i := by rfl
theorem dnnApproxFunc_range_eq_prefix {n K : ℕ} (φ : Fin K → V) (Φ : ANN)
    (hin : Φ.inDim = (Finset.range n).card) (hout : Φ.outDim = K) (y : UnitCubeInf) :
    dnnApproxFunc φ (Finset.range n) Φ hin hout y =
      dnnApproxFuncPrefix φ Φ (hin.trans (Finset.card_range n)) hout y := by
  rw [dnnApproxFunc_apply, dnnApproxFuncPrefix_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ANN.realizeAt_apply, ANN.realizeAt_apply, variableRestriction_range, castVec_castVec]
end ApproxFunc

@[fun_prop] theorem continuous_dnnApproxFunc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} (φ : Fin K → V) (Θ : Finset ℕ) (Φ : ANN) (hin : Φ.inDim = Θ.card)
    (hout : Φ.outDim = K) : Continuous (dnnApproxFunc φ Θ Φ hin hout) := by
  have hres : Continuous (fun y : UnitCubeInf ↦ variableRestriction Θ (unitCubeToReal y)) :=
    continuous_pi fun _ ↦ continuous_subtype_val.comp (continuous_apply _)
  have hreal : Continuous (Φ.realizeAt Real.tanh hin hout) := (continuous_castVec hout.symm).comp
    ((Φ.chain.continuous_realize Real.continuous_tanh).comp (continuous_castVec hin))
  have := hreal.comp hres; rw [dnnApproxFunc_def]; fun_prop
@[fun_prop] theorem continuous_dnnApproxFuncPrefix {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n K : ℕ} (φ : Fin K → V) (Φ : ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = K) : Continuous (dnnApproxFuncPrefix φ Φ hin hout) := by
  rw [show dnnApproxFuncPrefix φ Φ hin hout =
      dnnApproxFunc φ (Finset.range n) Φ (hin.trans (Finset.card_range n).symm) hout from
    funext fun y ↦ (dnnApproxFunc_range_eq_prefix φ Φ _ hout y).symm]
  exact continuous_dnnApproxFunc φ (Finset.range n) Φ _ hout

/-- Scalar Euclidean `ℓ^2` norm `√(∑_i x_i^2)` on `Fin n → ℝ`. -/
noncomputable def vecL2Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i : Fin n, (x i) ^ 2)
theorem vecL2Norm_def {n : ℕ} (x : Fin n → ℝ) :
    vecL2Norm x = Real.sqrt (∑ i : Fin n, (x i) ^ 2) := by rfl
theorem vecL2Norm_eq_hilbertL2Norm {n : ℕ} (x : Fin n → ℝ) : vecL2Norm x = hilbertL2Norm x := by
  rw [vecL2Norm_def, hilbertL2Norm_eq]; simp
/-- Normalized polynomial sampling matrix `A_{i, j} = Ψ_{e(j)}(y_i) / √m`. -/
noncomputable def polySamplingMatrix (m : ℕ) (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ)
    (y : Fin m → UnitCubeInf) : Matrix (Fin m) (Fin Λ.card) ℝ :=
  Matrix.of fun i j ↦ legendreMultiCube (e j).1 (y i) / Real.sqrt (m : ℝ)
theorem polySamplingMatrix_def (m : ℕ) (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ)
    (y : Fin m → UnitCubeInf) : polySamplingMatrix m Λ e y =
      Matrix.of fun i j ↦ legendreMultiCube (e j).1 (y i) / Real.sqrt (m : ℝ) := by rfl
@[simp, grind =] theorem polySamplingMatrix_apply (m : ℕ) (Λ : Finset (ℕ →₀ ℕ))
    (e : Fin Λ.card ≃ Λ) (y : Fin m → UnitCubeInf) (i : Fin m) (j : Fin Λ.card) :
    polySamplingMatrix m Λ e y i j = legendreMultiCube (e j).1 (y i) / Real.sqrt (m : ℝ) := by rfl
/-- Perturbed normalized DNN sampling matrix `A'_{i, j} = Φ_feat(T_Θ(y_i))_j / √m`. -/
noncomputable def dnnSamplingMatrix (m : ℕ) {N : ℕ} (Θ : Finset ℕ) (Φ_feat : ANN)
    (hin : Φ_feat.inDim = Θ.card) (hout : Φ_feat.outDim = N)
    (y : Fin m → UnitCubeInf) : Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    Φ_feat.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal (y i))) j /
      Real.sqrt (m : ℝ)
theorem dnnSamplingMatrix_def (m : ℕ) {N : ℕ} (Θ : Finset ℕ) (Φ_feat : ANN)
    (hin : Φ_feat.inDim = Θ.card) (hout : Φ_feat.outDim = N) (y : Fin m → UnitCubeInf) :
    dnnSamplingMatrix m Θ Φ_feat hin hout y = Matrix.of fun i j ↦
      Φ_feat.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal (y i))) j /
        Real.sqrt (m : ℝ) := by rfl
@[simp, grind =] theorem dnnSamplingMatrix_apply (m : ℕ) {N : ℕ} (Θ : Finset ℕ) (Φ_feat : ANN)
    (hin : Φ_feat.inDim = Θ.card) (hout : Φ_feat.outDim = N) (y : Fin m → UnitCubeInf)
    (i : Fin m) (j : Fin N) : dnnSamplingMatrix m Θ Φ_feat hin hout y i j =
      Φ_feat.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal (y i))) j /
        Real.sqrt (m : ℝ) := by rfl

section SamplingPerturb
variable {m : ℕ} {Λ : Finset (ℕ →₀ ℕ)} {Θ : Finset ℕ} {e : Fin Λ.card ≃ Λ} {Φ_feat : ANN}
  {hin : Φ_feat.inDim = Θ.card} {hout : Φ_feat.outDim = Λ.card} {δ : ℝ}

theorem abs_polySamplingMatrix_sub_dnnSamplingMatrix_le
    (herr : ∀ (j : Fin Λ.card) (u : UnitCubeInf), |legendreMultiCube (e j).1 u -
      Φ_feat.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal u)) j| ≤ δ)
    (y : Fin m → UnitCubeInf) (i : Fin m) (j : Fin Λ.card) :
    |polySamplingMatrix m Λ e y i j - dnnSamplingMatrix m Θ Φ_feat hin hout y i j| ≤
      δ / Real.sqrt (m : ℝ) := by
  rw [polySamplingMatrix_apply, dnnSamplingMatrix_apply, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (herr j (y i)) (Real.sqrt_nonneg _)
theorem hilbertL2Norm_matActHilbert_poly_sub_dnn_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hδ : 0 ≤ δ)
    (herr : ∀ (j : Fin Λ.card) (u : UnitCubeInf), |legendreMultiCube (e j).1 u -
      Φ_feat.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal u)) j| ≤ δ)
    (y : Fin m → UnitCubeInf) (z : Fin Λ.card → V) :
    hilbertL2Norm (matActHilbert (polySamplingMatrix m Λ e y) z -
        matActHilbert (dnnSamplingMatrix m Θ Φ_feat hin hout y) z) ≤
      Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm z := by
  rw [← matActHilbert_sub_matrix]
  have h1 := hilbertL2Norm_matActHilbert_sub_le_l2 hδ (fun i j ↦ by
    rw [Fintype.card_fin]; exact abs_polySamplingMatrix_sub_dnnSamplingMatrix_le herr y i j) z
  rwa [Fintype.card_fin, mul_comm δ (Real.sqrt (Λ.card : ℝ))] at h1
theorem vecL2Norm_mulVec_poly_sub_dnn_le (hδ : 0 ≤ δ)
    (herr : ∀ (j : Fin Λ.card) (u : UnitCubeInf), |legendreMultiCube (e j).1 u -
      Φ_feat.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal u)) j| ≤ δ)
    (y : Fin m → UnitCubeInf) (x : Fin Λ.card → ℝ) :
    vecL2Norm ((polySamplingMatrix m Λ e y -
        dnnSamplingMatrix m Θ Φ_feat hin hout y).mulVec x) ≤
      Real.sqrt (Λ.card : ℝ) * δ * vecL2Norm x := by
  have hact : (polySamplingMatrix m Λ e y - dnnSamplingMatrix m Θ Φ_feat hin hout y).mulVec x =
      matActHilbert (polySamplingMatrix m Λ e y) x -
        matActHilbert (dnnSamplingMatrix m Θ Φ_feat hin hout y) x := by
    rw [← matActHilbert_sub_matrix]; ext i
    rw [matActHilbert_eq]; simp [Matrix.mulVec, dotProduct]
  rw [vecL2Norm_eq_hilbertL2Norm, vecL2Norm_eq_hilbertL2Norm, hact]
  exact hilbertL2Norm_matActHilbert_poly_sub_dnn_le hδ herr y x
end SamplingPerturb

section HandcraftedHilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem dnnApproxFunc_tanhLinearReadout {N K : ℕ} (φ : Fin K → V) (Θ : Finset ℕ) (Φ_feat : ANN)
    (hin : Φ_feat.inDim = Θ.card) (hout : Φ_feat.outDim = N) (Z : Matrix (Fin N) (Fin K) ℝ)
    (hinZ : (tanhLinearReadout Φ_feat hout Z).inDim = Θ.card)
    (houtZ : (tanhLinearReadout Φ_feat hout Z).outDim = K) (y : UnitCubeInf) :
    dnnApproxFunc φ Θ (tanhLinearReadout Φ_feat hout Z) hinZ houtZ y = ∑ j : Fin N,
      (Φ_feat.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) j) •
        expandInBasis φ Z j := by
  have h1 : hinZ = (inDim_tanhLinearReadout Φ_feat hout Z).trans hin := Subsingleton.elim _ _
  have h2 : houtZ = outDim_tanhLinearReadout Φ_feat hout Z := Subsingleton.elim _ _
  subst h1; subst h2; rw [dnnApproxFunc_apply]
  simp_rw [realizeAt_tanhLinearReadout Φ_feat hin hout Z Real.tanh
    (variableRestriction Θ (unitCubeToReal y)), Finset.sum_smul, expandInBasis_eq,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_smul]

/-- Regularization functional `J(Φ) = ‖expandInBasis φ (extractOutputWeights N K h Φ)‖_{1, w; V}`.
-/
noncomputable def dnnRegularizer {N K : ℕ} (w : Fin N → ℝ) (φ : Fin K → V) (h : Fin N → ℝ)
    (Φ : ANN) : ℝ := hilbertWeightedL1Norm w (expandInBasis φ (extractOutputWeights N K h Φ))
theorem dnnRegularizer_def {N K : ℕ} (w : Fin N → ℝ) (φ : Fin K → V) (h : Fin N → ℝ)
    (Φ : ANN) : dnnRegularizer w φ h Φ =
      hilbertWeightedL1Norm w (expandInBasis φ (extractOutputWeights N K h Φ)) := by rfl
theorem dnnRegularizer_nonneg {N K : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (φ : Fin K → V)
    (h : Fin N → ℝ) (Φ : ANN) : 0 ≤ dnnRegularizer w φ h Φ := by
  rw [dnnRegularizer_def]; exact hilbertWeightedL1Norm_nonneg hw _

/-- Two-sided norm equivalence of `dnnRegularizer` with the Frobenius norm of `W_train`. -/
theorem exists_norm_equiv_dnnRegularizer {V_h : Submodule ℝ V} {N K : ℕ}
    (φ : Module.Basis (Fin K) ℝ V_h) {w h : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hh : ∀ j, 0 < h j)
    {Φ_feat : ANN} (hout : Φ_feat.outDim = N)
    (hextract : ∀ Z : Matrix (Fin N) (Fin K) ℝ,
      extractOutputWeights N K h (tanhLinearReadout Φ_feat hout Z) = Z) :
    ∃ (c_lo c_hi : ℝ), 0 < c_lo ∧ 0 < c_hi ∧ ∀ Z : Matrix (Fin N) (Fin K) ℝ,
      let W_train : Matrix (Fin K) (Fin N) ℝ :=
        Z.transpose * Matrix.diagonal (fun j ↦ (h j)⁻¹)
      let Φ_Z : ANN := tanhLinearReadout Φ_feat hout Z
      c_lo * Real.sqrt (∑ k : Fin K, ∑ j : Fin N, (W_train k j) ^ 2) ≤
        dnnRegularizer w (fun k ↦ (φ k : V)) h Φ_Z ∧
      dnnRegularizer w (fun k ↦ (φ k : V)) h Φ_Z ≤
        c_hi * Real.sqrt (∑ k : Fin K, ∑ j : Fin N, (W_train k j) ^ 2) := by
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis φ
  let L₀ : (Fin K × Fin N → ℝ) ≃ₗ[ℝ] (Fin N → Fin K → ℝ) :=
    { toFun := fun W j k ↦ w j * (h j * W (k, j))
      invFun := fun Y p ↦ (w p.2 * h p.2)⁻¹ * Y p.2 p.1
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp [RingHom.id_apply]; ring
      left_inv := fun W ↦ by ext ⟨k, j⟩; field_simp [(hw j).ne', (hh j).ne']
      right_inv := fun Y ↦ by ext j k; field_simp [(hw j).ne', (hh j).ne'] }
  let E : EuclideanSpace ℝ (Fin K × Fin N) ≃L[ℝ] PiLp 1 (fun _ : Fin N ↦ V_h) :=
    ((WithLp.linearEquiv 2 ℝ (Fin K × Fin N → ℝ)).trans
      (L₀.trans ((LinearEquiv.piCongrRight fun _ ↦ φ.equivFun.symm).trans
        (WithLp.linearEquiv 1 ℝ (Fin N → V_h)).symm))).toContinuousLinearEquiv
  let c_inv : ℝ := ‖E.symm.toContinuousLinearMap‖ + 1
  have hc_inv : 0 < c_inv := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine ⟨1 / c_inv, ‖E.toContinuousLinearMap‖ + 1, div_pos one_pos hc_inv,
    add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos, fun Z ↦ ?_⟩
  intro W_train Φ_Z
  let x : EuclideanSpace ℝ (Fin K × Fin N) := WithLp.toLp 2 fun p ↦ W_train p.1 p.2
  have hx : ‖x‖ = Real.sqrt (∑ k : Fin K, ∑ j : Fin N, (W_train k j) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp [x])
  have hEx : ‖E x‖ = dnnRegularizer w (fun k ↦ (φ k : V)) h Φ_Z := by
    rw [PiLp.norm_eq_of_L1, dnnRegularizer_def, hextract Z, hilbertWeightedL1Norm_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hZj : (fun k ↦ w j * (h j * W_train k j)) = w j • Z j := by
      ext k; simp only [W_train, Matrix.mul_diagonal, Matrix.transpose_apply, Pi.smul_apply,
        smul_eq_mul]; field_simp [(hh j).ne']
    change ‖φ.equivFun.symm (fun k ↦ w j * (h j * W_train k j))‖ = _
    rw [hZj, map_smul, norm_smul, Real.norm_of_nonneg (hw j).le, ← Submodule.norm_coe,
      Module.Basis.equivFun_symm_apply, Submodule.coe_sum, expandInBasis_eq]
    exact congrArg (w j * ‖·‖) (Finset.sum_congr rfl fun _ _ ↦ Submodule.coe_smul_of_tower _ _)
  have hsymm : ‖x‖ ≤ c_inv * ‖E x‖ := by
    calc ‖x‖ = ‖E.symm (E x)‖ := by rw [E.symm_apply_apply]
      _ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖E x‖ := E.symm.toContinuousLinearMap.le_opNorm (E x)
      _ ≤ c_inv * ‖E x‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  rw [← hx, ← hEx]
  exact ⟨by rwa [one_div_mul_eq_div, div_le_iff₀' hc_inv],
    (E.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))⟩

section TrainingDefs
variable (m : ℕ) {N K : ℕ} (Θ : Finset ℕ) (y : Fin m → UnitCubeInf) (d : Fin m → V)
  (lam : ℝ) (w : Fin N → ℝ) (φ : Fin K → V) (h : Fin N → ℝ)
/-- Regularized square-root least-squares DNN training objective. -/
noncomputable def dnnTrainingObj (Φ : ANN) (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = K) : ℝ :=
  Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, ‖dnnApproxFunc φ Θ Φ hin hout (y i) - d i‖ ^ 2) +
    lam * dnnRegularizer w φ h Φ
theorem dnnTrainingObj_def (Φ : ANN) (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = K) :
    dnnTrainingObj m Θ y d lam w φ h Φ hin hout =
      Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, ‖dnnApproxFunc φ Θ Φ hin hout (y i) - d i‖ ^ 2) +
        lam * dnnRegularizer w φ h Φ := by rfl
/-- A network `ΦHat` is a `γ`-minimizer of `dnnTrainingObj` over a network class `𝒩 : Set ANN`. -/
def IsDNNGammaMinimizer (𝒩 : Set ANN) (γ : ℝ) (ΦHat : ANN) : Prop :=
  ΦHat ∈ 𝒩 ∧ ∃ (hinHat : ΦHat.inDim = Θ.card) (houtHat : ΦHat.outDim = K),
    ∀ (Φ : ANN), Φ ∈ 𝒩 → ∀ (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = K),
      dnnTrainingObj m Θ y d lam w φ h ΦHat hinHat houtHat ≤
        dnnTrainingObj m Θ y d lam w φ h Φ hin hout + γ
theorem isDNNGammaMinimizer_def (𝒩 : Set ANN) (γ : ℝ) (ΦHat : ANN) :
    IsDNNGammaMinimizer m Θ y d lam w φ h 𝒩 γ ΦHat ↔
      ΦHat ∈ 𝒩 ∧ ∃ (hinHat : ΦHat.inDim = Θ.card) (houtHat : ΦHat.outDim = K),
        ∀ (Φ : ANN), Φ ∈ 𝒩 → ∀ (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = K),
          dnnTrainingObj m Θ y d lam w φ h ΦHat hinHat houtHat ≤
            dnnTrainingObj m Θ y d lam w φ h Φ hin hout + γ := by rfl
end TrainingDefs

section HandcraftedBridge
variable (Λ : Finset (ℕ →₀ ℕ)) (Θ : Finset ℕ) (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ)
  (e : Fin Λ.card ≃ Λ) {δ : ℝ} (hδ : 0 < δ)

/-- Normalized DNN sampling matrix associated with `handcraftedFeatureDNN`. -/
noncomputable abbrev handcraftedSamplingMatrix (m : ℕ) (y : Fin m → UnitCubeInf) :
    Matrix (Fin m) (Fin Λ.card) ℝ :=
  dnnSamplingMatrix m Θ (handcraftedFeatureDNN Λ Θ hsupp e hδ)
    (inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
    (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ) y

theorem norm_legendreSum_sub_dnnApproxFunc_le {K : ℕ} (φ : Fin K → V)
    (Z : Matrix (Fin Λ.card) (Fin K) ℝ) (hinZ : (handcraftedDNN Λ Θ hsupp e hδ Z).inDim = Θ.card)
    (houtZ : (handcraftedDNN Λ Θ hsupp e hδ Z).outDim = K) (y : UnitCubeInf) :
    ‖(∑ j : Fin Λ.card, legendreMultiCube (e j).1 y • expandInBasis φ Z j) -
        dnnApproxFunc φ Θ (handcraftedDNN Λ Θ hsupp e hδ Z) hinZ houtZ y‖ ≤
      Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm (expandInBasis φ Z) := by
  rw [dnnApproxFunc_tanhLinearReadout φ Θ _ (inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
    (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ) Z hinZ houtZ y, ← Finset.sum_sub_distrib]
  have h1 : ‖∑ j : Fin Λ.card, (legendreMultiCube (e j).1 y • expandInBasis φ Z j -
        ((handcraftedFeatureDNN Λ Θ hsupp e hδ).realizeAt Real.tanh
          (inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
          (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
          (variableRestriction Θ (unitCubeToReal y)) j) • expandInBasis φ Z j)‖ ≤
      δ * ∑ j : Fin Λ.card, ‖expandInBasis φ Z j‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_legendreMultiCube_sub_handcraftedFeatureDNN_le Λ Θ hsupp e hδ j y) (norm_nonneg _)
  have hcs : ∑ j : Fin Λ.card, ‖expandInBasis φ Z j‖ ≤
      Real.sqrt (Λ.card : ℝ) * hilbertL2Norm (expandInBasis φ Z) := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (hilbertL2Norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_hilbertL2Norm]
    simpa [Finset.card_univ] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin Λ.card)) (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖expandInBasis φ Z j‖)
  exact h1.trans ((mul_le_mul_of_nonneg_left hcs hδ.le).trans_eq (by ring))

theorem l2BochnerNorm_legendreSum_sub_dnnApproxFunc_le {K : ℕ} (φ : Fin K → V)
    (Z : Matrix (Fin Λ.card) (Fin K) ℝ) (hinZ : (handcraftedDNN Λ Θ hsupp e hδ Z).inDim = Θ.card)
    (houtZ : (handcraftedDNN Λ Θ hsupp e hδ Z).outDim = K) :
    l2BochnerNorm (fun y ↦ (∑ j : Fin Λ.card, legendreMultiCube (e j).1 y • expandInBasis φ Z j) -
      dnnApproxFunc φ Θ (handcraftedDNN Λ Θ hsupp e hδ Z) hinZ houtZ y) ≤
      Real.sqrt (Λ.card : ℝ) * δ * hilbertL2Norm (expandInBasis φ Z) :=
  l2BochnerNorm_le_of_norm_le
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ.le) (hilbertL2Norm_nonneg _))
    (norm_legendreSum_sub_dnnApproxFunc_le Λ Θ hsupp e hδ φ Z hinZ houtZ)

theorem hasHilbertWeightedRNSP_dnnSamplingMatrix {m : ℕ} {w : Fin Λ.card → ℝ} {k ρ τ : ℝ}
    (y : Fin m → UnitCubeInf)
    (hRNSP : HasHilbertWeightedRNSP w k ρ τ (polySamplingMatrix m Λ e y) V)
    (hk : 0 < k) (hτ : 0 ≤ τ) (hw : ∀ j, 1 ≤ w j) (hη : τ * δ * Real.sqrt k < 1) :
    HasHilbertWeightedRNSP w k ((ρ + τ * δ * Real.sqrt k) / (1 - τ * δ * Real.sqrt k))
      (τ / (1 - τ * δ * Real.sqrt k)) (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y) V :=
  hasHilbertWeightedRNSP_of_perturb hRNSP hk hτ hδ.le hw (fun i j ↦ by
    rw [Fintype.card_fin]; exact abs_polySamplingMatrix_sub_dnnSamplingMatrix_le
      (abs_legendreMultiCube_sub_handcraftedFeatureDNN_le Λ Θ hsupp e hδ) y i j) hη

@[simp] theorem dnnRegularizer_handcrafted {K : ℕ} (w : Fin Λ.card → ℝ) (φ : Fin K → V)
    (Z : Matrix (Fin Λ.card) (Fin K) ℝ) :
    dnnRegularizer w φ (handcraftedScale Λ e δ) (handcraftedDNN Λ Θ hsupp e hδ Z) =
      hilbertWeightedL1Norm w (expandInBasis φ Z) := by
  rw [dnnRegularizer_def, extractOutputWeights_handcrafted]

theorem dnnTrainingObj_handcrafted_eq_weightedSqrtLassoObj {m K : ℕ} (hm : 1 ≤ m)
    (y : Fin m → UnitCubeInf) (d : Fin m → V) (lam : ℝ) (w : Fin Λ.card → ℝ) (φ : Fin K → V)
    (Z : Matrix (Fin Λ.card) (Fin K) ℝ) (hinZ : (handcraftedDNN Λ Θ hsupp e hδ Z).inDim = Θ.card)
    (houtZ : (handcraftedDNN Λ Θ hsupp e hδ Z).outDim = K) :
    dnnTrainingObj m Θ y d lam w φ (handcraftedScale Λ e δ)
        (handcraftedDNN Λ Θ hsupp e hδ Z) hinZ houtZ =
      weightedSqrtLassoObj w lam (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y)
        (fun i ↦ (1 / Real.sqrt (m : ℝ)) • d i) (expandInBasis φ Z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [dnnTrainingObj_def, weightedSqrtLassoObj_eq, dnnRegularizer_handcrafted, add_comm]
  congr 1; rw [hilbertL2Norm_eq]; congr 1
  rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  have hact : matActHilbert (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y) (expandInBasis φ Z) i =
      (1 / Real.sqrt (m : ℝ)) •
        dnnApproxFunc φ Θ (handcraftedDNN Λ Θ hsupp e hδ Z) hinZ houtZ (y i) := by
    rw [dnnApproxFunc_tanhLinearReadout φ Θ _ (inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
      (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ) Z hinZ houtZ (y i),
      matActHilbert_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [handcraftedSamplingMatrix]
      rw [dnnSamplingMatrix_apply, div_eq_inv_mul, one_div, mul_smul]
  change ‖matActHilbert (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y) (expandInBasis φ Z) i -
    (1 / Real.sqrt (m : ℝ)) • d i‖ ^ 2 = _
  rw [hact, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow,
    Real.sq_sqrt hm_pos.le, ← one_div]

section MinimizerEquiv
variable {V_h : Submodule ℝ V} {m K : ℕ} (hm : 1 ≤ m) (φ : Module.Basis (Fin K) ℝ V_h)
  (y : Fin m → UnitCubeInf) (d : Fin m → V) (lam : ℝ) (w : Fin Λ.card → ℝ) (γ : ℝ)
include hm

theorem isDNNGammaMinimizer_tanhLinearReadout_iff (ZHat : Matrix (Fin Λ.card) (Fin K) ℝ) :
    IsDNNGammaMinimizer m Θ y d lam w (fun k ↦ (φ k : V)) (handcraftedScale Λ e δ)
        (handcraftedDNNClass Λ Θ hsupp e hδ K) γ (handcraftedDNN Λ Θ hsupp e hδ ZHat) ↔
      IsGammaMinimizer V_h
        (weightedSqrtLassoObj w lam (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y)
          (fun i ↦ (1 / Real.sqrt (m : ℝ)) • d i))
        γ (expandInBasis (fun k ↦ (φ k : V)) ZHat) := by
  let Φ_f := handcraftedFeatureDNN Λ Θ hsupp e hδ
  have hin_f := inDim_handcraftedFeatureDNN Λ Θ hsupp e hδ
  have hout_f := outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ
  let φV : Fin K → V := fun k ↦ (φ k : V)
  let eqObj := dnnTrainingObj_handcrafted_eq_weightedSqrtLassoObj Λ Θ hsupp e hδ hm y d lam w φV
  have hVh : ∀ (Z : Matrix (Fin Λ.card) (Fin K) ℝ) (j : Fin Λ.card), expandInBasis φV Z j ∈ V_h :=
    fun Z j ↦ by rw [expandInBasis_eq]; exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (Z j k) (φ k).2
  rw [isDNNGammaMinimizer_def]; constructor
  · rintro ⟨_, hinHat, houtHat, hopt⟩; refine ⟨hVh ZHat, fun z hz ↦ ?_⟩
    let Z : Matrix (Fin Λ.card) (Fin K) ℝ := Matrix.of fun j k ↦ φ.repr ⟨z j, hz j⟩ k
    have hexp : expandInBasis φV Z = z := by
      ext j; rw [expandInBasis_eq]
      have hr := congrArg (Subtype.val : V_h → V) (φ.sum_repr ⟨z j, hz j⟩)
      rw [Submodule.coe_sum] at hr; simpa [Z, φV] using hr
    have hineq := hopt _ (mem_handcraftedDNNClass_iff.mpr ⟨Z, rfl⟩)
      ((inDim_tanhLinearReadout Φ_f hout_f Z).trans hin_f) (outDim_tanhLinearReadout Φ_f hout_f Z)
    rwa [eqObj ZHat hinHat houtHat, eqObj Z _ _, hexp] at hineq
  · rintro ⟨_, hopt⟩
    refine ⟨mem_handcraftedDNNClass_iff.mpr ⟨ZHat, rfl⟩,
      (inDim_tanhLinearReadout Φ_f hout_f ZHat).trans hin_f,
      outDim_tanhLinearReadout Φ_f hout_f ZHat, fun Φ hΦ hinZ houtZ ↦ ?_⟩
    rcases mem_handcraftedDNNClass_iff.mp hΦ with ⟨Z, rfl⟩
    rw [eqObj ZHat _ _, eqObj Z hinZ houtZ]; exact hopt (expandInBasis φV Z) (hVh Z)

theorem isDNNGammaMinimizer_handcrafted_iff (ΦHat : ANN) :
    IsDNNGammaMinimizer m Θ y d lam w (fun k ↦ (φ k : V)) (handcraftedScale Λ e δ)
        (handcraftedDNNClass Λ Θ hsupp e hδ K) γ ΦHat ↔
      ΦHat ∈ handcraftedDNNClass Λ Θ hsupp e hδ K ∧
        IsGammaMinimizer V_h
          (weightedSqrtLassoObj w lam (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y)
            (fun i ↦ (1 / Real.sqrt (m : ℝ)) • d i))
          γ (expandInBasis (fun k ↦ (φ k : V))
              (extractOutputWeights Λ.card K (handcraftedScale Λ e δ) ΦHat)) := by
  constructor
  · intro hmin; have hmem := ((isDNNGammaMinimizer_def _ _ _ _ _ _ _ _ _ _ _).mp hmin).1
    rw [← tanhLinearReadout_extractOutputWeights_of_mem hmem] at hmin
    exact ⟨hmem,
      (isDNNGammaMinimizer_tanhLinearReadout_iff Λ Θ hsupp e hδ hm φ y d lam w γ _).mp hmin⟩
  · rintro ⟨hmem, hlasso⟩; rw [← tanhLinearReadout_extractOutputWeights_of_mem hmem]
    exact (isDNNGammaMinimizer_tanhLinearReadout_iff Λ Θ hsupp e hδ hm φ y d lam w γ _).mpr hlasso
end MinimizerEquiv
end HandcraftedBridge
end HandcraftedHilbert

/-! ### 3. Post-Training Top-`s` Pruning and Sparsification -/

/-- Coordinatewise hard-thresholding operator keeping entries in `S` and zeroing `Sᶜ`. -/
def pruneVec {J V : Type*} [Zero V] [DecidableEq J] (S : Finset J) (z : J → V) (j : J) : V :=
  if j ∈ S then z j else 0
theorem pruneVec_def {J V : Type*} [Zero V] [DecidableEq J] (S : Finset J) (z : J → V) :
    pruneVec S z = fun j ↦ if j ∈ S then z j else 0 := by rfl
@[simp, grind =] theorem pruneVec_apply {J V : Type*} [Zero V] [DecidableEq J] (S : Finset J)
    (z : J → V) (j : J) : pruneVec S z j = if j ∈ S then z j else 0 := by rfl

section TopSupport
variable {J V : Type*} [Fintype J] [NormedAddCommGroup V]

private lemma exists_top_support (s : ℕ) (z : J → V) :
    ∃ S : Finset J, S.card = min s (Fintype.card J) ∧ ∀ j ∈ S, ∀ j' ∉ S, ‖z j'‖ ≤ ‖z j‖ := by
  classical
  induction s with
  | zero => exact ⟨∅, by simp, fun _ hj ↦ absurd hj (Finset.notMem_empty _)⟩
  | succ s ih =>
    obtain ⟨S₀, hcard₀, hord₀⟩ := ih
    by_cases hne : (S₀ᶜ : Finset J).Nonempty
    · have hlt : S₀.card < Fintype.card J := by
        have := Finset.card_pos.mpr hne; have := Finset.card_add_card_compl S₀; omega
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image S₀ᶜ (fun j ↦ ‖z j‖) hne
      refine ⟨insert j₀ S₀, ?_, fun j hj j' hj' ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj₀_mem)]; omega
      · have hj'_not₀ : j' ∉ S₀ := fun h ↦ hj' (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hj with rfl | hj₀
        · exact hj₀_max j' (Finset.mem_compl.mpr hj'_not₀)
        · exact hord₀ j hj₀ j' hj'_not₀
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hne; subst hne
      have : Fintype.card J ≤ s := by simpa [Finset.card_univ] using hcard₀
      exact ⟨Finset.univ, by rw [Finset.card_univ]; omega,
        fun _ _ j' hj' ↦ absurd (Finset.mem_univ j') hj'⟩

/-- Deterministic top-`s` index set selecting `min s |J|` entries of largest norm `‖z j‖`. -/
noncomputable def topSupport (s : ℕ) (z : J → V) : Finset J := (exists_top_support s z).choose
theorem card_topSupport (s : ℕ) (z : J → V) :
    (topSupport s z).card = min s (Fintype.card J) := (exists_top_support s z).choose_spec.1
theorem card_topSupport_le (s : ℕ) (z : J → V) : (topSupport s z).card ≤ s :=
  (card_topSupport s z).trans_le (min_le_left _ _)
theorem norm_le_of_mem_topSupport {s : ℕ} {z : J → V} {j j' : J} (hj : j ∈ topSupport s z)
    (hj' : j' ∉ topSupport s z) : ‖z j'‖ ≤ ‖z j‖ :=
  (exists_top_support s z).choose_spec.2 j hj j' hj'
end TopSupport

private lemma sum_compl_le_of_top_set {J : Type*} [Fintype J] [DecidableEq J] {f : J → ℝ}
    (hf : ∀ j, 0 ≤ f j) {S T : Finset J} (hcard : T.card ≤ S.card)
    (hord : ∀ j ∈ S, ∀ j' ∉ S, f j' ≤ f j) : ∑ j ∈ Sᶜ, f j ≤ ∑ j ∈ Tᶜ, f j := by
  have hsdiff_card : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h1; omega
  have hsdiff_sum : ∑ j ∈ T \ S, f j ≤ ∑ j ∈ S \ T, f j := by
    by_cases hne : (T \ S).Nonempty
    · obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image (T \ S) f hne
      calc ∑ j ∈ T \ S, f j ≤ ∑ _j ∈ T \ S, f j₀ := Finset.sum_le_sum fun j hj ↦ hj₀_max j hj
        _ = ((T \ S).card : ℝ) * f j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((S \ T).card : ℝ) * f j₀ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsdiff_card) (hf j₀)
        _ = ∑ _j ∈ S \ T, f j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S \ T, f j := Finset.sum_le_sum fun j hj ↦
            hord j (Finset.mem_sdiff.mp hj).1 j₀ (Finset.mem_sdiff.mp hj₀).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun j _ ↦ hf j
  have hSc : Sᶜ = (T \ S) ∪ (S ∪ T)ᶜ := by ext x; simp; tauto
  have hTc : Tᶜ = (S \ T) ∪ (S ∪ T)ᶜ := by ext x; simp; tauto
  rw [hSc, hTc, Finset.sum_union (by rw [Finset.disjoint_left]; simp; tauto),
    Finset.sum_union (by rw [Finset.disjoint_left]; simp; tauto)]; linarith

theorem hilbertL2Norm_sub_topSupport_le {J V : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] (z : J → V) {s t : ℕ} (hts : t < s) {T : Finset J}
    (hT : T.card ≤ t) : hilbertL2Norm (z - pruneVec (topSupport s z) z) ≤
      (1 / Real.sqrt ((s - t : ℕ) : ℝ)) * ∑ j ∈ Tᶜ, ‖z j‖ := by
  set S := topSupport s z
  have htail : ∑ j : J, ‖(z - pruneVec S z) j‖ ^ 2 = ∑ j ∈ Sᶜ, ‖z j‖ ^ 2 := by
    have hpt : ∀ j : J, ‖(z - pruneVec S z) j‖ ^ 2 = if j ∈ Sᶜ then ‖z j‖ ^ 2 else 0 := fun j ↦ by
      by_cases hj : j ∈ S <;> simp [pruneVec_apply, hj]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hilbertL2Norm_eq, htail]
  have hT_nn : 0 ≤ ∑ j ∈ Tᶜ, ‖z j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hne : (Sᶜ : Finset J).Nonempty
  · have hScard : S.card = s := by
      have := Finset.card_pos.mpr hne; have := Finset.card_add_card_compl S
      have hc : S.card = min s (Fintype.card J) := card_topSupport s z; omega
    let c : ℝ := ((s - t : ℕ) : ℝ)
    have hsub : 0 < c := by dsimp only [c]; exact_mod_cast Nat.sub_pos_of_lt hts
    have hsdiff : s - t ≤ (S \ T).card := by have := Finset.le_card_sdiff T S; omega
    have hmax : ∀ j' ∈ Sᶜ, ‖z j'‖ ≤ (1 / c) * ∑ j ∈ Tᶜ, ‖z j‖ := fun j' hj' ↦ by
      rw [one_div_mul_eq_div, le_div_iff₀' hsub]
      calc c * ‖z j'‖ ≤ ((S \ T).card : ℝ) * ‖z j'‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [c]; exact_mod_cast hsdiff) (norm_nonneg _)
        _ = ∑ _j ∈ S \ T, ‖z j'‖ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S \ T, ‖z j‖ := Finset.sum_le_sum fun j hj ↦
            norm_le_of_mem_topSupport (Finset.mem_sdiff.mp hj).1 (Finset.mem_compl.mp hj')
        _ ≤ ∑ j ∈ Tᶜ, ‖z j‖ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2) fun _ _ _ ↦ norm_nonneg _
    have hsum_le := sum_compl_le_of_top_set (fun _ ↦ norm_nonneg _) (by omega : T.card ≤ S.card)
      fun j hj j' hj' ↦ norm_le_of_mem_topSupport hj hj'
    refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg (by positivity) hT_nn, ?_⟩
    calc ∑ j' ∈ Sᶜ, ‖z j'‖ ^ 2
        ≤ ∑ j' ∈ Sᶜ, ((1 / c) * ∑ j ∈ Tᶜ, ‖z j‖) * ‖z j'‖ := Finset.sum_le_sum fun j' hj' ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hmax j' hj') (norm_nonneg _)
      _ = (1 / c) * (∑ j ∈ Tᶜ, ‖z j‖) * (∑ j' ∈ Sᶜ, ‖z j'‖) := by rw [← Finset.mul_sum]
      _ ≤ (1 / c) * (∑ j ∈ Tᶜ, ‖z j‖) * (∑ j ∈ Tᶜ, ‖z j‖) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by positivity) hT_nn)
      _ = ((1 / Real.sqrt c) * ∑ j ∈ Tᶜ, ‖z j‖) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hsub.le]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Real.sqrt_zero]
    exact mul_nonneg (by positivity) hT_nn

theorem hilbertL2Norm_pruneVec_topSupport_sub_le {J V : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) {s : ℕ} (hs : 1 ≤ s)
    (zHat zTrue : J → V) {T : Finset J} (hT : Matrix.weightedSupportCard w T ≤ (s : ℝ) / 2) :
    hilbertL2Norm (pruneVec (topSupport s zHat) zHat - zTrue) ≤
      hilbertL2Norm (zHat - zTrue) + Real.sqrt (2 / (s : ℝ)) *
        (hilbertWeightedL1Norm w (zHat - zTrue) + ∑ j ∈ Tᶜ, w j * ‖zTrue j‖) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hTw : (T.card : ℝ) ≤ Matrix.weightedSupportCard w T := by
    rw [Matrix.weightedSupportCard_def, show (T.card : ℝ) = ∑ _j ∈ T, (1 : ℝ) by simp]
    exact Finset.sum_le_sum fun j _ ↦ by nlinarith [hw j]
  have hTcard : T.card ≤ s / 2 := by
    have := hTw.trans hT
    have : 2 * T.card ≤ s := by exact_mod_cast (by linarith : 2 * (T.card : ℝ) ≤ (s : ℝ))
    omega
  have hts : s / 2 < s := Nat.div_lt_self hs (by decide)
  have htail := hilbertL2Norm_sub_topSupport_le zHat hts hTcard
  have hsub : (0 : ℝ) < ((s - s / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hts
  have hsub_ge : (s : ℝ) ≤ 2 * ((s - s / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show s ≤ 2 * (s - s / 2) by omega)
  have hcoef : 1 / Real.sqrt ((s - s / 2 : ℕ) : ℝ) ≤ Real.sqrt (2 / (s : ℝ)) := by
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, one_pow, Real.sq_sqrt hsub.le, Real.sq_sqrt (by positivity),
      div_le_div_iff₀ hsub hs_pos]; linarith
  have hl1 : ∑ j ∈ Tᶜ, ‖zHat j‖ ≤
      hilbertWeightedL1Norm w (zHat - zTrue) + ∑ j ∈ Tᶜ, w j * ‖zTrue j‖ := by
    have h1 : ∑ j ∈ Tᶜ, ‖zHat j‖ ≤
        (∑ j ∈ Tᶜ, w j * ‖(zHat - zTrue) j‖) + ∑ j ∈ Tᶜ, w j * ‖zTrue j‖ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have htri : ‖zHat j‖ ≤ ‖(zHat - zTrue) j‖ + ‖zTrue j‖ := by
        simpa using norm_add_le (zHat j - zTrue j) (zTrue j)
      nlinarith [hw j, norm_nonneg (zHat j)]
    have h2 : ∑ j ∈ Tᶜ, w j * ‖(zHat - zTrue) j‖ ≤ hilbertWeightedL1Norm w (zHat - zTrue) := by
      rw [hilbertWeightedL1Norm_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ Tᶜ) fun j _ _ ↦ mul_nonneg (zero_le_one.trans (hw j)) (norm_nonneg _)
    linarith
  have htri : hilbertL2Norm (pruneVec (topSupport s zHat) zHat - zTrue) ≤
      hilbertL2Norm (zHat - zTrue) +
        hilbertL2Norm (zHat - pruneVec (topSupport s zHat) zHat) := by
    rw [show pruneVec (topSupport s zHat) zHat - zTrue =
        (zHat - zTrue) - (zHat - pruneVec (topSupport s zHat) zHat) by abel]
    exact hilbertL2Norm_sub_le _ _
  linarith [mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun j (_ : j ∈ Tᶜ) ↦
      norm_nonneg (zHat j)),
    mul_le_mul_of_nonneg_left hl1 (Real.sqrt_nonneg (2 / (s : ℝ)))]

section PrunedDNN
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : ℕ}
  (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ) (φ : Fin K → V) (s : ℕ)
  (ZHat : Matrix (Fin Λ.card) (Fin K) ℝ)

/-- Multi-index subset `S ⊆ Λ` corresponding to `topSupport s (expandInBasis φ ZHat)`. -/
noncomputable def prunedIndexSet : Finset (ℕ →₀ ℕ) := by
  classical exact (topSupport s (expandInBasis φ ZHat)).image fun j ↦ (e j).1
theorem prunedIndexSet_subset : prunedIndexSet Λ e φ s ZHat ⊆ Λ := by
  classical intro ν hν; rcases Finset.mem_image.mp hν with ⟨j, _, rfl⟩; exact (e j).2
theorem card_prunedIndexSet :
    (prunedIndexSet Λ e φ s ZHat).card = (topSupport s (expandInBasis φ ZHat)).card := by
  classical exact Finset.card_image_of_injective _ (Subtype.val_injective.comp e.injective)
theorem card_prunedIndexSet_le : (prunedIndexSet Λ e φ s ZHat).card ≤ s :=
  (card_prunedIndexSet Λ e φ s ZHat).trans_le (card_topSupport_le s _)

private noncomputable def prunedOrigIdx (r : Fin (prunedIndexSet Λ e φ s ZHat).card) :
    Fin Λ.card := e.symm ⟨((prunedIndexSet Λ e φ s ZHat).equivFin.symm r).1,
  prunedIndexSet_subset Λ e φ s ZHat ((prunedIndexSet Λ e φ s ZHat).equivFin.symm r).2⟩
private lemma prunedOrigIdx_injective : Function.Injective (prunedOrigIdx Λ e φ s ZHat) :=
  fun _ _ h ↦ (prunedIndexSet Λ e φ s ZHat).equivFin.symm.injective
    (Subtype.ext (by simpa [prunedOrigIdx] using congrArg (fun j ↦ (e j).1) h))
private lemma image_prunedOrigIdx :
    Finset.univ.image (prunedOrigIdx Λ e φ s ZHat) = topSupport s (expandInBasis φ ZHat) := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
  · rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    have hmem : ((prunedIndexSet Λ e φ s ZHat).equivFin.symm r).1 ∈
        (topSupport s (expandInBasis φ ZHat)).image fun i ↦ (e i).1 :=
      ((prunedIndexSet Λ e φ s ZHat).equivFin.symm r).2
    rcases Finset.mem_image.mp hmem with ⟨j₀, hj₀, heq⟩
    have hv : (e (prunedOrigIdx Λ e φ s ZHat r)).1 = (e j₀).1 := by
      simpa [prunedOrigIdx] using heq.symm
    rwa [Subtype.val_injective.comp e.injective hv]
  · rw [Finset.card_image_of_injective _ (prunedOrigIdx_injective Λ e φ s ZHat),
      Finset.card_fin, card_prunedIndexSet]

/-- Submatrix `Z_S ∈ ℝ^{|S| × K}` keeping only the `S`-indexed rows of `ZHat`. -/
noncomputable def prunedOutputWeights :
    Matrix (Fin (prunedIndexSet Λ e φ s ZHat).card) (Fin K) ℝ :=
  Matrix.of fun r k ↦ ZHat (prunedOrigIdx Λ e φ s ZHat r) k

private lemma sum_pruneVec_eq {M : Type*} [AddCommMonoid M] (g : (ℕ →₀ ℕ) → V → M)
    (hg : ∀ ν, g ν 0 = 0) :
    ∑ j : Fin Λ.card, g (e j).1
        (pruneVec (topSupport s (expandInBasis φ ZHat)) (expandInBasis φ ZHat) j) =
      ∑ r : Fin (prunedIndexSet Λ e φ s ZHat).card,
        g ((prunedIndexSet Λ e φ s ZHat).equivFin.symm r).1
          (expandInBasis φ (prunedOutputWeights Λ e φ s ZHat) r) := by
  have hpt : ∀ j : Fin Λ.card, g (e j).1
        (pruneVec (topSupport s (expandInBasis φ ZHat)) (expandInBasis φ ZHat) j) =
      if j ∈ topSupport s (expandInBasis φ ZHat) then g (e j).1 (expandInBasis φ ZHat j) else 0 :=
    fun j ↦ by by_cases hj : j ∈ topSupport s (expandInBasis φ ZHat) <;>
      simp [pruneVec_apply, hj, hg]
  simp_rw [hpt]; rw [Finset.sum_ite_mem, Finset.univ_inter, ← image_prunedOrigIdx Λ e φ s ZHat,
    Finset.sum_image (fun _ _ _ _ h ↦ prunedOrigIdx_injective Λ e φ s ZHat h)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp : expandInBasis φ (prunedOutputWeights Λ e φ s ZHat) r =
      expandInBasis φ ZHat (prunedOrigIdx Λ e φ s ZHat r) := by
    rw [expandInBasis_eq, expandInBasis_eq]; rfl
  rw [hexp, show (e (prunedOrigIdx Λ e φ s ZHat r)).1 =
    ((prunedIndexSet Λ e φ s ZHat).equivFin.symm r).1 by simp [prunedOrigIdx]]

section PrunedNet
variable (Θ : Finset ℕ) (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ) {δ : ℝ} (hδ : 0 < δ)
include hsupp

private lemma hsupp_pruned : ∀ ν ∈ prunedIndexSet Λ e φ s ZHat, ν.support ⊆ Θ :=
  fun ν hν ↦ hsupp ν (prunedIndexSet_subset Λ e φ s ZHat hν)

/-- Post-training pruned handcrafted network `Φ̌ = Z_S^⊤ Φ_{S, δ}` on the top-`s` support `S`. -/
noncomputable def prunedHandcraftedDNN : ANN :=
  let S := prunedIndexSet Λ e φ s ZHat
  handcraftedDNN S Θ (hsupp_pruned Λ e φ s ZHat Θ hsupp)
    S.equivFin.symm hδ (prunedOutputWeights Λ e φ s ZHat)

@[simp, grind =] theorem inDim_prunedHandcraftedDNN :
    (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ).inDim = Θ.card := by
  let S := prunedIndexSet Λ e φ s ZHat
  exact (inDim_tanhLinearReadout (handcraftedFeatureDNN S Θ
      (hsupp_pruned Λ e φ s ZHat Θ hsupp) S.equivFin.symm hδ)
    (outDim_handcraftedFeatureDNN S Θ (hsupp_pruned Λ e φ s ZHat Θ hsupp) S.equivFin.symm hδ)
    (prunedOutputWeights Λ e φ s ZHat)).trans
      (inDim_handcraftedFeatureDNN S Θ (hsupp_pruned Λ e φ s ZHat Θ hsupp) S.equivFin.symm hδ)
@[simp, grind =] theorem outDim_prunedHandcraftedDNN :
    (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ).outDim = K := by rfl

theorem dnnWidth_prunedHandcraftedDNN_le :
    dnnWidth (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ) ≤
      4 * s * max 1 (Λ.sup multiIndexL1Norm) := by
  let S := prunedIndexSet Λ e φ s ZHat
  have hw1 : dnnWidth (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ) ≤
      4 * S.card * max 1 (S.sup multiIndexL1Norm) := by
    change dnnWidth (handcraftedDNN S Θ (hsupp_pruned Λ e φ s ZHat Θ hsupp)
      S.equivFin.symm hδ _) ≤ _
    rw [dnnWidth_tanhLinearReadout]
    exact dnnWidth_handcraftedFeatureDNN_le S Θ _ S.equivFin.symm hδ
  exact hw1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (card_prunedIndexSet_le Λ e φ s ZHat))
    (max_le_max_left 1 (Finset.sup_mono (prunedIndexSet_subset Λ e φ s ZHat))))

theorem dnnWidth_prunedHandcraftedDNN_le_mul_sq {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hsm : s ≤ m)
    (hΛ : Λ ⊆ hyperbolicCross n) :
    dnnWidth (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ) ≤ 4 * m ^ 2 := by
  have hm_sup : max 1 (Λ.sup multiIndexL1Norm) ≤ m := max_le (hn.trans hnm)
    ((Finset.sup_le fun _ hν ↦ multiIndexL1Norm_le_of_mem_hyperbolicCross (hΛ hν)).trans hnm)
  calc dnnWidth (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ)
      ≤ 4 * s * max 1 (Λ.sup multiIndexL1Norm) :=
        dnnWidth_prunedHandcraftedDNN_le Λ e φ s ZHat Θ hsupp hδ
    _ ≤ 4 * m * m := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsm) hm_sup
    _ = 4 * m ^ 2 := by ring

theorem dnnDepth_prunedHandcraftedDNN_le_of_subset_hyperbolicCross {n : ℕ} (hn : 1 ≤ n)
    (hΛ : Λ ⊆ hyperbolicCross n) :
    (dnnDepth (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ) : ℝ) ≤
      2 * Real.logb 2 (n : ℝ) + 1 := by
  let S := prunedIndexSet Λ e φ s ZHat
  change (dnnDepth (handcraftedDNN S Θ (hsupp_pruned Λ e φ s ZHat Θ hsupp)
    S.equivFin.symm hδ _) : ℝ) ≤ _
  rw [dnnDepth_tanhLinearReadout]
  exact dnnDepth_handcraftedFeatureDNN_le_of_subset_hyperbolicCross hn
    ((prunedIndexSet_subset Λ e φ s ZHat).trans hΛ) Θ _ S.equivFin.symm hδ

theorem norm_legendreSum_pruneVec_sub_prunedHandcraftedDNN_le (y : UnitCubeInf) :
    let cHat := expandInBasis φ ZHat
    let cPruned := pruneVec (topSupport s cHat) cHat
    ‖(∑ j : Fin Λ.card, legendreMultiCube (e j).1 y • cPruned j) -
        dnnApproxFunc φ Θ (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ)
          (inDim_prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ)
          (outDim_prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ) y‖ ≤
      Real.sqrt (s : ℝ) * δ * hilbertL2Norm cPruned := by
  intro cHat cPruned
  let S := prunedIndexSet Λ e φ s ZHat
  let Z_S := prunedOutputWeights Λ e φ s ZHat
  have hsum := sum_pruneVec_eq Λ e φ s ZHat (fun ν v ↦ legendreMultiCube ν y • v)
    (fun _ ↦ smul_zero _)
  have hnorm : hilbertL2Norm (expandInBasis φ Z_S) = hilbertL2Norm cPruned := by
    rw [hilbertL2Norm_eq, hilbertL2Norm_eq]
    exact congrArg Real.sqrt (sum_pruneVec_eq Λ e φ s ZHat (fun _ v ↦ ‖v‖ ^ 2) (by simp)).symm
  have hbase := norm_legendreSum_sub_dnnApproxFunc_le S Θ (hsupp_pruned Λ e φ s ZHat Θ hsupp)
    S.equivFin.symm hδ φ Z_S (inDim_prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ)
    (outDim_prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ) y
  dsimp only [cPruned, cHat] at hbase ⊢; rw [← hsum, hnorm] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (by exact_mod_cast card_prunedIndexSet_le Λ e φ s ZHat)) hδ.le)
    (hilbertL2Norm_nonneg _))

theorem l2BochnerNorm_legendreSum_pruneVec_sub_prunedHandcraftedDNN_le :
    let cHat := expandInBasis φ ZHat
    let cPruned := pruneVec (topSupport s cHat) cHat
    l2BochnerNorm (fun y ↦
        (∑ j : Fin Λ.card, legendreMultiCube (e j).1 y • cPruned j) -
          dnnApproxFunc φ Θ (prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ)
            (inDim_prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ)
            (outDim_prunedHandcraftedDNN Λ e φ s ZHat Θ hsupp hδ) y) ≤
      Real.sqrt (s : ℝ) * δ * hilbertL2Norm cPruned :=
  l2BochnerNorm_le_of_norm_le
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ.le) (hilbertL2Norm_nonneg _))
    (norm_legendreSum_pruneVec_sub_prunedHandcraftedDNN_le Λ e φ s ZHat Θ hsupp hδ)
end PrunedNet
end PrunedDNN

end Papers.arxiv_2404_03761
