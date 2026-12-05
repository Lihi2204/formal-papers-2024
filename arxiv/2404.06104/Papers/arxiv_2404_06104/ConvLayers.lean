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

public import Papers.arxiv_2404_06104.SingularMetric
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.StridedConv2D
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Convolutional Layers and Pullback Metrics (`arXiv:2404.06104`, Section 4.1)

Formalizes Section 4.1 (`\label{sec:extension_c1_layers}`, `manuscript.tex:359-439`,
`fig:convolution`, and the `3 × 3` flattening diagram) under standard Lean axioms:

1. Flattening equivalences (`flattenIndex`, `flattenMatrixEquiv`, `rgbFlattenEquiv`) with
   Frobenius inner-product/norm-squared preservation and `3 × 3 → ℝ⁹` witness `flatten3x3Fig_eval`.
2. Valid strided output dimension characterizations (`conv2D_valid_bound`,
   `conv2D_valid_bound_iff_or`, `conv2D_valid_bound_iff`, `conv2D_valid_bound_iff_le_and_or`).
3. Valid/strided (`conv2D`, `conv2DEuclid`, `convLayerEuclid`), zero-padded (`zeroPad`,
   `zeroPadConv2D`, `zeroPadConvLayerEuclid`), and RGB (`conv2DRGB`, `conv2DRGBEuclid`,
   `convLayerRGBEuclid`) convolutional layers, derivatives, and submersions.
4. Canonical `StridedConv2D` bridges (`conv2DToStridedLayer`, `conv2DToConv2DLayer`).
5. Pullback metrics (`convLayerPullbackMetric`, `zeroPadConvLayerPullbackMetric`,
   `convLayerRGBPullbackMetric`) on `Manifold.SingularRiemannianMetric` and null-subspace
   identifications (`nullSubspace_convLayerPullbackMetric_eq_ker_fderiv`).
6. Concrete `fig:convolution` witness (`convFigP`, `convFigK`, `convFig_eval`,
   `convFig_conv2DEuclid_surjective`, `convFig_isSubmersionOnOpen`,
   `convFig_pullbackMetric_nontrivial_nullSubspace`).
-/

@[expose] public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory PaperLib Set Topology
open scoped ContDiff ENNReal Manifold NNReal BigOperators InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

/-! ### Euclidean Calculus Helpers -/

section EuclidHelpers

private def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

private def diagEuclidLinear (d : ℕ) (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    (({ toFun := fun (v : EuclideanSpace ℝ (Fin d)) j ↦ c j * v j
        map_add' := fun u v ↦ by ext j; simp [mul_add]
        map_smul' := fun r v ↦ by ext j; simp; ring } :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ)))).toContinuousLinearMap

@[simp] private lemma diagEuclidLinear_apply (d : ℕ) (c : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) : diagEuclidLinear d c v j = c j * v j := rfl

private lemma contDiffOn_linearAct {dIn dOut : ℕ}
    (L : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin dOut))
    (b : EuclideanSpace ℝ (Fin dOut)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (M : Set (EuclideanSpace ℝ (Fin dIn))) :
    ContDiffOn ℝ 1 (fun x ↦ WithLp.toLp 2 (fun idx ↦ σ ((L x + b) idx))) M :=
  (toLpCLM dOut).contDiff.comp_contDiffOn <| contDiffOn_pi.2 fun idx ↦
    (hσ.comp ((EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff.comp
      (L.contDiff.add contDiff_const))).contDiffOn

private lemma hasFDerivAt_linearAct {dIn dOut : ℕ}
    (L : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin dOut))
    (b : EuclideanSpace ℝ (Fin dOut)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    HasFDerivAt (fun u ↦ WithLp.toLp 2 (fun idx ↦ σ ((L u + b) idx)))
      ((diagEuclidLinear dOut (fun idx ↦ deriv σ ((L x + b) idx))).comp L) x := by
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin dOut) ↦ fun j ↦ σ (z j))
      (ContinuousLinearMap.pi fun j ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv σ ((L x + b) j))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) j)) (L x + b) :=
    hasFDerivAt_pi.2 fun j ↦
      (hσ.differentiable one_ne_zero ((L x + b) j)).hasDerivAt.hasFDerivAt.comp (L x + b)
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hact : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin dOut) ↦ WithLp.toLp 2 (fun j ↦ σ (z j)))
      (diagEuclidLinear dOut (fun idx ↦ deriv σ ((L x + b) idx))) (L x + b) := by
    refine ((toLpCLM dOut).hasFDerivAt.comp (L x + b) hpi).congr_fderiv ?_
    ext v j; simp [toLpCLM, mul_comm]
  exact HasFDerivAt.comp x hact (L.hasFDerivAt.add_const b)

private lemma isSubmersionOnOpen_linearAct {dIn dOut : ℕ}
    (L : EuclideanSpace ℝ (Fin dIn) →L[ℝ] EuclideanSpace ℝ (Fin dOut))
    (b : EuclideanSpace ℝ (Fin dOut)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hL : Function.Surjective L) (hderiv : ∀ t : ℝ, deriv σ t ≠ 0)
    (M : Set (EuclideanSpace ℝ (Fin dIn))) :
    IsSubmersionOnOpen M (fun x ↦ WithLp.toLp 2 (fun idx ↦ σ ((L x + b) idx))) := by
  refine (isSubmersionOnOpen_iff_surjective_fderiv _).2
    ⟨contDiffOn_linearAct L b hσ M, fun x _ y ↦ ?_⟩
  obtain ⟨v, hv⟩ := hL (WithLp.toLp 2 (fun idx ↦ (deriv σ ((L x + b) idx))⁻¹ * y idx))
  refine ⟨v, ?_⟩
  rw [(hasFDerivAt_linearAct L b hσ x).fderiv, ContinuousLinearMap.comp_apply, hv]
  ext idx; simp only [diagEuclidLinear_apply]
  exact mul_inv_cancel_left₀ (hderiv ((L x + b) idx)) (y idx)

end EuclidHelpers

/-! ### 2D and RGB Flattening Equivalences (Section 4.1) -/

section Flattening

/-- Row-major flattening equivalence `Fin r × Fin c ≃ Fin (r * c)` (`(i, j) ↦ c * i + j`). -/
def flattenIndex (r c : ℕ) : Fin r × Fin c ≃ Fin (r * c) where
  toFun p := ⟨c * p.1.1 + p.2.1, by
    have hmul : c * p.1.1 + p.2.1 < c * (p.1.1 + 1) := by rw [mul_add, mul_one]; omega
    exact hmul.trans_le (by rw [mul_comm r c]; exact Nat.mul_le_mul_left c p.1.isLt)⟩
  invFun k :=
    let hc : 0 < c := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt k.isLt)
    (⟨k.1 / c, (Nat.div_lt_iff_lt_mul hc).2 k.isLt⟩, ⟨k.1 % c, Nat.mod_lt k.1 hc⟩)
  left_inv p := Prod.ext
    (Fin.ext <| by dsimp; rw [Nat.mul_add_div p.2.pos, Nat.div_eq_of_lt p.2.isLt, add_zero])
    (Fin.ext <| by
      dsimp; rw [Nat.add_comm (c * p.1.1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt])
  right_inv k := Fin.ext (Nat.div_add_mod k.1 c)

@[simp] lemma flattenIndex_apply_val (r c : ℕ) (i : Fin r) (j : Fin c) :
    (flattenIndex r c (i, j)).1 = c * i.1 + j.1 := rfl
@[simp] lemma flattenIndex_symm_fst_val (r c : ℕ) (k : Fin (r * c)) :
    ((flattenIndex r c).symm k).1.1 = k.1 / c := rfl
@[simp] lemma flattenIndex_symm_snd_val (r c : ℕ) (k : Fin (r * c)) :
    ((flattenIndex r c).symm k).2.1 = k.1 % c := rfl

/-- Row-major continuous linear equivalence flattening `Matrix (Fin r) (Fin c) ℝ` into
`EuclideanSpace ℝ (Fin (r * c))`. -/
def flattenMatrixEquiv (r c : ℕ) :
    Matrix (Fin r) (Fin c) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin (r * c)) where
  toFun A := WithLp.toLp 2 (fun k ↦ A ((flattenIndex r c).symm k).1 ((flattenIndex r c).symm k).2)
  invFun v := Matrix.of fun i j ↦ v (flattenIndex r c (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp
  right_inv v := by ext k; simp
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin (r * c) ↦ ℝ)).comp
    (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply _))
  continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (r * c) ↦ ℝ) _).comp continuous_id

@[simp] lemma flattenMatrixEquiv_apply (r c : ℕ) (A : Matrix (Fin r) (Fin c) ℝ)
    (i : Fin r) (j : Fin c) : flattenMatrixEquiv r c A (flattenIndex r c (i, j)) = A i j := by
  change A ((flattenIndex r c).symm (flattenIndex r c (i, j))).1
    ((flattenIndex r c).symm (flattenIndex r c (i, j))).2 = A i j
  rw [(flattenIndex r c).symm_apply_apply (i, j)]

lemma flattenMatrixEquiv_apply_symm (r c : ℕ) (A : Matrix (Fin r) (Fin c) ℝ) (k : Fin (r * c)) :
    flattenMatrixEquiv r c A k =
      A ((flattenIndex r c).symm k).1 ((flattenIndex r c).symm k).2 := rfl

@[simp] lemma flattenMatrixEquiv_symm_apply (r c : ℕ) (v : EuclideanSpace ℝ (Fin (r * c)))
    (i : Fin r) (j : Fin c) :
    (flattenMatrixEquiv r c).symm v i j = v (flattenIndex r c (i, j)) := rfl

/-- `flattenMatrixEquiv` preserves the Frobenius inner product `∑ i, ∑ j, A i j * B i j`. -/
theorem flattenMatrixEquiv_inner (r c : ℕ) (A B : Matrix (Fin r) (Fin c) ℝ) :
    ∑ i : Fin r, ∑ j : Fin c, A i j * B i j =
      ⟪flattenMatrixEquiv r c A, flattenMatrixEquiv r c B⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Fintype.sum_prod_type']
  simp only [star_trivial]
  exact Fintype.sum_equiv (flattenIndex r c) _ _ fun ⟨i, j⟩ ↦ by simp [mul_comm]

/-- Norm-squared preservation `‖flattenMatrixEquiv r c A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2`. -/
theorem flattenMatrixEquiv_norm_sq (r c : ℕ) (A : Matrix (Fin r) (Fin c) ℝ) :
    ‖flattenMatrixEquiv r c A‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin c, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← flattenMatrixEquiv_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Concrete `3 × 3 → ℝ⁹` flattening witness from the inline TikZ diagram (`manuscript.tex:370`).
-/
theorem flatten3x3Fig_eval :
    flattenMatrixEquiv 3 3 !![4, 0, 1; 0, 0, 2; 1, 0, 3] =
      WithLp.toLp 2 ![4, 0, 1, 0, 0, 2, 1, 0, 3] := by
  ext k; fin_cases k <;> rfl

/-- Continuous linear equivalence flattening a 3-channel RGB image
`Fin 3 → Matrix (Fin r) (Fin c) ℝ` into `EuclideanSpace ℝ (Fin (3 * (r * c)))`. -/
def rgbFlattenEquiv (r c : ℕ) :
    (Fin 3 → Matrix (Fin r) (Fin c) ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (3 * (r * c))) where
  toFun X := WithLp.toLp 2 (fun idx ↦
    let p := (flattenIndex 3 (r * c)).symm idx; flattenMatrixEquiv r c (X p.1) p.2)
  invFun v ch := (flattenMatrixEquiv r c).symm
    (WithLp.toLp 2 (fun k ↦ v (flattenIndex 3 (r * c) (ch, k))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by ext ch i j; simp [flattenMatrixEquiv_symm_apply]
  right_inv v := by
    ext idx; change flattenMatrixEquiv r c ((flattenMatrixEquiv r c).symm _) _ = _; simp
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin (3 * (r * c)) ↦ ℝ)).comp
    (continuous_pi fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin (r * c) ↦ ℝ) _).comp
      ((flattenMatrixEquiv r c).continuous.comp (continuous_apply _)))
  continuous_invFun := continuous_pi fun _ ↦ (flattenMatrixEquiv r c).symm.continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin (r * c) ↦ ℝ)).comp
      (continuous_pi fun _ ↦ PiLp.continuous_apply 2 (fun _ : Fin (3 * (r * c)) ↦ ℝ) _))

@[simp] lemma rgbFlattenEquiv_apply_channel (r c : ℕ) (X : Fin 3 → Matrix (Fin r) (Fin c) ℝ)
    (ch : Fin 3) (k : Fin (r * c)) :
    rgbFlattenEquiv r c X (flattenIndex 3 (r * c) (ch, k)) =
      flattenMatrixEquiv r c (X ch) k := by
  change flattenMatrixEquiv r c (X ((flattenIndex 3 (r * c)).symm _).1)
    ((flattenIndex 3 (r * c)).symm _).2 = _
  rw [(flattenIndex 3 (r * c)).symm_apply_apply]

lemma rgbFlattenEquiv_apply (r c : ℕ) (X : Fin 3 → Matrix (Fin r) (Fin c) ℝ)
    (ch : Fin 3) (i : Fin r) (j : Fin c) :
    rgbFlattenEquiv r c X (flattenIndex 3 (r * c) (ch, flattenIndex r c (i, j))) = X ch i j := by
  rw [rgbFlattenEquiv_apply_channel, flattenMatrixEquiv_apply]

@[simp] lemma rgbFlattenEquiv_symm_apply (r c : ℕ) (v : EuclideanSpace ℝ (Fin (3 * (r * c))))
    (ch : Fin 3) (i : Fin r) (j : Fin c) :
    (rgbFlattenEquiv r c).symm v ch i j =
      v (flattenIndex 3 (r * c) (ch, flattenIndex r c (i, j))) := rfl

/-- `rgbFlattenEquiv` preserves the 3-channel Frobenius inner product. -/
theorem rgbFlattenEquiv_inner (r c : ℕ) (X Y : Fin 3 → Matrix (Fin r) (Fin c) ℝ) :
    ∑ ch : Fin 3, ∑ i : Fin r, ∑ j : Fin c, X ch i j * Y ch i j =
      ⟪rgbFlattenEquiv r c X, rgbFlattenEquiv r c Y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial]
  calc ∑ ch : Fin 3, ∑ i : Fin r, ∑ j : Fin c, X ch i j * Y ch i j
      = ∑ ch : Fin 3, ∑ k : Fin (r * c),
          flattenMatrixEquiv r c (Y ch) k * flattenMatrixEquiv r c (X ch) k := by
        refine Finset.sum_congr rfl fun ch _ ↦ ?_; rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (flattenIndex r c) _ _ fun ⟨i, j⟩ ↦ by simp [mul_comm]
    _ = ∑ idx : Fin (3 * (r * c)), rgbFlattenEquiv r c Y idx * rgbFlattenEquiv r c X idx := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (flattenIndex 3 (r * c)) _ _ fun ⟨ch, k⟩ ↦ by
          dsimp only; rw [rgbFlattenEquiv_apply_channel, rgbFlattenEquiv_apply_channel]

/-- Norm-squared preservation for 3-channel RGB flattening. -/
theorem rgbFlattenEquiv_norm_sq (r c : ℕ) (X : Fin 3 → Matrix (Fin r) (Fin c) ℝ) :
    ‖rgbFlattenEquiv r c X‖ ^ 2 = ∑ ch : Fin 3, ∑ i : Fin r, ∑ j : Fin c, (X ch i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← rgbFlattenEquiv_inner]
  refine Finset.sum_congr rfl fun ch _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

end Flattening

/-! ### Valid Output Dimension Characterizations and Strided 2D Convolution -/

section ValidBounds

/-- Exact valid strided 1D output-dimension bound (`manuscript.tex:392`): for `0 < k ≤ n`,
`0 < s`, and `o = (n - k) / s + 1`, every index `α : Fin o` satisfies `α.1 * s + k ≤ n`. -/
theorem conv2D_valid_bound {n k s o : ℕ} (hk : 0 < k) (hs : 0 < s) (hkn : k ≤ n)
    (ho : o = (n - k) / s + 1) (α : Fin o) : α.1 * s + k ≤ n := by
  have hle : α.1 ≤ (n - k) / s := by omega
  have hmul : α.1 * s ≤ n - k := (Nat.le_div_iff_mul_le hs).1 hle
  have hk1 : 1 ≤ k := hk
  omega

/-- Exact equivalence between the indexwise valid strided bound and
`oR = 0 ∨ (oR - 1) * sR + kR ≤ nR` (`manuscript.tex:392`). -/
theorem conv2D_valid_bound_iff_or {nR kR sR oR : ℕ} :
    (∀ α : Fin oR, α.1 * sR + kR ≤ nR) ↔ oR = 0 ∨ (oR - 1) * sR + kR ≤ nR := by
  cases oR with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, false_or]
    refine ⟨fun h ↦ h ⟨m, Nat.lt_succ_self m⟩, fun h α ↦ ?_⟩
    have hle : α.1 * sR ≤ m * sR := Nat.mul_le_mul_right sR (Nat.lt_succ_iff.1 α.isLt)
    omega

/-- Exact valid output dimension characterization (`manuscript.tex:392`): when `0 < sR` and
`kR ≤ nR`, `(∀ α : Fin oR, α.1 * sR + kR ≤ nR) ↔ oR ≤ (nR - kR) / sR + 1`. -/
theorem conv2D_valid_bound_iff {nR kR sR oR : ℕ} (hsR : 0 < sR) (hkR : kR ≤ nR) :
    (∀ α : Fin oR, α.1 * sR + kR ≤ nR) ↔ oR ≤ (nR - kR) / sR + 1 := by
  rw [conv2D_valid_bound_iff_or]
  cases oR with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, false_or, Nat.add_le_add_iff_right,
      Nat.le_div_iff_mul_le hsR]
    exact ⟨fun h ↦ Nat.le_sub_of_add_le h, fun h ↦ Nat.add_le_of_le_sub hkR h⟩

/-- Equivalence between `oR ≤ (nR - kR) / sR + 1` and `oR = 0 ∨ (oR - 1) * sR + kR ≤ nR`
when `0 < sR` and `kR ≤ nR`. -/
theorem conv2D_valid_bound_iff_le_and_or {nR kR sR oR : ℕ} (hsR : 0 < sR) (hkR : kR ≤ nR) :
    oR ≤ (nR - kR) / sR + 1 ↔ oR = 0 ∨ (oR - 1) * sR + kR ≤ nR :=
  (conv2D_valid_bound_iff hsR hkR).symm.trans conv2D_valid_bound_iff_or

end ValidBounds

section ValidConv2D

variable {nR nC kR kC sR sC oR oC : ℕ}
  (hR : ∀ α : Fin oR, α.1 * sR + kR ≤ nR) (hC : ∀ β : Fin oC, β.1 * sC + kC ≤ nC)
  (K : Matrix (Fin kR) (Fin kC) ℝ)

/-- Valid strided 2D Frobenius-product convolution of `P : Matrix (Fin nR) (Fin nC) ℝ` with `K`. -/
def conv2D (P : Matrix (Fin nR) (Fin nC) ℝ) : Matrix (Fin oR) (Fin oC) ℝ :=
  Matrix.of fun α β ↦ ∑ i : Fin kR, ∑ j : Fin kC,
    K i j * P ⟨α.1 * sR + i.1, by have := hR α; omega⟩ ⟨β.1 * sC + j.1, by have := hC β; omega⟩

@[simp] lemma conv2D_apply (P : Matrix (Fin nR) (Fin nC) ℝ) (α : Fin oR) (β : Fin oC) :
    conv2D hR hC K P α β = ∑ i : Fin kR, ∑ j : Fin kC,
      K i j * P ⟨α.1 * sR + i.1, by have := hR α; omega⟩ ⟨β.1 * sC + j.1, by have := hC β; omega⟩ :=
  rfl

/-- `conv2D` as a continuous linear map between matrix spaces. -/
def conv2DCLM : Matrix (Fin nR) (Fin nC) ℝ →L[ℝ] Matrix (Fin oR) (Fin oC) ℝ where
  toFun := conv2D hR hC K
  map_add' P Q := by ext α β; simp [conv2D_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r P := by
    ext α β; simp only [conv2D_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  cont := continuous_pi fun α ↦ continuous_pi fun β ↦ by
    change Continuous fun P : Matrix (Fin nR) (Fin nC) ℝ ↦ ∑ i : Fin kR, ∑ j : Fin kC,
      K i j * P ⟨α.1 * sR + i.1, by have := hR α; omega⟩ ⟨β.1 * sC + j.1, by have := hC β; omega⟩
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply _).comp (continuous_apply _))

@[simp] lemma conv2DCLM_apply (P : Matrix (Fin nR) (Fin nC) ℝ) :
    conv2DCLM hR hC K P = conv2D hR hC K P := rfl

/-- Flattened 2D convolution on `EuclideanSpace`. -/
def conv2DEuclid : EuclideanSpace ℝ (Fin (nR * nC)) →L[ℝ] EuclideanSpace ℝ (Fin (oR * oC)) :=
  (flattenMatrixEquiv oR oC).toContinuousLinearMap.comp
    ((conv2DCLM hR hC K).comp (flattenMatrixEquiv nR nC).symm.toContinuousLinearMap)

lemma conv2DEuclid_apply (x : EuclideanSpace ℝ (Fin (nR * nC))) :
    conv2DEuclid hR hC K x =
      flattenMatrixEquiv oR oC (conv2D hR hC K ((flattenMatrixEquiv nR nC).symm x)) := rfl

/-- Flattened linear 2D convolution is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_conv2DEuclid : ContDiff ℝ ⊤ (conv2DEuclid hR hC K) :=
  (conv2DEuclid hR hC K).contDiff

variable (b : EuclideanSpace ℝ (Fin (oR * oC)))

/-- Full 2D convolutional layer `x ↦ σ (conv2DEuclid x + b)` on Euclidean space. -/
def convLayerEuclid (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (nR * nC))) :
    EuclideanSpace ℝ (Fin (oR * oC)) :=
  WithLp.toLp 2 (fun idx ↦ σ ((conv2DEuclid hR hC K x + b) idx))

@[simp] lemma convLayerEuclid_apply (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (nR * nC)))
    (idx : Fin (oR * oC)) :
    convLayerEuclid hR hC K b σ x idx = σ ((conv2DEuclid hR hC K x + b) idx) := rfl

/-- A 2D convolutional layer with a `C^1` activation `σ` is `ContDiffOn ℝ 1` on any set `M`. -/
theorem contDiffOn_convLayerEuclid {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (M : Set (EuclideanSpace ℝ (Fin (nR * nC)))) :
    ContDiffOn ℝ 1 (convLayerEuclid hR hC K b σ) M :=
  contDiffOn_linearAct (conv2DEuclid hR hC K) b hσ M

/-- Directional derivative of `convLayerEuclid` at `x` along `v`. -/
theorem fderiv_convLayerEuclid_apply {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (x v : EuclideanSpace ℝ (Fin (nR * nC))) :
    fderiv ℝ (convLayerEuclid hR hC K b σ) x v =
      WithLp.toLp 2 (fun idx ↦
        deriv σ ((conv2DEuclid hR hC K x + b) idx) * conv2DEuclid hR hC K v idx) := by
  rw [show convLayerEuclid hR hC K b σ =
    fun u ↦ WithLp.toLp 2 (fun idx ↦ σ ((conv2DEuclid hR hC K u + b) idx)) from rfl,
    (hasFDerivAt_linearAct (conv2DEuclid hR hC K) b hσ x).fderiv]
  rfl

/-- Submersion criterion: if `conv2DEuclid` is surjective and `deriv σ` is nowhere vanishing,
then `convLayerEuclid` is a `C^1` submersion on every open subset `M`. -/
theorem isSubmersionOnOpen_convLayerEuclid {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hconv : Function.Surjective (conv2DEuclid hR hC K)) (hderiv : ∀ t : ℝ, deriv σ t ≠ 0)
    (M : Set (EuclideanSpace ℝ (Fin (nR * nC)))) :
    IsSubmersionOnOpen M (convLayerEuclid hR hC K b σ) :=
  isSubmersionOnOpen_linearAct (conv2DEuclid hR hC K) b hσ hconv hderiv M

/-- Pullback `Manifold.SingularRiemannianMetric` of the Euclidean metric along
`convLayerEuclid` on `U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))`. -/
def convLayerPullbackMetric {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (nR * nC))) 0 U :=
  pullbackFromAmbient U (convLayerEuclid hR hC K b σ)
    (by simpa using contDiffOn_convLayerEuclid hR hC K b hσ U)
    (ofEuclidean (EuclideanSpace ℝ (Fin (oR * oC))) 0)

@[simp] lemma convLayerPullbackMetric_form {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) (p : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (nR * nC))) p) :
    (convLayerPullbackMetric hR hC K b hσ U).form p v w =
      inner ℝ (fderiv ℝ (convLayerEuclid hR hC K b σ) p.1 (tangentToAmbient p v))
        (fderiv ℝ (convLayerEuclid hR hC K b σ) p.1 (tangentToAmbient p w)) := by
  rw [convLayerPullbackMetric, pullbackFromAmbient_ofEuclidean_form]

/-- Membership characterization for the null subspace of `convLayerPullbackMetric`. -/
theorem mem_nullSubspace_convLayerPullbackMetric_iff {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (nR * nC))) p) :
    v ∈ (convLayerPullbackMetric hR hC K b hσ U).nullSubspace p ↔
      fderiv ℝ (convLayerEuclid hR hC K b σ) p.1 (tangentToAmbient p v) = 0 :=
  mem_nullSubspace_pullbackFromAmbient_iff U (convLayerEuclid hR hC K b σ)
    (by simpa using contDiffOn_convLayerEuclid hR hC K b hσ U)
    (ofEuclidean (EuclideanSpace ℝ (Fin (oR * oC))) 0) (isPosDef_ofEuclidean 0) p v

/-- The null subspace of `convLayerPullbackMetric` at `p` identifies via `tangentToAmbient p`
with `Ker(D(convLayerEuclid)_{p.1})`. -/
theorem nullSubspace_convLayerPullbackMetric_eq_ker_fderiv {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) (p : U) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((convLayerPullbackMetric hR hC K b hσ U).nullSubspace p) =
      (fderiv ℝ (convLayerEuclid hR hC K b σ) p.1).ker :=
  nullSubspace_pullbackFromAmbient_eq_ker_fderiv U (convLayerEuclid hR hC K b σ)
    (by simpa using contDiffOn_convLayerEuclid hR hC K b hσ U)
    (ofEuclidean (EuclideanSpace ℝ (Fin (oR * oC))) 0) (isPosDef_ofEuclidean 0) p

end ValidConv2D

/-! ### Bridges to Canonical `PaperLib` Convolutional Layer Carriers -/

section StridedConv2DBridges

variable {nR nC kR kC sR sC oR oC : ℕ}

/-- Bridge from valid strided 2D convolution `conv2D` to `NeuralNetwork.StridedConv2DLayer`. -/
def conv2DToStridedLayer (K : Matrix (Fin kR) (Fin kC) ℝ) :
    NeuralNetwork.StridedConv2DLayer 1 1 nR nC kR kC 0 0 sR sC oR oC where
  weight _ _ := K
  bias := 0

@[simp] lemma conv2DToStridedLayer_weight (K : Matrix (Fin kR) (Fin kC) ℝ) (o c : Fin 1) :
    (conv2DToStridedLayer (nR := nR) (nC := nC) (sR := sR) (sC := sC) (oR := oR) (oC := oC)
      K).weight o c = K := rfl

@[simp] lemma conv2DToStridedLayer_bias (K : Matrix (Fin kR) (Fin kC) ℝ) :
    (conv2DToStridedLayer (nR := nR) (nC := nC) (sR := sR) (sC := sC) (oR := oR) (oC := oC)
      K).bias = 0 := rfl

/-- Evaluating `conv2DToStridedLayer K` on a single-channel matrix `P` agrees with `conv2D`. -/
theorem conv2DToStridedLayer_eval (hR : ∀ α : Fin oR, α.1 * sR + kR ≤ nR)
    (hC : ∀ β : Fin oC, β.1 * sC + kC ≤ nC)
    (K : Matrix (Fin kR) (Fin kC) ℝ) (P : Matrix (Fin nR) (Fin nC) ℝ) :
    (conv2DToStridedLayer (nR := nR) (nC := nC) (sR := sR) (sC := sC) (oR := oR) (oC := oC)
      K).eval (fun _ ↦ P) 0 = conv2D hR hC K P := by
  ext α β
  rw [NeuralNetwork.StridedConv2DLayer.eval_apply, conv2D_apply]
  simp only [conv2DToStridedLayer_weight, conv2DToStridedLayer_bias, Fin.sum_univ_one,
    Pi.zero_apply, add_zero, Nat.cast_zero, sub_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcommR : (sR : ℤ) * (α.1 : ℤ) = (α.1 : ℤ) * (sR : ℤ) := mul_comm _ _
  have hcommC : (sC : ℤ) * (β.1 : ℤ) = (β.1 : ℤ) * (sC : ℤ) := mul_comm _ _
  have hi₀ : (0 : ℤ) ≤ (sR : ℤ) * (α.1 : ℤ) + (i.1 : ℤ) := by positivity
  have hi₁ : (sR : ℤ) * (α.1 : ℤ) + (i.1 : ℤ) < (nR : ℤ) := by
    have := hR α; have := i.isLt; omega
  have hj₀ : (0 : ℤ) ≤ (sC : ℤ) * (β.1 : ℤ) + (j.1 : ℤ) := by positivity
  have hj₁ : (sC : ℤ) * (β.1 : ℤ) + (j.1 : ℤ) < (nC : ℤ) := by
    have := hC β; have := j.isLt; omega
  rw [NeuralNetwork.intZeroPad2D_of_inBounds P hi₀ hi₁ hj₀ hj₁]
  congr 2 <;> exact Fin.ext (by
    dsimp; rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, Nat.mul_comm])

/-- Bridge from a 2D convolution kernel `K` to `NeuralNetwork.Conv2DLayer 1 1 kR kC`. -/
def conv2DToConv2DLayer (K : Matrix (Fin kR) (Fin kC) ℝ) :
    NeuralNetwork.Conv2DLayer 1 1 kR kC :=
  (conv2DToStridedLayer (nR := 0) (nC := 0) (sR := 1) (sC := 1) (oR := 0) (oC := 0)
    K).toConv2DLayer

/-- Unit-stride valid evaluation of `conv2DToConv2DLayer K` agrees entrywise with `conv2D`. -/
theorem conv2DToConv2DLayer_validEval
    (hR : ∀ α : Fin (NeuralNetwork.validOutDim nR kR), α.1 * 1 + kR ≤ nR)
    (hC : ∀ β : Fin (NeuralNetwork.validOutDim nC kC), β.1 * 1 + kC ≤ nC)
    (K : Matrix (Fin kR) (Fin kC) ℝ) (P : Matrix (Fin nR) (Fin nC) ℝ)
    (α : Fin (NeuralNetwork.validOutDim nR kR))
    (β : Fin (NeuralNetwork.validOutDim nC kC)) :
    (conv2DToConv2DLayer K).validEval
        (NeuralNetwork.feature2DPixelEquiv 1 nR nC (fun _ ↦ P)) α β 0 =
      conv2D hR hC K P α β := by
  rw [NeuralNetwork.Conv2DLayer.validEval_eq_stridedEval,
    NeuralNetwork.feature2DPixelEquiv_apply]
  have hstr : (conv2DToConv2DLayer K).toStridedLayer nR nC 0 0 1 1
      (NeuralNetwork.validOutDim nR kR) (NeuralNetwork.validOutDim nC kC) =
      conv2DToStridedLayer (nR := nR) (nC := nC) (sR := 1) (sC := 1)
        (oR := NeuralNetwork.validOutDim nR kR) (oC := NeuralNetwork.validOutDim nC kC) K := by
    rw [conv2DToConv2DLayer, NeuralNetwork.Conv2DLayer.toStridedLayer_def,
      NeuralNetwork.StridedConv2DLayer.toConv2DLayer_def]
    rfl
  rw [hstr, conv2DToStridedLayer_eval hR hC]

end StridedConv2DBridges

/-! ### Zero-Padded 2D Convolution and Pullback Metrics (`manuscript.tex:392`) -/

section ZeroPaddedConv2D

variable {nR nC kR kC : ℕ}

/-- Symmetric zero-padding of `P : Matrix (Fin nR) (Fin nC) ℝ` by border `(padR, padC)`. -/
def zeroPad (padR padC : ℕ) (P : Matrix (Fin nR) (Fin nC) ℝ) :
    Matrix (Fin (nR + 2 * padR)) (Fin (nC + 2 * padC)) ℝ :=
  Matrix.of fun r c ↦
    NeuralNetwork.intZeroPad2D P ((r.1 : ℤ) - (padR : ℤ)) ((c.1 : ℤ) - (padC : ℤ))

@[simp] lemma zeroPad_apply (padR padC : ℕ) (P : Matrix (Fin nR) (Fin nC) ℝ)
    (r : Fin (nR + 2 * padR)) (c : Fin (nC + 2 * padC)) :
    zeroPad padR padC P r c =
      NeuralNetwork.intZeroPad2D P ((r.1 : ℤ) - (padR : ℤ)) ((c.1 : ℤ) - (padC : ℤ)) := rfl

lemma zeroPad_interior (padR padC : ℕ) (P : Matrix (Fin nR) (Fin nC) ℝ)
    (i : Fin nR) (j : Fin nC) :
    zeroPad padR padC P ⟨padR + i.1, by omega⟩ ⟨padC + j.1, by omega⟩ = P i j := by
  rw [zeroPad_apply, show ((padR + i.1 : ℕ) : ℤ) - (padR : ℤ) = (i.1 : ℤ) by omega,
    show ((padC + j.1 : ℕ) : ℤ) - (padC : ℤ) = (j.1 : ℤ) by omega,
    NeuralNetwork.intZeroPad2D_natCast]

/-- Dimension-preserving zero-padded unit-stride 2D convolution (`manuscript.tex:392`). -/
def zeroPadConv2D (padR padC : ℕ) (K : Matrix (Fin kR) (Fin kC) ℝ)
    (P : Matrix (Fin nR) (Fin nC) ℝ) : Matrix (Fin nR) (Fin nC) ℝ :=
  Matrix.of fun α β ↦ ∑ i : Fin kR, ∑ j : Fin kC,
    K i j * NeuralNetwork.intZeroPad2D P
      ((α.1 : ℤ) + (i.1 : ℤ) - (padR : ℤ)) ((β.1 : ℤ) + (j.1 : ℤ) - (padC : ℤ))

@[simp] lemma zeroPadConv2D_apply (padR padC : ℕ) (K : Matrix (Fin kR) (Fin kC) ℝ)
    (P : Matrix (Fin nR) (Fin nC) ℝ) (α : Fin nR) (β : Fin nC) :
    zeroPadConv2D padR padC K P α β = ∑ i : Fin kR, ∑ j : Fin kC,
      K i j * NeuralNetwork.intZeroPad2D P
        ((α.1 : ℤ) + (i.1 : ℤ) - (padR : ℤ)) ((β.1 : ℤ) + (j.1 : ℤ) - (padC : ℤ)) := rfl

/-- `zeroPadConv2D` agrees with valid unit-stride `conv2D` applied to `zeroPad padR padC P`. -/
theorem zeroPadConv2D_eq_conv2D_zeroPad (padR padC : ℕ)
    (hR : ∀ α : Fin nR, α.1 * 1 + kR ≤ nR + 2 * padR)
    (hC : ∀ β : Fin nC, β.1 * 1 + kC ≤ nC + 2 * padC)
    (K : Matrix (Fin kR) (Fin kC) ℝ) (P : Matrix (Fin nR) (Fin nC) ℝ) :
    zeroPadConv2D padR padC K P = conv2D hR hC K (zeroPad padR padC P) := by
  ext α β; simp only [zeroPadConv2D_apply, conv2D_apply, zeroPad_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2 <;> omega

/-- `zeroPadConv2D` as a continuous linear endomorphism on `Matrix (Fin nR) (Fin nC) ℝ`. -/
def zeroPadConv2DCLM (padR padC : ℕ) (K : Matrix (Fin kR) (Fin kC) ℝ) :
    Matrix (Fin nR) (Fin nC) ℝ →L[ℝ] Matrix (Fin nR) (Fin nC) ℝ where
  toFun := zeroPadConv2D padR padC K
  map_add' P Q := by
    ext α β
    simp [zeroPadConv2D_apply, NeuralNetwork.intZeroPad2D_add, mul_add, Finset.sum_add_distrib]
  map_smul' r P := by
    ext α β; simp only [zeroPadConv2D_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      NeuralNetwork.intZeroPad2D_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  cont := continuous_pi fun α ↦ continuous_pi fun β ↦ by
    change Continuous fun P : Matrix (Fin nR) (Fin nC) ℝ ↦ ∑ i : Fin kR, ∑ j : Fin kC,
      K i j * NeuralNetwork.intZeroPad2D P
        ((α.1 : ℤ) + (i.1 : ℤ) - (padR : ℤ)) ((β.1 : ℤ) + (j.1 : ℤ) - (padC : ℤ))
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (NeuralNetwork.continuous_intZeroPad2D _ _)

@[simp] lemma zeroPadConv2DCLM_apply (padR padC : ℕ) (K : Matrix (Fin kR) (Fin kC) ℝ)
    (P : Matrix (Fin nR) (Fin nC) ℝ) :
    zeroPadConv2DCLM padR padC K P = zeroPadConv2D padR padC K P := rfl

/-- Flattened dimension-preserving zero-padded 2D convolution on `EuclideanSpace`. -/
def zeroPadConv2DEuclid (padR padC : ℕ) (K : Matrix (Fin kR) (Fin kC) ℝ) :
    EuclideanSpace ℝ (Fin (nR * nC)) →L[ℝ] EuclideanSpace ℝ (Fin (nR * nC)) :=
  (flattenMatrixEquiv nR nC).toContinuousLinearMap.comp
    ((zeroPadConv2DCLM padR padC K).comp (flattenMatrixEquiv nR nC).symm.toContinuousLinearMap)

lemma zeroPadConv2DEuclid_apply (padR padC : ℕ) (K : Matrix (Fin kR) (Fin kC) ℝ)
    (x : EuclideanSpace ℝ (Fin (nR * nC))) :
    zeroPadConv2DEuclid padR padC K x =
      flattenMatrixEquiv nR nC (zeroPadConv2D padR padC K ((flattenMatrixEquiv nR nC).symm x)) :=
  rfl

variable (padR padC : ℕ) (K : Matrix (Fin kR) (Fin kC) ℝ)
  (b : EuclideanSpace ℝ (Fin (nR * nC)))

/-- Full zero-padded 2D convolutional layer `x ↦ σ (zeroPadConv2DEuclid x + b)`. -/
def zeroPadConvLayerEuclid (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (nR * nC))) :
    EuclideanSpace ℝ (Fin (nR * nC)) :=
  WithLp.toLp 2 (fun idx ↦ σ ((zeroPadConv2DEuclid padR padC K x + b) idx))

@[simp] lemma zeroPadConvLayerEuclid_apply (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (nR * nC))) (idx : Fin (nR * nC)) :
    zeroPadConvLayerEuclid padR padC K b σ x idx =
      σ ((zeroPadConv2DEuclid padR padC K x + b) idx) := rfl

/-- A zero-padded 2D convolutional layer with a `C^1` activation `σ` is `ContDiffOn ℝ 1`. -/
theorem contDiffOn_zeroPadConvLayerEuclid {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (M : Set (EuclideanSpace ℝ (Fin (nR * nC)))) :
    ContDiffOn ℝ 1 (zeroPadConvLayerEuclid padR padC K b σ) M :=
  contDiffOn_linearAct (zeroPadConv2DEuclid padR padC K) b hσ M

/-- Submersion criterion for `zeroPadConvLayerEuclid`. -/
theorem isSubmersionOnOpen_zeroPadConvLayerEuclid {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hconv : Function.Surjective (zeroPadConv2DEuclid (nR := nR) (nC := nC) padR padC K))
    (hderiv : ∀ t : ℝ, deriv σ t ≠ 0) (M : Set (EuclideanSpace ℝ (Fin (nR * nC)))) :
    IsSubmersionOnOpen M (zeroPadConvLayerEuclid padR padC K b σ) :=
  isSubmersionOnOpen_linearAct (zeroPadConv2DEuclid padR padC K) b hσ hconv hderiv M

/-- Pullback `Manifold.SingularRiemannianMetric` along `zeroPadConvLayerEuclid`. -/
def zeroPadConvLayerPullbackMetric {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC)))) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (nR * nC))) 0 U :=
  pullbackFromAmbient U (zeroPadConvLayerEuclid padR padC K b σ)
    (by simpa using contDiffOn_zeroPadConvLayerEuclid padR padC K b hσ U)
    (ofEuclidean (EuclideanSpace ℝ (Fin (nR * nC))) 0)

/-- The null subspace of `zeroPadConvLayerPullbackMetric` at `p` identifies via
`tangentToAmbient p` with `Ker(D(zeroPadConvLayerEuclid)_{p.1})`. -/
theorem nullSubspace_zeroPadConvLayerPullbackMetric_eq_ker_fderiv {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (nR * nC))))
    (p : U) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((zeroPadConvLayerPullbackMetric padR padC K b hσ U).nullSubspace p) =
      (fderiv ℝ (zeroPadConvLayerEuclid padR padC K b σ) p.1).ker :=
  nullSubspace_pullbackFromAmbient_eq_ker_fderiv U (zeroPadConvLayerEuclid padR padC K b σ)
    (by simpa using contDiffOn_zeroPadConvLayerEuclid padR padC K b hσ U)
    (ofEuclidean (EuclideanSpace ℝ (Fin (nR * nC))) 0) (isPosDef_ofEuclidean 0) p

end ZeroPaddedConv2D

/-! ### Multi-Channel RGB 2D Convolution and Pullback Metrics (`manuscript.tex:438`) -/

section RGBConv2D

variable {nR nC kR kC sR sC oR oC : ℕ}
  (hR : ∀ α : Fin oR, α.1 * sR + kR ≤ nR) (hC : ∀ β : Fin oC, β.1 * sC + kC ≤ nC)
  (K : Fin 3 → Matrix (Fin kR) (Fin kC) ℝ)

/-- Multi-channel RGB 2D convolution summing channelwise convolutions (`manuscript.tex:438`). -/
def conv2DRGB (X : Fin 3 → Matrix (Fin nR) (Fin nC) ℝ) : Matrix (Fin oR) (Fin oC) ℝ :=
  ∑ ch : Fin 3, conv2D hR hC (K ch) (X ch)

@[simp] lemma conv2DRGB_apply (X : Fin 3 → Matrix (Fin nR) (Fin nC) ℝ) (α : Fin oR) (β : Fin oC) :
    conv2DRGB hR hC K X α β = ∑ ch : Fin 3, conv2D hR hC (K ch) (X ch) α β := by
  simp only [conv2DRGB, Matrix.sum_apply]

/-- Flattened 3-channel RGB 2D convolution on `EuclideanSpace` (`manuscript.tex:438`). -/
def conv2DRGBEuclid :
    EuclideanSpace ℝ (Fin (3 * (nR * nC))) →L[ℝ] EuclideanSpace ℝ (Fin (oR * oC)) :=
  ∑ ch : Fin 3, (conv2DEuclid hR hC (K ch)).comp
    (((WithLp.linearEquiv 2 ℝ (Fin (nR * nC) → ℝ)).symm.toLinearMap.comp
      (({ toFun := fun (v : EuclideanSpace ℝ (Fin (3 * (nR * nC)))) k ↦
            v (flattenIndex 3 (nR * nC) (ch, k))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl } :
          EuclideanSpace ℝ (Fin (3 * (nR * nC))) →ₗ[ℝ] (Fin (nR * nC) → ℝ)))).toContinuousLinearMap)

lemma conv2DRGBEuclid_apply (x : EuclideanSpace ℝ (Fin (3 * (nR * nC)))) :
    conv2DRGBEuclid hR hC K x =
      flattenMatrixEquiv oR oC (conv2DRGB hR hC K ((rgbFlattenEquiv nR nC).symm x)) := by
  ext idx
  simp only [conv2DRGBEuclid, FunLike.coe_sum, Finset.sum_apply]
  simp only [flattenMatrixEquiv_apply_symm, conv2DRGB_apply, Fin.sum_univ_three, PiLp.add_apply]
  rfl

/-- If at least one RGB channel's convolution operator is surjective, `conv2DRGBEuclid` is
surjective (`manuscript.tex:438`). -/
theorem surjective_conv2DRGBEuclid_of_channel
    (hconv : ∃ ch : Fin 3, Function.Surjective (conv2DEuclid hR hC (K ch))) :
    Function.Surjective (conv2DRGBEuclid hR hC K) := by
  obtain ⟨ch₀, hch₀⟩ := hconv
  intro y
  obtain ⟨v₀, hv₀⟩ := hch₀ y
  let V : Fin 3 → Matrix (Fin nR) (Fin nC) ℝ :=
    fun ch ↦ if ch = ch₀ then (flattenMatrixEquiv nR nC).symm v₀ else 0
  refine ⟨rgbFlattenEquiv nR nC V, ?_⟩
  rw [conv2DRGBEuclid_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hV : conv2DRGB hR hC K V = conv2D hR hC (K ch₀) ((flattenMatrixEquiv nR nC).symm v₀) := by
    ext α β
    rw [conv2DRGB_apply, Finset.sum_eq_single ch₀]
    · simp [V]
    · intro ch _ hne
      simp [V, hne, conv2D_apply]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hV, ← conv2DEuclid_apply]
  exact hv₀

variable (b : EuclideanSpace ℝ (Fin (oR * oC)))

/-- Full RGB 2D convolutional layer `x ↦ σ (conv2DRGBEuclid x + b)` on `ℝ^{3 * nR * nC}`. -/
def convLayerRGBEuclid (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (3 * (nR * nC)))) :
    EuclideanSpace ℝ (Fin (oR * oC)) :=
  WithLp.toLp 2 (fun idx ↦ σ ((conv2DRGBEuclid hR hC K x + b) idx))

@[simp] lemma convLayerRGBEuclid_apply (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (3 * (nR * nC)))) (idx : Fin (oR * oC)) :
    convLayerRGBEuclid hR hC K b σ x idx = σ ((conv2DRGBEuclid hR hC K x + b) idx) := rfl

/-- An RGB 2D convolutional layer with `C^1` activation `σ` is `ContDiffOn ℝ 1` on any set `M`. -/
theorem contDiffOn_convLayerRGBEuclid {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (M : Set (EuclideanSpace ℝ (Fin (3 * (nR * nC))))) :
    ContDiffOn ℝ 1 (convLayerRGBEuclid hR hC K b σ) M :=
  contDiffOn_linearAct (conv2DRGBEuclid hR hC K) b hσ M

/-- RGB submersion criterion (`manuscript.tex:438`): if at least one channel's `conv2DEuclid` is
surjective and `deriv σ` is nowhere zero, `convLayerRGBEuclid` is a `C^1` submersion on `M`. -/
theorem isSubmersionOnOpen_convLayerRGBEuclid {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hconv : ∃ ch : Fin 3, Function.Surjective (conv2DEuclid hR hC (K ch)))
    (hderiv : ∀ t : ℝ, deriv σ t ≠ 0)
    (M : Set (EuclideanSpace ℝ (Fin (3 * (nR * nC))))) :
    IsSubmersionOnOpen M (convLayerRGBEuclid hR hC K b σ) :=
  isSubmersionOnOpen_linearAct (conv2DRGBEuclid hR hC K) b hσ
    (surjective_conv2DRGBEuclid_of_channel hR hC K hconv) hderiv M

/-- Pullback `Manifold.SingularRiemannianMetric` along `convLayerRGBEuclid`. -/
def convLayerRGBPullbackMetric {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (3 * (nR * nC))))) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * (nR * nC)))) 0 U :=
  pullbackFromAmbient U (convLayerRGBEuclid hR hC K b σ)
    (by simpa using contDiffOn_convLayerRGBEuclid hR hC K b hσ U)
    (ofEuclidean (EuclideanSpace ℝ (Fin (oR * oC))) 0)

/-- The null subspace of `convLayerRGBPullbackMetric` at `p` identifies via `tangentToAmbient p`
with `Ker(D(convLayerRGBEuclid)_{p.1})`. -/
theorem nullSubspace_convLayerRGBPullbackMetric_eq_ker_fderiv {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (3 * (nR * nC))))) (p : U) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((convLayerRGBPullbackMetric hR hC K b hσ U).nullSubspace p) =
      (fderiv ℝ (convLayerRGBEuclid hR hC K b σ) p.1).ker :=
  nullSubspace_pullbackFromAmbient_eq_ker_fderiv U (convLayerRGBEuclid hR hC K b σ)
    (by simpa using contDiffOn_convLayerRGBEuclid hR hC K b hσ U)
    (ofEuclidean (EuclideanSpace ℝ (Fin (oR * oC))) 0) (isPosDef_ofEuclidean 0) p

end RGBConv2D

/-! ### Concrete `fig:convolution` Witness and Pullback Null Subspace (`manuscript.tex:393-433`) -/

section ConvFigWitness

/-- `5 × 5` monochromatic input matrix `P` from `fig:convolution`. -/
def convFigP : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 4, 0, 1; 3, 1, 0, 0, 2; 7, 1, 1, 0, 3; 8, 1, 5, 0, 0; 5, 2, 0, 0, 0]

/-- `3 × 3` identity convolution kernel `K` from `fig:convolution`. -/
def convFigK : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]

lemma convFig_hR : ∀ α : Fin 2, α.1 * 2 + 3 ≤ 5 := by intro α; fin_cases α <;> decide
lemma convFig_hC : ∀ β : Fin 2, β.1 * 2 + 3 ≤ 5 := by intro β; fin_cases β <;> decide

/-- Verification of `convFigP * convFigK = !![3, 7; 8, 1]` from `fig:convolution`. -/
theorem convFig_eval : conv2D convFig_hR convFig_hC convFigK convFigP = !![3, 7; 8, 1] := by
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp [conv2D_apply, convFigP, convFigK, Fin.sum_univ_three] <;> norm_num

/-- Surjectivity of the flattened `5 × 5 → 2 × 2` convolution operator with `convFigK`. -/
theorem convFig_conv2DEuclid_surjective :
    Function.Surjective (conv2DEuclid convFig_hR convFig_hC convFigK) := by
  intro y
  let Y := (flattenMatrixEquiv 2 2).symm y
  let P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then Y 0 0 else if i = 1 ∧ j = 3 then Y 0 1
    else if i = 3 ∧ j = 1 then Y 1 0 else if i = 3 ∧ j = 3 then Y 1 1 else 0
  refine ⟨flattenMatrixEquiv 5 5 P, ?_⟩
  rw [conv2DEuclid_apply, ContinuousLinearEquiv.symm_apply_apply]
  apply (flattenMatrixEquiv 2 2).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  ext α β
  fin_cases α <;> fin_cases β <;> simp [P, conv2D_apply, convFigK, Fin.sum_univ_three, Y]

/-- With sigmoid activation, `fig:convolution` yields a genuine global `C^1` submersion. -/
theorem convFig_isSubmersionOnOpen (b : EuclideanSpace ℝ (Fin (2 * 2))) :
    IsSubmersionOnOpen Set.univ
      (convLayerEuclid convFig_hR convFig_hC convFigK b Real.sigmoid) := by
  refine isSubmersionOnOpen_convLayerEuclid convFig_hR convFig_hC convFigK b
    (contDiff_sigmoid.of_le le_top) convFig_conv2DEuclid_surjective (fun t ↦ ?_) Set.univ
  rw [(Real.hasDerivAt_sigmoid t).deriv]
  exact (mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))).ne'

/-- Pullback singular Riemannian metric induced by the `fig:convolution` sigmoid convolutional
layer on `ℝ²⁵`. -/
def convFigPullbackMetric (b : EuclideanSpace ℝ (Fin (2 * 2))) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (5 * 5))) 0
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (5 * 5)))) :=
  convLayerPullbackMetric convFig_hR convFig_hC convFigK b (contDiff_sigmoid.of_le le_top) ⊤

/-- Explicit nonzero perturbation supported at entry `(0, 1)` of the `5 × 5` input matrix,
annihilated by `conv2DEuclid convFig_hR convFig_hC convFigK`. -/
def convFigNullVec : EuclideanSpace ℝ (Fin (5 * 5)) :=
  flattenMatrixEquiv 5 5 (Matrix.single 0 1 1)

theorem convFigNullVec_ne_zero : convFigNullVec ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (5 * 5)) ↦ v (flattenIndex 5 5 (0, 1))) h0
  rw [convFigNullVec, flattenMatrixEquiv_apply, Matrix.single_apply] at h1
  simp at h1

private lemma convFig_conv2DEuclid_nullVec :
    conv2DEuclid convFig_hR convFig_hC convFigK convFigNullVec = 0 := by
  rw [convFigNullVec, conv2DEuclid_apply, ContinuousLinearEquiv.symm_apply_apply]
  apply (flattenMatrixEquiv 2 2).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, map_zero]
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp [conv2D_apply, convFigK, Matrix.single_apply, Fin.sum_univ_three]

/-- Concrete witness (`fig:convolution`, `manuscript.tex:393-433`): at every point `p`, the
pullback metric of `convLayerEuclid` on `convFig` admits an explicit nonzero null tangent vector. -/
theorem convFig_pullbackMetric_nontrivial_nullSubspace (b : EuclideanSpace ℝ (Fin (2 * 2)))
    (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (5 * 5))))) :
    ∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (5 * 5))) p,
      v ≠ 0 ∧ v ∈ (convFigPullbackMetric b).nullSubspace p := by
  refine ⟨(tangentToAmbient p).symm convFigNullVec,
    fun h0 ↦ convFigNullVec_ne_zero (by simpa using congrArg (tangentToAmbient p) h0), ?_⟩
  rw [convFigPullbackMetric, mem_nullSubspace_convLayerPullbackMetric_iff,
    ContinuousLinearEquiv.apply_symm_apply,
    fderiv_convLayerEuclid_apply convFig_hR convFig_hC convFigK b
      (contDiff_sigmoid.of_le le_top) p.1 convFigNullVec,
    convFig_conv2DEuclid_nullVec]
  ext idx; simp

/-- Because `convFigPullbackMetric b` has a nontrivial null subspace at `convFigP`, it is not
positive definite. -/
theorem convFig_pullbackMetric_not_isPosDef (b : EuclideanSpace ℝ (Fin (2 * 2))) :
    ¬ (convFigPullbackMetric b).IsPosDef := by
  rw [Manifold.SingularRiemannianMetric.isPosDef_iff_nullSubspace_eq_bot]
  push Not
  let p₀ : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (5 * 5)))) :=
    ⟨flattenMatrixEquiv 5 5 convFigP, trivial⟩
  obtain ⟨v, hv0, hvmem⟩ := convFig_pullbackMetric_nontrivial_nullSubspace b p₀
  exact ⟨p₀, fun hbot ↦ hv0 (by simpa [hbot] using hvmem)⟩

end ConvFigWitness

end

end Papers.arxiv_2404_06104
