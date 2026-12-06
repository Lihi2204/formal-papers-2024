module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nived Rajaraman, Marco Bondaschi, Kannan
   Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva, "Transformers on Markov Data: Constant
   Depth Suffices", arXiv:2407.17686 (v1), https://arxiv.org/abs/2407.17686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17686.ConstantDepth

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Half-Space Antipodal Primitives for Standard Pre-LN Transformers

This module provides the antipodal subspace lifting primitives, block layout, `k = 0` exact
construction, 3-layer high-temperature parameter family (`stdConstDepthModel`), and ideal
softmax limit lemmas supporting Section 5 of `arXiv:2407.17686v1` (`constant-depth.tex:6`,
`main.tex:476-535`) for the standard Pre-LN `Figure 1` architecture (`StandardTransformer`).
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Antipodal Subspace and Half-Space Lifting Primitives -/

lemma antipodalVec_add {d₀ : ℕ} (u v : Fin d₀ → ℝ) :
    antipodalVec (u + v) = antipodalVec u + antipodalVec v := by
  ext a
  by_cases ha : a.val < d₀
  · simp [antipodalVec_def, ha]
  · simp [antipodalVec_def, ha]; ring

lemma antipodalVec_smul {d₀ : ℕ} (c : ℝ) (v : Fin d₀ → ℝ) :
    antipodalVec (c • v) = c • antipodalVec v := by
  ext a
  by_cases ha : a.val < d₀
  · simp [antipodalVec_def, ha]
  · simp [antipodalVec_def, ha]

lemma antipodalVec_zero {d₀ : ℕ} :
    antipodalVec (0 : Fin d₀ → ℝ) = 0 := by
  ext a
  by_cases ha : a.val < d₀ <;> simp [antipodalVec_def, ha]

lemma antipodalVec_sum {d₀ : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d₀ → ℝ) :
    antipodalVec (∑ i ∈ s, f i) = ∑ i ∈ s, antipodalVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [antipodalVec_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, antipodalVec_add, ih]

/-- Half-space normalization map induced by zero-epsilon coordinatewise layer normalization on
antipodal vectors `(v, -v) ∈ ℝ^{2 d₀}`. -/
noncomputable def stdHalfLN {d₀ : ℕ} (v : Fin d₀ → ℝ) : Fin d₀ → ℝ :=
  (Real.sqrt (d₀ : ℝ) * ‖WithLp.toLp 2 v‖⁻¹) • v

lemma stdHalfLN_smul_pos {d₀ : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin d₀ → ℝ) :
    stdHalfLN (c • v) = stdHalfLN v := by
  rw [stdHalfLN, stdHalfLN, show WithLp.toLp 2 (c • v) = c • WithLp.toLp 2 v from rfl,
    norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev]
  ext a
  simp only [Pi.smul_apply, smul_eq_mul]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuousAt_stdHalfLN {d₀ : ℕ} {v₀ : Fin d₀ → ℝ} (hv₀ : v₀ ≠ 0) :
    ContinuousAt (stdHalfLN (d₀ := d₀)) v₀ := by
  have hnorm_pos : 0 < ‖WithLp.toLp 2 v₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv₀ (funext fun i ↦ congr_fun ((WithLp.toLp_eq_zero 2).mp h0) i)
  have hnorm_eq : (fun v : Fin d₀ → ℝ ↦ ‖WithLp.toLp 2 v‖) =
      fun v ↦ Real.sqrt (∑ i : Fin d₀, ‖v i‖ ^ 2) := by
    ext v; rw [EuclideanSpace.norm_eq]
  have hnorm : Continuous (fun v : Fin d₀ → ℝ ↦ ‖WithLp.toLp 2 v‖) := by
    rw [hnorm_eq]
    exact Continuous.sqrt (continuous_sum_finset _ _ fun i _ ↦ (continuous_apply i).norm.pow 2)
  refine continuousAt_pi.mpr fun i ↦ ?_
  exact ((continuousAt_const.mul (hnorm.continuousAt.inv₀ hnorm_pos.ne')).mul
    (continuous_apply i).continuousAt)

lemma layerNorm_zero_antipodalVec_eq {d₀ : ℕ} {v : Fin d₀ → ℝ} (hv : v ≠ 0) :
    NeuralNetwork.layerNorm 0 1 0 (antipodalVec v) = antipodalVec (stdHalfLN v) := by
  have hnorm_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv (funext fun i ↦ congr_fun ((WithLp.toLp_eq_zero 2).mp h0) i)
  have hvar : NeuralNetwork.coordVar (antipodalVec v) = ‖WithLp.toLp 2 v‖ ^ 2 / (d₀ : ℝ) :=
    coordVar_antipodalVec v
  have hsqrt_var :
      Real.sqrt (NeuralNetwork.coordVar (antipodalVec v) + 0) =
        ‖WithLp.toLp 2 v‖ / Real.sqrt (d₀ : ℝ) := by
    rw [add_zero, hvar, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le]
  ext a
  rw [NeuralNetwork.layerNorm_apply, coordMean_antipodalVec, hsqrt_var]
  by_cases ha : a.val < d₀
  · have ha' : a = ⟨(⟨a.val, ha⟩ : Fin d₀).val, by omega⟩ := Fin.ext rfl
    rw [ha', antipodalVec_apply_left, antipodalVec_apply_left]
    simp only [Pi.one_apply, Pi.zero_apply, sub_zero, one_mul, add_zero, stdHalfLN, Pi.smul_apply,
      smul_eq_mul]
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    ring
  · have ha' : a = ⟨d₀ + (⟨a.val - d₀, by omega⟩ : Fin d₀).val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha', antipodalVec_apply_right, antipodalVec_apply_right]
    simp only [Pi.one_apply, Pi.zero_apply, sub_zero, one_mul, add_zero, stdHalfLN, Pi.smul_apply,
      smul_eq_mul]
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    ring

/-- Upper-left block embedding of `A : Matrix (Fin d₀) (Fin d₀) ℝ` into `2 * d₀`. -/
def halfLiftMat {d₀ : ℕ} (A : Matrix (Fin d₀) (Fin d₀) ℝ) :
    Matrix (Fin (2 * d₀)) (Fin (2 * d₀)) ℝ :=
  Matrix.of fun a c ↦
    if ha : a.val < d₀ then
      if hc : c.val < d₀ then A ⟨a.val, ha⟩ ⟨c.val, hc⟩ else 0
    else 0

/-- Antipodal embedding `(A; -A)` of `A : Matrix (Fin d₀) (Fin d₀) ℝ` reading the left half. -/
def antipodalLiftMat {d₀ : ℕ} (A : Matrix (Fin d₀) (Fin d₀) ℝ) :
    Matrix (Fin (2 * d₀)) (Fin (2 * d₀)) ℝ :=
  Matrix.of fun a c ↦
    if ha : a.val < d₀ then
      if hc : c.val < d₀ then A ⟨a.val, ha⟩ ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < d₀ then -A ⟨a.val - d₀, by omega⟩ ⟨c.val, hc⟩ else 0

private lemma sum_fin_two_mul_half {d₀ : ℕ} (f : Fin (2 * d₀) → ℝ)
    (hf : ∀ c : Fin (2 * d₀), ¬ c.val < d₀ → f c = 0) :
    ∑ c : Fin (2 * d₀), f c = ∑ c : Fin d₀, f ⟨c.val, by omega⟩ := by
  let e : Fin d₀ ⊕ Fin d₀ ≃ Fin (2 * d₀) :=
    { toFun := fun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr i => ⟨d₀ + i.val, by omega⟩
      invFun := fun a =>
        if h : a.val < d₀ then Sum.inl ⟨a.val, h⟩ else Sum.inr ⟨a.val - d₀, by omega⟩
      left_inv := fun
        | Sum.inl i => by simp [i.isLt]
        | Sum.inr i => by
            simp only [show ¬ (d₀ + i.val < d₀) by omega, ↓reduceDIte, Sum.inr.injEq]
            exact Fin.ext (by dsimp; omega)
      right_inv := fun a => by
        by_cases h : a.val < d₀ <;> simp only [h, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega) }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hr : (∑ c : Fin d₀, f (e (Sum.inr c))) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ hf _ (by dsimp [e]; omega)
  rw [hr, add_zero]; rfl

lemma halfLiftMat_mulVec_antipodal {d₀ : ℕ} (A : Matrix (Fin d₀) (Fin d₀) ℝ)
    (v : Fin d₀ → ℝ) :
    (halfLiftMat A).mulVec (antipodalVec v) =
      fun a ↦ if ha : a.val < d₀ then A.mulVec v ⟨a.val, ha⟩ else 0 := by
  ext a
  rw [Matrix.mulVec, dotProduct]
  by_cases ha : a.val < d₀
  · simp only [ha, ↓reduceDIte]
    rw [sum_fin_two_mul_half _ (fun c hc ↦ by simp [halfLiftMat, ha, hc])]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [halfLiftMat, Matrix.of_apply, ha, c.isLt, ↓reduceDIte, antipodalVec_apply_left]
  · simp only [ha, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ by simp [halfLiftMat, ha]

lemma antipodalLiftMat_mulVec_antipodal {d₀ : ℕ} (A : Matrix (Fin d₀) (Fin d₀) ℝ)
    (v : Fin d₀ → ℝ) :
    (antipodalLiftMat A).mulVec (antipodalVec v) = antipodalVec (A.mulVec v) := by
  ext a
  rw [Matrix.mulVec, dotProduct]
  by_cases ha : a.val < d₀
  · rw [sum_fin_two_mul_half _ (fun c hc ↦ by simp [antipodalLiftMat, ha, hc])]
    have ha' : a = ⟨(⟨a.val, ha⟩ : Fin d₀).val, by omega⟩ := Fin.ext rfl
    rw [ha', antipodalVec_apply_left]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [antipodalLiftMat, Matrix.of_apply, ha, c.isLt, ↓reduceDIte,
      antipodalVec_apply_left]
  · rw [sum_fin_two_mul_half _ (fun c hc ↦ by simp [antipodalLiftMat, ha, hc])]
    have ha' : a = ⟨d₀ + (⟨a.val - d₀, by omega⟩ : Fin d₀).val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha', antipodalVec_apply_right]
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hnot : ¬ (d₀ + (a.val - d₀) < d₀) := by omega
    simp only [antipodalLiftMat, Matrix.of_apply, hnot, c.isLt, ↓reduceDIte,
      antipodalVec_apply_left, neg_mul]
    congr 3; exact Fin.ext (by dsimp; omega)

lemma dotProduct_halfLiftMat {d₀ : ℕ} (K Q : Matrix (Fin d₀) (Fin d₀) ℝ)
    (u v : Fin d₀ → ℝ) :
    dotProduct
        ((halfLiftMat K).mulVec (antipodalVec u))
        ((halfLiftMat Q).mulVec (antipodalVec v)) =
      dotProduct (K.mulVec u) (Q.mulVec v) := by
  rw [halfLiftMat_mulVec_antipodal, halfLiftMat_mulVec_antipodal, dotProduct,
    sum_fin_two_mul_half _ (fun a ha ↦ by simp [ha])]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [a.isLt, ↓reduceDIte]

lemma halfRelPosHead_score_antipodal {d₀ T : ℕ}
    (wQ wK wV : Matrix (Fin d₀) (Fin d₀) ℝ) (posK posV : ℕ → Fin d₀ → ℝ)
    (Y : Fin T → Fin d₀ → ℝ) (n i : Fin T) :
    (RelPosHead.mk (halfLiftMat wQ) (halfLiftMat wK) (antipodalLiftMat wV)
      (fun l ↦ antipodalVec (posK l)) (fun l ↦ antipodalVec (posV l))).score
      (fun j ↦ antipodalVec (Y j)) n i =
      dotProduct (wK.mulVec (Y i + posK (n.val - i.val))) (wQ.mulVec (Y n)) := by
  rw [RelPosHead.score_apply, ← antipodalVec_add, dotProduct_halfLiftMat]

lemma halfRelPosHead_attnOut_antipodal {d₀ T : ℕ}
    (wQ wK wV : Matrix (Fin d₀) (Fin d₀) ℝ) (posK posV : ℕ → Fin d₀ → ℝ)
    (Y : Fin T → Fin d₀ → ℝ) (n : Fin T) :
    let hd : RelPosHead (2 * d₀) :=
      ⟨halfLiftMat wQ, halfLiftMat wK, antipodalLiftMat wV,
        fun l ↦ antipodalVec (posK l), fun l ↦ antipodalVec (posV l)⟩
    (AttnOnlyLayer.singleHead hd).attnOut (fun j ↦ antipodalVec (Y j)) n =
      antipodalVec (∑ i ∈ NeuralNetwork.causalMask T n,
        hd.attnWeights (fun j ↦ antipodalVec (Y j)) n i •
          wV.mulVec (Y i + posV (n.val - i.val))) := by
  intro hd
  rw [AttnOnlyLayer.attnOut_singleHead, RelPosHead.eval_def, antipodalVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← antipodalVec_add, antipodalLiftMat_mulVec_antipodal, antipodalVec_smul]

/-- Single-head Pre-LN `StandardLayer (2 * d₀) 1` preserving the antipodal subspace. -/
def stdLayerFromHalf {d₀ : ℕ}
    (wQ wK wV : Matrix (Fin d₀) (Fin d₀) ℝ) (posK posV : ℕ → Fin d₀ → ℝ)
    (w1 w2 : Matrix (Fin d₀) (Fin d₀) ℝ) : StandardLayer (2 * d₀) 1 where
  ln1 := ⟨1, 0⟩
  attn := AttnOnlyLayer.singleHead
    ⟨halfLiftMat wQ, halfLiftMat wK, antipodalLiftMat wV,
      fun l ↦ antipodalVec (posK l), fun l ↦ antipodalVec (posV l)⟩
  ln2 := ⟨1, 0⟩
  w1 := halfLiftMat w1
  w2 := antipodalLiftMat w2

lemma stdLayerFromHalf_eval_antipodal {d₀ T : ℕ}
    (wQ wK wV : Matrix (Fin d₀) (Fin d₀) ℝ) (posK posV : ℕ → Fin d₀ → ℝ)
    (w1 w2 : Matrix (Fin d₀) (Fin d₀) ℝ)
    (X : Fin T → Fin d₀ → ℝ) (hX : ∀ j, X j ≠ 0) (n : Fin T) :
    let L := stdLayerFromHalf wQ wK wV posK posV w1 w2
    let Y : Fin T → Fin d₀ → ℝ := fun j ↦ stdHalfLN (X j)
    let xTilde : Fin d₀ → ℝ :=
      X n + ∑ i ∈ NeuralNetwork.causalMask T n,
        (L.attn.heads 0).attnWeights (fun j ↦ antipodalVec (Y j)) n i •
          wV.mulVec (Y i + posV (n.val - i.val))
    (hxTilde : xTilde ≠ 0) →
    L.eval 0 (fun j ↦ antipodalVec (X j)) n =
      antipodalVec (xTilde +
        w2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
          (w1.mulVec (stdHalfLN xTilde)))) := by
  intro L Y xTilde hxTilde
  have hln1 : (fun j ↦ L.ln1.eval 0 (antipodalVec (X j))) = fun j ↦ antipodalVec (Y j) := by
    ext j a
    change NeuralNetwork.layerNorm 0 1 0 (antipodalVec (X j)) a = _
    rw [layerNorm_zero_antipodalVec_eq (hX j)]
  have hsub : L.attnSublayer 0 (fun j ↦ antipodalVec (X j)) n = antipodalVec xTilde := by
    rw [StandardLayer.attnSublayer_apply, hln1]
    have hout : L.attn.attnOut (fun j ↦ antipodalVec (Y j)) n =
        antipodalVec (∑ i ∈ NeuralNetwork.causalMask T n,
          (L.attn.heads 0).attnWeights (fun j ↦ antipodalVec (Y j)) n i •
            wV.mulVec (Y i + posV (n.val - i.val))) := by
      simpa [L, stdLayerFromHalf] using
        halfRelPosHead_attnOut_antipodal wQ wK wV posK posV Y n
    rw [hout, ← antipodalVec_add]
  rw [StandardLayer.eval_apply, hsub]
  have hln2 : L.ln2.eval 0 (antipodalVec xTilde) = antipodalVec (stdHalfLN xTilde) := by
    change NeuralNetwork.layerNorm 0 1 0 (antipodalVec xTilde) = _
    exact layerNorm_zero_antipodalVec_eq hxTilde
  rw [StandardLayer.ffnEval_def, hln2]
  have hw1 : (halfLiftMat w1).mulVec (antipodalVec (stdHalfLN xTilde)) =
      fun a ↦ if ha : a.val < d₀ then w1.mulVec (stdHalfLN xTilde) ⟨a.val, ha⟩ else 0 :=
    halfLiftMat_mulVec_antipodal w1 (stdHalfLN xTilde)
  have hrelu : NeuralNetwork.multidimAct NeuralNetwork.relu
        ((halfLiftMat w1).mulVec (antipodalVec (stdHalfLN xTilde))) =
      fun a ↦ if ha : a.val < d₀ then
        NeuralNetwork.relu (w1.mulVec (stdHalfLN xTilde) ⟨a.val, ha⟩) else 0 := by
    ext a
    rw [NeuralNetwork.multidimAct_apply, hw1]
    by_cases ha : a.val < d₀ <;> simp [ha]
  have hrelu_ant : ∀ a : Fin (2 * d₀),
      (antipodalLiftMat w2).mulVec
        (fun c ↦ if hc : c.val < d₀ then
          NeuralNetwork.relu (w1.mulVec (stdHalfLN xTilde) ⟨c.val, hc⟩) else 0) a =
        antipodalVec (w2.mulVec
          (NeuralNetwork.multidimAct NeuralNetwork.relu (w1.mulVec (stdHalfLN xTilde)))) a := by
    intro a
    rw [Matrix.mulVec, dotProduct]
    by_cases ha : a.val < d₀
    · rw [sum_fin_two_mul_half _ (fun c hc ↦ by simp [hc])]
      have ha' : a = ⟨(⟨a.val, ha⟩ : Fin d₀).val, by omega⟩ := Fin.ext rfl
      rw [ha', antipodalVec_apply_left]
      simp only [Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [antipodalLiftMat, Matrix.of_apply, ha, c.isLt, ↓reduceDIte]
    · rw [sum_fin_two_mul_half _ (fun c hc ↦ by simp [hc])]
      have ha' : a = ⟨d₀ + (⟨a.val - d₀, by omega⟩ : Fin d₀).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ha', antipodalVec_apply_right]
      simp only [Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hnot : ¬ (d₀ + (a.val - d₀) < d₀) := by omega
      simp only [antipodalLiftMat, Matrix.of_apply, hnot, c.isLt, ↓reduceDIte, neg_mul]
      congr 3; exact Fin.ext (by dsimp; omega)
  have hffn : (antipodalLiftMat w2).mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
        ((halfLiftMat w1).mulVec (antipodalVec (stdHalfLN xTilde)))) =
      antipodalVec (w2.mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu (w1.mulVec (stdHalfLN xTilde)))) := by
    rw [hrelu]
    exact funext hrelu_ant
  change antipodalVec xTilde +
      (antipodalLiftMat w2).mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
        ((halfLiftMat w1).mulVec (antipodalVec (stdHalfLN xTilde)))) = _
  rw [hffn, ← antipodalVec_add]

/-! ### Half-Space Block Layout in Dimension `6 * S + 3` -/

/-- Scalar slot `0` in half-space dimension `6 * S + 3`. -/
def hslot0 (S : ℕ) : Fin (6 * S + 3) := ⟨0, by omega⟩
/-- Scalar slot `1` in half-space dimension `6 * S + 3`. -/
def hslot1 (S : ℕ) : Fin (6 * S + 3) := ⟨1, by omega⟩
/-- Scalar slot `2` in half-space dimension `6 * S + 3`. -/
def hslot2 (S : ℕ) : Fin (6 * S + 3) := ⟨2, by omega⟩

/-- Coordinate `(3 + b * S + s)` in block `b : Fin 6` and symbol `s : Fin S`. -/
def hblock' {S : ℕ} (b : Fin 6) (s : Fin S) : Fin (6 * S + 3) :=
  ⟨3 + b.val * S + s.val, by have := b.isLt; have := s.isLt; nlinarith⟩

private lemma sub_hblock_lt {S : ℕ} (dst : Fin 6) {m : ℕ}
    (h : 3 + dst.val * S ≤ m ∧ m < 3 + (dst.val + 1) * S) : m - (3 + dst.val * S) < S := by
  rw [Nat.add_one_mul] at h; omega

/-- Embeds a `Fin S → ℝ` vector into block `dst : Fin 6` of `Fin (6 * S + 3) → ℝ`. -/
def halfPlaceBlock {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) : Fin (6 * S + 3) → ℝ :=
  fun a ↦ if ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S then
    v ⟨a.val - (3 + dst.val * S), sub_hblock_lt dst ha⟩ else 0

lemma halfPlaceBlock_hblock_self {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) (s : Fin S) :
    halfPlaceBlock dst v (hblock' dst s) = v s := by
  have h1 : 3 + dst.val * S ≤ 3 + dst.val * S + s.val := by omega
  have h2 : 3 + dst.val * S + s.val < 3 + (dst.val + 1) * S := by
    rw [Nat.add_one_mul]; have := s.isLt; omega
  have hmem : 3 + dst.val * S ≤ (hblock' dst s).val ∧
      (hblock' dst s).val < 3 + (dst.val + 1) * S := ⟨h1, h2⟩
  simp only [halfPlaceBlock, hmem]
  exact congr_arg v (Fin.ext (by dsimp [hblock']; omega))

private lemma not_in_hblock_range_of_ne {S : ℕ} {dst b : Fin 6} (hb : b ≠ dst) (s : Fin S) :
    ¬ (3 + dst.val * S ≤ 3 + b.val * S + s.val ∧
      3 + b.val * S + s.val < 3 + (dst.val + 1) * S) := by
  intro ⟨h1, h2⟩
  have hlt : b.val < dst.val ∨ dst.val < b.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hb)
  rcases hlt with h | h
  · have : (b.val + 1) * S ≤ dst.val * S := Nat.mul_le_mul_right S h
    rw [Nat.add_one_mul] at this; have := s.isLt; omega
  · have : (dst.val + 1) * S ≤ b.val * S := Nat.mul_le_mul_right S h
    omega

lemma halfPlaceBlock_hblock_of_ne {S : ℕ} {dst b : Fin 6} (hb : b ≠ dst) (v : Fin S → ℝ)
    (s : Fin S) : halfPlaceBlock dst v (hblock' b s) = 0 := by
  simp [halfPlaceBlock, hblock', not_in_hblock_range_of_ne hb s]

lemma halfPlaceBlock_lt_three {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) {a : Fin (6 * S + 3)}
    (ha : a.val < 3) : halfPlaceBlock dst v a = 0 := by
  simp [halfPlaceBlock, show ¬ (3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S) by omega]

lemma halfPlaceBlock_add {S : ℕ} (dst : Fin 6) (u v : Fin S → ℝ) :
    halfPlaceBlock dst (u + v) = halfPlaceBlock dst u + halfPlaceBlock dst v := by
  ext a
  by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
  · simp [halfPlaceBlock, ha]
  · simp [halfPlaceBlock, ha]

lemma halfPlaceBlock_smul {S : ℕ} (dst : Fin 6) (c : ℝ) (v : Fin S → ℝ) :
    halfPlaceBlock dst (c • v) = c • halfPlaceBlock dst v := by
  ext a
  by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
  · simp [halfPlaceBlock, ha]
  · simp [halfPlaceBlock, ha]

lemma halfPlaceBlock_sum {S : ℕ} {ι : Type*} (dst : Fin 6) (s : Finset ι)
    (f : ι → Fin S → ℝ) :
    halfPlaceBlock dst (∑ i ∈ s, f i) = ∑ i ∈ s, halfPlaceBlock dst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a; by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S <;>
      simp [halfPlaceBlock, ha]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, halfPlaceBlock_add, ih]

lemma norm_toLp_halfPlaceBlock {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) :
    ‖WithLp.toLp 2 (halfPlaceBlock dst v)‖ = ‖WithLp.toLp 2 v‖ := by
  let f : Fin (6 * S + 3) → ℝ := fun a ↦ (halfPlaceBlock dst v a) ^ 2
  have hsum : ∑ a : Fin (6 * S + 3), f a = ∑ s : Fin S, (v s) ^ 2 := by
    have hsplit : ∑ a : Fin (6 * S + 3), f a =
        (∑ a ∈ Finset.univ.filter (fun a : Fin (6 * S + 3) ↦
          3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S), f a) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin (6 * S + 3) ↦
          ¬ (3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S)), f a) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin (6 * S + 3) ↦
        ¬ (3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S)), f a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha' := (Finset.mem_filter.mp ha).2
      simp [f, halfPlaceBlock, ha']
    rw [hsplit, hzero, add_zero]
    refine Finset.sum_bij (fun a ha ↦ ⟨a.val - (3 + dst.val * S),
        sub_hblock_lt dst (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp ha₁).2
        have h2 := (Finset.mem_filter.mp ha₂).2
        have hv : a₁.val - (3 + dst.val * S) = a₂.val - (3 + dst.val * S) :=
          Fin.val_eq_of_eq h
        omega))
      (fun s _ ↦ ⟨hblock' dst s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [hblock']; rw [Nat.add_one_mul]; have := s.isLt; omega⟩,
        Fin.ext (by dsimp [hblock']; omega)⟩)
      (fun a ha ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        simp [f, halfPlaceBlock, ha'])
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simpa [f, Real.norm_eq_abs, sq_abs] using hsum

/-- Matrix copying block `src` into block `dst` in half-space dimension `6 * S + 3`. -/
def halfCopyMat {S : ℕ} (src dst : Fin 6) :
    Matrix (Fin (6 * S + 3)) (Fin (6 * S + 3)) ℝ :=
  Matrix.of fun a c ↦
    if ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S then
      if c = hblock' src ⟨a.val - (3 + dst.val * S), sub_hblock_lt dst ha⟩ then 1 else 0 else 0

lemma halfCopyMat_mulVec_eq {S : ℕ} (src dst : Fin 6) (x : Fin (6 * S + 3) → ℝ) :
    (halfCopyMat src dst).mulVec x = halfPlaceBlock dst (fun s ↦ x (hblock' src s)) := by
  ext a
  rw [Matrix.mulVec, dotProduct, halfPlaceBlock]
  by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
  · simp [halfCopyMat, ha]
  · simp [halfCopyMat, ha]

/-- Linear readout reading block `5` of the left half of `Fin (2 * (6 * S + 3))`. -/
def stdOutReadout (S : ℕ) : NeuralNetwork.AffineLayer (2 * (6 * S + 3)) S where
  weight := Matrix.of fun x c ↦ if c = ⟨(hblock' 5 x).val, by omega⟩ then 1 else 0
  bias := 0

lemma stdOutReadout_eval_antipodal {S : ℕ} (v : Fin (6 * S + 3) → ℝ) (x : Fin S) :
    (stdOutReadout S).eval (antipodalVec v) x = v (hblock' 5 x) := by
  simp only [stdOutReadout, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Pi.zero_apply, add_zero]
  rw [Finset.sum_eq_single ⟨(hblock' 5 x).val, by omega⟩]
  · simp only [Matrix.of_apply, ↓reduceIte, one_mul]
    exact antipodalVec_apply_left v (hblock' 5 x)
  · intro b _ hb; simp [hb]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### Case `k = 0`: Exact Uniform Empirical Frequency -/

private noncomputable def stdModelZero (S : ℕ) :
    StandardTransformer S 3 (2 * (6 * S + 3)) (fun _ ↦ 1) where
  emb s := antipodalVec (halfPlaceBlock 0 (oneHotVec s))
  layers ℓ :=
    if ℓ.val < 2 then stdLayerFromHalf 0 0 0 0 0 0 0
    else stdLayerFromHalf 0 0 ((Real.sqrt (6 * S + 3 : ℕ))⁻¹ • halfCopyMat 0 5) 0 0
      (halfCopyMat 0 0) (halfCopyMat 0 3)
  outLinear := stdOutReadout S

/-- Exact `k = 0` representation of `condKGram 0` by a 3-layer Pre-LN `StandardTransformer`. -/
lemma stdRepresentsCondKGram_zero (S : ℕ) :
    StandardRepresentsCondKGram 0 S 3 (2 * (6 * S + 3)) (fun _ ↦ 1) := by
  rw [standardRepresentsCondKGram_iff]
  intro T hT ε hε
  refine ⟨stdModelZero S, fun seq _ x ↦ ?_⟩
  let M := stdModelZero S
  have hT_pos : 0 < T := by omega
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
  have hx0_ne : ∀ j : Fin T, halfPlaceBlock 0 (oneHotVec (seq j)) ≠ 0 := fun j h0 ↦ by
    have := congr_fun h0 (hblock' 0 (seq j))
    simp [halfPlaceBlock_hblock_self, oneHotVec_apply] at this
  have hhid1 : M.hiddenAt 0 seq 1 (by omega) =
      fun j ↦ antipodalVec (halfPlaceBlock 0 (oneHotVec (seq j))) := by
    ext j a
    rw [StandardTransformer.hiddenAt_succ]
    have hL : M.layers ⟨0, by omega⟩ = stdLayerFromHalf 0 0 0 0 0 0 0 := by simp [M, stdModelZero]
    rw [hL]
    have hstep := stdLayerFromHalf_eval_antipodal 0 0 0 0 0 0 0
      (fun r ↦ halfPlaceBlock 0 (oneHotVec (seq r))) hx0_ne j
    simp only [Matrix.zero_mulVec, smul_zero, Finset.sum_const_zero, add_zero] at hstep
    simpa [StandardTransformer.hiddenAt_zero, M, stdModelZero] using congr_fun (hstep (hx0_ne j)) a
  have hhid2 : M.hiddenAt 0 seq 2 (by omega) =
      fun j ↦ antipodalVec (halfPlaceBlock 0 (oneHotVec (seq j))) := by
    ext j a
    rw [StandardTransformer.hiddenAt_succ, hhid1]
    have hL : M.layers ⟨1, by omega⟩ = stdLayerFromHalf 0 0 0 0 0 0 0 := by simp [M, stdModelZero]
    rw [hL]
    have hstep := stdLayerFromHalf_eval_antipodal 0 0 0 0 0 0 0
      (fun r ↦ halfPlaceBlock 0 (oneHotVec (seq r))) hx0_ne j
    simp only [Matrix.zero_mulVec, smul_zero, Finset.sum_const_zero, add_zero] at hstep
    simpa using congr_fun (hstep (hx0_ne j)) a
  have hnorm0 : ∀ j : Fin T,
      ‖WithLp.toLp 2 (halfPlaceBlock 0 (oneHotVec (seq j)))‖ = 1 := fun j ↦ by
    rw [norm_toLp_halfPlaceBlock, norm_toLp_oneHotVec]
  have hln0 : ∀ j : Fin T,
      stdHalfLN (halfPlaceBlock 0 (oneHotVec (seq j))) =
        Real.sqrt ((6 * S + 3 : ℕ) : ℝ) • halfPlaceBlock 0 (oneHotVec (seq j)) := fun j ↦ by
    simp [stdHalfLN, hnorm0 j]
  have hs0_pos : (0 : ℝ) < Real.sqrt ((6 * S + 3 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hhid3_last : ∃ v3 : Fin S → ℝ, M.finalHidden 0 seq last =
      antipodalVec (halfPlaceBlock 0 (oneHotVec (seq last)) +
        ∑ i ∈ NeuralNetwork.causalMask T last,
          ((NeuralNetwork.causalMask T last).card : ℝ)⁻¹ •
            halfPlaceBlock 5 (oneHotVec (seq i)) +
        halfPlaceBlock 3 v3) := by
    rw [StandardTransformer.finalHidden_def, StandardTransformer.hiddenAt_succ, hhid2]
    have hL : M.layers ⟨2, by omega⟩ =
        stdLayerFromHalf 0 0 ((Real.sqrt (6 * S + 3 : ℕ))⁻¹ • halfCopyMat 0 5) 0 0
          (halfCopyMat 0 0) (halfCopyMat 0 3) := by simp [M, stdModelZero]
    rw [hL]
    let wV2 : Matrix (Fin (6 * S + 3)) (Fin (6 * S + 3)) ℝ :=
      (Real.sqrt (6 * S + 3 : ℕ))⁻¹ • halfCopyMat 0 5
    have hsc_zero : ∀ j i : Fin T,
        ((stdLayerFromHalf 0 0 wV2 0 0 (halfCopyMat 0 0) (halfCopyMat 0 3)).attn.heads 0).score
          (fun r ↦ antipodalVec (stdHalfLN (halfPlaceBlock 0 (oneHotVec (seq r))))) j i = 0 :=
      fun j i ↦ by
        simp [stdLayerFromHalf, halfLiftMat, Matrix.mulVec, dotProduct]
    have hw_eq : ∀ i ∈ NeuralNetwork.causalMask T last,
        ((stdLayerFromHalf 0 0 wV2 0 0 (halfCopyMat 0 0)
            (halfCopyMat 0 3)).attn.heads 0).attnWeights
          (fun r ↦ antipodalVec (stdHalfLN (halfPlaceBlock 0 (oneHotVec (seq r))))) last i =
          ((NeuralNetwork.causalMask T last).card : ℝ)⁻¹ := fun i hi ↦ by
      rw [RelPosHead.attnWeights_of_mem _ _ _ hi]
      simp_rw [hsc_zero last]
      simp [Finset.softmax_apply, Real.exp_zero]
    have hval_eq : ∀ i : Fin T,
        wV2.mulVec (stdHalfLN (halfPlaceBlock 0 (oneHotVec (seq i))) + 0) =
          halfPlaceBlock 5 (oneHotVec (seq i)) := fun i ↦ by
      rw [add_zero, hln0 i]
      dsimp only [wV2]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hs0_pos.ne',
        one_smul, halfCopyMat_mulVec_eq]
      congr 1; ext s; exact halfPlaceBlock_hblock_self 0 (oneHotVec (seq i)) s
    let xTilde : Fin (6 * S + 3) → ℝ :=
      halfPlaceBlock 0 (oneHotVec (seq last)) +
        ∑ i ∈ NeuralNetwork.causalMask T last,
          ((stdLayerFromHalf 0 0 wV2 0 0 (halfCopyMat 0 0)
              (halfCopyMat 0 3)).attn.heads 0).attnWeights
            (fun r ↦ antipodalVec (stdHalfLN (halfPlaceBlock 0 (oneHotVec (seq r))))) last i •
            wV2.mulVec (stdHalfLN (halfPlaceBlock 0 (oneHotVec (seq i))) + 0)
    have hxTilde_eq : xTilde = halfPlaceBlock 0 (oneHotVec (seq last)) +
        ∑ i ∈ NeuralNetwork.causalMask T last,
          ((NeuralNetwork.causalMask T last).card : ℝ)⁻¹ •
            halfPlaceBlock 5 (oneHotVec (seq i)) := by
      dsimp only [xTilde]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hw_eq i hi, hval_eq i]
    have hxTilde_ne : xTilde ≠ 0 := fun h0 ↦ by
      have hval := congr_fun h0 (hblock' 0 (seq last))
      rw [hxTilde_eq] at hval
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        halfPlaceBlock_hblock_self, oneHotVec_apply, ↓reduceIte, Pi.zero_apply] at hval
      simp_rw [halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 5)] at hval
      simp at hval
    have hstep := stdLayerFromHalf_eval_antipodal 0 0 wV2 0 0
      (halfCopyMat 0 0) (halfCopyMat 0 3)
      (fun r ↦ halfPlaceBlock 0 (oneHotVec (seq r))) hx0_ne last hxTilde_ne
    dsimp only at hstep
    refine ⟨fun s ↦ NeuralNetwork.multidimAct NeuralNetwork.relu
      ((halfCopyMat 0 0).mulVec (stdHalfLN xTilde)) (hblock' 0 s), ?_⟩
    rw [hstep]
    simp only [Pi.zero_apply]
    rw [← hxTilde_eq]
    change antipodalVec (xTilde + (halfCopyMat 0 3).mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu
          ((halfCopyMat 0 0).mulVec (stdHalfLN xTilde)))) =
      antipodalVec (xTilde + _)
    rw [halfCopyMat_mulVec_eq]
  rcases hhid3_last with ⟨v3, hhid3_eq⟩
  have hlog : M.logits 0 seq last x = condKGram 0 seq x := by
    rw [StandardTransformer.logits_apply, hhid3_eq]
    change (stdOutReadout S).eval _ x = _
    rw [stdOutReadout_eval_antipodal]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 0),
      halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 3),
      halfPlaceBlock_hblock_self, zero_add, add_zero]
    rw [← Finset.mul_sum, inv_mul_eq_div]
    have hM0 : matchIndices 0 seq last = NeuralNetwork.causalMask T last := by
      ext i; simp [mem_matchIndices_iff, historyMatches_iff]
    rw [condKGram_eq_sum_oneHotVec 0 hT_pos seq x, hM0]
  rw [StandardTransformer.predict_of_pos hT_pos, hlog,
    NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg 0 seq x), sub_self, abs_zero]
  exact hε

/-! ### Case `k ≥ 1`: Matrices, Model Definition, and Ideal Limits -/

/-- Query matrix summing block `0` coordinates into `hslot1 S` (scaled by `κ`) and `hslot2 S`. -/
def halfPosQueryMat (S : ℕ) (κ : ℝ) :
    Matrix (Fin (6 * S + 3)) (Fin (6 * S + 3)) ℝ :=
  Matrix.of fun a c ↦
    if a = hslot1 S then if 3 ≤ c.val ∧ c.val < 3 + S then κ else 0
    else if a = hslot2 S then if 3 ≤ c.val ∧ c.val < 3 + S then 1 else 0
    else 0

/-- Diagonal projection onto scalar slots `hslot1 S` and `hslot2 S`. -/
def halfSlot12ProjMat (S : ℕ) :
    Matrix (Fin (6 * S + 3)) (Fin (6 * S + 3)) ℝ :=
  Matrix.of fun a c ↦ if (a = hslot1 S ∨ a = hslot2 S) ∧ c = a then 1 else 0

/-- Relative key position encoding for window `W lag` using `1` in slot `1` and
`lag * log 3` in slot `2`. -/
noncomputable def halfPosKWindow (W : ℕ → Prop) [DecidablePred W] (S : ℕ) (lag : ℕ) :
    Fin (6 * S + 3) → ℝ :=
  fun a ↦ if W lag then
    if a = hslot1 S then 1 else if a = hslot2 S then (lag : ℝ) * Real.log 3 else 0 else 0

private lemma sum_halfBlock0_eq {S : ℕ} (v : Fin (6 * S + 3) → ℝ) :
    (∑ c : Fin (6 * S + 3), if 3 ≤ c.val ∧ c.val < 3 + S then v c else 0) =
      ∑ s : Fin S, v (hblock' 0 s) := by
  have hsplit : (∑ c : Fin (6 * S + 3), if 3 ≤ c.val ∧ c.val < 3 + S then v c else 0) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (6 * S + 3) ↦ 3 ≤ c.val ∧ c.val < 3 + S), v c := by
    rw [Finset.sum_filter]
  rw [hsplit]
  refine Finset.sum_bij (fun c hc ↦ ⟨c.val - 3, by have := (Finset.mem_filter.mp hc).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun c₁ hc₁ c₂ hc₂ h ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      have hv : c₁.val - 3 = c₂.val - 3 := Fin.val_eq_of_eq h
      omega))
    (fun s _ ↦ ⟨hblock' 0 s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [hblock']; have := s.isLt; omega⟩,
      Fin.ext (by dsimp [hblock']; omega)⟩)
    (fun c hc ↦ congr_arg v (Fin.ext (by
      have := (Finset.mem_filter.mp hc).2; dsimp [hblock']; omega)))

lemma dotProduct_halfSlot12_posQuery {S : ℕ} (κ : ℝ) (u v : Fin (6 * S + 3) → ℝ)
    {s₀ : Fin S} {c : ℝ} (hv0 : ∀ s : Fin S, v (hblock' 0 s) = c * oneHotVec s₀ s) :
    dotProduct ((halfSlot12ProjMat S).mulVec u) ((halfPosQueryMat S κ).mulVec v) =
      c * (u (hslot1 S) * κ + u (hslot2 S)) := by
  have h12 : hslot1 S ≠ hslot2 S := fun h ↦ by
    have := Fin.val_eq_of_eq h; simp [hslot1, hslot2] at this
  have hu1 : (halfSlot12ProjMat S).mulVec u (hslot1 S) = u (hslot1 S) := by
    simp [halfSlot12ProjMat, Matrix.mulVec, dotProduct]
  have hu2 : (halfSlot12ProjMat S).mulVec u (hslot2 S) = u (hslot2 S) := by
    simp [halfSlot12ProjMat, Matrix.mulVec, dotProduct]
  have hu_other : ∀ a : Fin (6 * S + 3), a ≠ hslot1 S → a ≠ hslot2 S →
      (halfSlot12ProjMat S).mulVec u a = 0 := fun a ha1 ha2 ↦ by
    simp [halfSlot12ProjMat, Matrix.mulVec, dotProduct, ha1, ha2]
  have hv1 : (halfPosQueryMat S κ).mulVec v (hslot1 S) = c * κ := by
    have hs1 : (∑ c' : Fin (6 * S + 3),
        (if 3 ≤ c'.val ∧ c'.val < 3 + S then κ else 0) * v c') =
        κ * ∑ c' : Fin (6 * S + 3), if 3 ≤ c'.val ∧ c'.val < 3 + S then v c' else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ by split_ifs <;> ring
    rw [Matrix.mulVec, dotProduct]
    simp_rw [halfPosQueryMat, Matrix.of_apply, ite_true]
    rw [hs1, sum_halfBlock0_eq]
    simp_rw [hv0, ← Finset.mul_sum, sum_oneHotVec]
    ring
  have hv2 : (halfPosQueryMat S κ).mulVec v (hslot2 S) = c := by
    have hs2 : (∑ c' : Fin (6 * S + 3),
        (if 3 ≤ c'.val ∧ c'.val < 3 + S then (1 : ℝ) else 0) * v c') =
        ∑ c' : Fin (6 * S + 3), if 3 ≤ c'.val ∧ c'.val < 3 + S then v c' else 0 := by
      refine Finset.sum_congr rfl fun c' _ ↦ by split_ifs <;> ring
    rw [Matrix.mulVec, dotProduct]
    simp_rw [halfPosQueryMat, Matrix.of_apply, h12.symm, ite_false, ite_true]
    rw [hs2, sum_halfBlock0_eq]
    simp_rw [hv0, ← Finset.mul_sum, sum_oneHotVec, mul_one]
  rw [dotProduct, Fintype.sum_eq_add (hslot1 S) (hslot2 S) h12
    (fun a ha ↦ by rw [hu_other a ha.1 ha.2, zero_mul])]
  rw [hu1, hu2, hv1, hv2]
  ring

/-- Layer 2 relative value encoding placing `3 ^ lag` on `hslot0 S` for `1 ≤ lag ≤ k`. -/
def halfPosV2 (k S : ℕ) (lag : ℕ) : Fin (6 * S + 3) → ℝ :=
  fun a ↦ if (1 ≤ lag ∧ lag ≤ k) ∧ a = hslot0 S then (3 : ℝ) ^ lag else 0

/-- Layer 2 value matrix routing `hslot0 S` to `hslot0 S` and `c3 • block 0` to `block 3`. -/
def halfLayer2ValMat (S : ℕ) (c3 : ℝ) :
    Matrix (Fin (6 * S + 3)) (Fin (6 * S + 3)) ℝ :=
  Matrix.of (fun a c ↦ if a = hslot0 S ∧ c = hslot0 S then 1 else 0) + c3 • halfCopyMat 0 3

lemma halfLayer2ValMat_mulVec_hslot0 {S : ℕ} (c3 : ℝ) (x : Fin (6 * S + 3) → ℝ) :
    (halfLayer2ValMat S c3).mulVec x (hslot0 S) = x (hslot0 S) := by
  simp [halfLayer2ValMat, Matrix.mulVec, dotProduct, halfCopyMat, hslot0]

lemma halfLayer2ValMat_mulVec_hblock3 {S : ℕ} (c3 : ℝ) (x : Fin (6 * S + 3) → ℝ)
    (s : Fin S) :
    (halfLayer2ValMat S c3).mulVec x (hblock' 3 s) = c3 * x (hblock' 0 s) := by
  rw [halfLayer2ValMat, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, halfCopyMat_mulVec_eq, halfPlaceBlock_hblock_self]
  have hne : hblock' 3 s ≠ hslot0 S := by
    intro h; have hv := Fin.val_eq_of_eq h; dsimp [hblock', hslot0] at hv; omega
  simp [Matrix.mulVec, dotProduct, hne]

lemma halfLayer2ValMat_mulVec_other {S : ℕ} (c3 : ℝ) (x : Fin (6 * S + 3) → ℝ)
    {a : Fin (6 * S + 3)} (ha0 : a ≠ hslot0 S)
    (ha3 : ¬ (3 + 3 * S ≤ a.val ∧ a.val < 3 + 4 * S)) :
    (halfLayer2ValMat S c3).mulVec x a = 0 := by
  rw [halfLayer2ValMat, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, halfCopyMat_mulVec_eq, halfPlaceBlock]
  simp [Matrix.mulVec, dotProduct, ha0, ha3]

/-- Matrix extracting `c0 * hslot0` and `cB • block src` into `(hslot0, block 0)`. -/
def halfSlot0BlockMat {S : ℕ} (src : Fin 6) (c0 cB : ℝ) :
    Matrix (Fin (6 * S + 3)) (Fin (6 * S + 3)) ℝ :=
  Matrix.of fun a c ↦
    if a = hslot0 S then if c = hslot0 S then c0 else 0
    else if ha : 3 ≤ a.val ∧ a.val < 3 + S then
      if c = hblock' src ⟨a.val - 3, by omega⟩ then cB else 0 else 0

private lemma halfSlot0BlockMat_mulVec_hslot0 {S : ℕ} (src : Fin 6) (c0 cB : ℝ)
    (u : Fin (6 * S + 3) → ℝ) :
    (halfSlot0BlockMat src c0 cB).mulVec u (hslot0 S) = c0 * u (hslot0 S) := by
  simp [halfSlot0BlockMat, Matrix.mulVec, dotProduct]

private lemma halfSlot0BlockMat_mulVec_hblock0 {S : ℕ} (src : Fin 6) (c0 cB : ℝ)
    (u : Fin (6 * S + 3) → ℝ) (s : Fin S) :
    (halfSlot0BlockMat src c0 cB).mulVec u (hblock' 0 s) = cB * u (hblock' src s) := by
  have hmem : 3 ≤ (hblock' 0 s).val ∧ (hblock' 0 s).val < 3 + S := by
    dsimp [hblock']; have := s.isLt; omega
  have hne : hblock' 0 s ≠ hslot0 S := by
    intro h; have := Fin.val_eq_of_eq h; dsimp [hblock', hslot0] at this; omega
  simp only [halfSlot0BlockMat, Matrix.mulVec, dotProduct, Matrix.of_apply, hne, ↓reduceIte, hmem]
  rw [Finset.sum_eq_single (hblock' src s)]
  · simp [show (⟨(hblock' 0 s).val - 3, by omega⟩ : Fin S) = s from
      Fin.ext (by dsimp [hblock']; omega)]
  · intro c _ hc; simp [show c ≠ hblock' src ⟨(hblock' 0 s).val - 3, by omega⟩ from by
      intro h; apply hc; rw [h]; congr 1; ext; dsimp [hblock']; omega]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dotProduct_halfSlot0BlockMat {S : ℕ} (src₁ src₂ : Fin 6)
    (c0₁ cB₁ c0₂ cB₂ : ℝ) (u v : Fin (6 * S + 3) → ℝ) :
    dotProduct
        ((halfSlot0BlockMat src₁ c0₁ cB₁).mulVec u)
        ((halfSlot0BlockMat src₂ c0₂ cB₂).mulVec v) =
      (c0₁ * u (hslot0 S)) * (c0₂ * v (hslot0 S)) +
        cB₁ * cB₂ * ∑ s : Fin S, u (hblock' src₁ s) * v (hblock' src₂ s) := by
  have hzero : ∀ a : Fin (6 * S + 3), a ≠ hslot0 S →
      ¬ (3 ≤ a.val ∧ a.val < 3 + S) →
      (halfSlot0BlockMat src₁ c0₁ cB₁).mulVec u a = 0 := fun a ha0 haB ↦ by
    simp [halfSlot0BlockMat, Matrix.mulVec, dotProduct, ha0, haB]
  rw [dotProduct]
  have hsplit : ∑ a : Fin (6 * S + 3),
      (halfSlot0BlockMat src₁ c0₁ cB₁).mulVec u a *
        (halfSlot0BlockMat src₂ c0₂ cB₂).mulVec v a =
      (halfSlot0BlockMat src₁ c0₁ cB₁).mulVec u (hslot0 S) *
        (halfSlot0BlockMat src₂ c0₂ cB₂).mulVec v (hslot0 S) +
      ∑ a ∈ Finset.univ.filter (fun a : Fin (6 * S + 3) ↦ 3 ≤ a.val ∧ a.val < 3 + S),
        (halfSlot0BlockMat src₁ c0₁ cB₁).mulVec u a *
          (halfSlot0BlockMat src₂ c0₂ cB₂).mulVec v a := by
    have hd : Disjoint ({hslot0 S} : Finset (Fin (6 * S + 3)))
        (Finset.univ.filter (fun a : Fin (6 * S + 3) ↦ 3 ≤ a.val ∧ a.val < 3 + S)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      intro ⟨_, h⟩; dsimp [hslot0] at h; omega
    have hsub : ({hslot0 S} : Finset (Fin (6 * S + 3))) ∪
        Finset.univ.filter (fun a : Fin (6 * S + 3) ↦ 3 ≤ a.val ∧ a.val < 3 + S) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun a _ ha ↦ by
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or] at ha
      rw [hzero a ha.1 (fun h ↦ ha.2 ⟨Finset.mem_univ _, h⟩), zero_mul])]
    rw [Finset.sum_union hd, Finset.sum_singleton]
  rw [hsplit, halfSlot0BlockMat_mulVec_hslot0, halfSlot0BlockMat_mulVec_hslot0]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun a ha ↦ ⟨a.val - 3, by have := (Finset.mem_filter.mp ha).2; omega⟩)
    (fun s _ ↦ hblock' 0 s)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp [hblock']; have := s.isLt; omega⟩)
    (fun a ha ↦ Fin.ext (by have := (Finset.mem_filter.mp ha).2; dsimp [hblock']; omega))
    (fun s _ ↦ Fin.ext (by dsimp [hblock']; omega))
    (fun a ha ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have ha_eq : a = hblock' 0 ⟨a.val - 3, by omega⟩ :=
        Fin.ext (by dsimp [hblock']; omega)
      conv_lhs => rw [ha_eq, halfSlot0BlockMat_mulVec_hblock0, halfSlot0BlockMat_mulVec_hblock0]
      ring)

/-- Parameterized 3-layer Pre-LN `StandardTransformer` (`Figure 1`) representing `condKGram k`. -/
noncomputable def stdConstDepthModel (k S : ℕ) (κ κ₃ : ℝ) :
    StandardTransformer S 3 (2 * (6 * S + 3)) (fun _ ↦ 1) where
  emb s := antipodalVec (halfPlaceBlock 0 ((κ ^ 4)⁻¹ • oneHotVec s))
  layers ℓ :=
    let s0inv := (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹
    if ℓ.val = 0 then
      stdLayerFromHalf
        (s0inv • halfPosQueryMat S κ) (halfSlot12ProjMat S)
        (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1)
        (halfPosKWindow (· < k) S) 0
        (halfCopyMat 1 1) (s0inv • halfCopyMat 1 2)
    else if ℓ.val = 1 then
      stdLayerFromHalf
        ((κ ^ 4 * s0inv) • halfPosQueryMat S κ) (halfSlot12ProjMat S)
        (halfLayer2ValMat S (κ ^ 5 * s0inv))
        (halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S) (halfPosV2 k S)
        (halfCopyMat 3 3) ((κ ^ 2 * s0inv) • halfCopyMat 3 4)
    else
      stdLayerFromHalf
        (halfSlot0BlockMat 2 (2 * κ₃ * κ ^ 2 * s0inv) (2 * κ₃ * κ ^ 2 * s0inv))
        (halfSlot0BlockMat 4 (κ ^ 2 * s0inv) s0inv)
        ((κ ^ 6 * s0inv) • halfCopyMat 0 5) 0 0
        (halfCopyMat 4 4) (halfCopyMat 4 3)
  outLinear := stdOutReadout S

/-- Normalized ternary query vector `ternaryQueryVec k seq n / ‖ternaryQueryVec k seq n‖₂`. -/
noncomputable def stdUnitQueryVec (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) :
    Fin S → ℝ :=
  ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖⁻¹ • ternaryQueryVec k seq n

/-- Normalized ternary key vector at position `i` (`oneHotVec (seq 0)` when `i = 0`). -/
noncomputable def stdUnitKeyVec (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (i : Fin T) :
    Fin S → ℝ :=
  if i.val = 0 then oneHotVec (seq i)
  else ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖⁻¹ • ternaryKeyVec k seq i

/-- Ideal norm-tiebreaker scalar `z_i` in the high-temperature `κ → ∞` limit. -/
noncomputable def stdIdealZ (k : ℕ) {T : ℕ} (i : Fin T) : ℝ :=
  if i.val = 0 then 0 else 3 * ((3 : ℝ) ^ (min k i.val) + 1) / 4

/-- Ideal Layer 3 attention score between position `n` and key `i` in `stdConstDepthModel`. -/
noncomputable def stdIdealScore3 (k : ℕ) {T S : ℕ} (κ₃ : ℝ) (seq : Fin T → Fin S)
    (n i : Fin T) : ℝ :=
  2 * κ₃ * (stdIdealZ k i * stdIdealZ k n +
    dotProduct (stdUnitKeyVec k seq i) (stdUnitQueryVec k seq n))

/-- Ideal `κ → ∞` output prediction of `stdConstDepthModel` as a function of `κ₃`. -/
noncomputable def stdIdealPredict (k : ℕ) {T S : ℕ} (hT : 0 < T) (κ₃ : ℝ)
    (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  NeuralNetwork.relu (∑ i ∈ NeuralNetwork.causalMask T last,
    (NeuralNetwork.causalMask T last).softmax (stdIdealScore3 k κ₃ seq last) i *
      oneHotVec (seq i) x)

lemma norm_toLp_ternaryQueryVec_pos' {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S)
    (n : Fin T) : 0 < ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖ := by
  rw [norm_pos_iff]
  intro h0
  have hval := congr_fun ((WithLp.toLp_eq_zero 2).mp h0) (seq n)
  rw [Pi.zero_apply, ternaryQueryVec_apply] at hval
  have hge : 1 ≤ ∑ j : Fin (min k (n.val + 1)),
      (3 : ℝ) ^ j.val * oneHotVec (seq ⟨n.val - j.val, by omega⟩) (seq n) := by
    have h0lt : 0 < min k (n.val + 1) := by omega
    calc
      (1 : ℝ) = (3 : ℝ) ^ 0 * oneHotVec (seq ⟨n.val - 0, by omega⟩) (seq n) := by
        simp [oneHotVec_apply]
      _ ≤ ∑ j : Fin (min k (n.val + 1)),
          (3 : ℝ) ^ j.val * oneHotVec (seq ⟨n.val - j.val, by omega⟩) (seq n) :=
        Finset.single_le_sum
          (f := fun j : Fin (min k (n.val + 1)) ↦
            (3 : ℝ) ^ j.val * oneHotVec (seq ⟨n.val - j.val, by omega⟩) (seq n))
          (fun j _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (oneHotVec_nonneg _ _))
          (Finset.mem_univ (⟨0, h0lt⟩ : Fin (min k (n.val + 1))))
  linarith

lemma norm_toLp_ternaryKeyVec_pos' {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S)
    {i : Fin T} (hi : 1 ≤ i.val) : 0 < ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖ := by
  rw [norm_pos_iff]
  intro h0
  have hval := congr_fun ((WithLp.toLp_eq_zero 2).mp h0) (seq ⟨i.val - 1, by omega⟩)
  rw [Pi.zero_apply, ternaryKeyVec_apply] at hval
  have hge : 1 ≤ ∑ j : Fin (min k i.val),
      (3 : ℝ) ^ j.val * oneHotVec (seq ⟨i.val - 1 - j.val, by omega⟩)
        (seq ⟨i.val - 1, by omega⟩) := by
    have h0lt : 0 < min k i.val := by omega
    calc
      (1 : ℝ) = (3 : ℝ) ^ 0 *
          oneHotVec (seq ⟨i.val - 1 - 0, by omega⟩) (seq ⟨i.val - 1, by omega⟩) := by
        simp [oneHotVec_apply]
      _ ≤ ∑ j : Fin (min k i.val),
          (3 : ℝ) ^ j.val * oneHotVec (seq ⟨i.val - 1 - j.val, by omega⟩)
            (seq ⟨i.val - 1, by omega⟩) :=
        Finset.single_le_sum
          (f := fun j : Fin (min k i.val) ↦
            (3 : ℝ) ^ j.val * oneHotVec (seq ⟨i.val - 1 - j.val, by omega⟩)
              (seq ⟨i.val - 1, by omega⟩))
          (fun j _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (oneHotVec_nonneg _ _))
          (Finset.mem_univ (⟨0, h0lt⟩ : Fin (min k i.val)))
  linarith

lemma norm_toLp_stdUnitQueryVec {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S)
    (n : Fin T) : ‖WithLp.toLp 2 (stdUnitQueryVec k seq n)‖ = 1 := by
  have hpos := norm_toLp_ternaryQueryVec_pos' hk seq n
  rw [show WithLp.toLp 2 (stdUnitQueryVec k seq n) =
    ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖⁻¹ • WithLp.toLp 2 (ternaryQueryVec k seq n) by
    ext s; rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

lemma norm_toLp_stdUnitKeyVec {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S)
    (i : Fin T) : ‖WithLp.toLp 2 (stdUnitKeyVec k seq i)‖ = 1 := by
  by_cases hi0 : i.val = 0
  · simp [stdUnitKeyVec, hi0]
  · have hpos := norm_toLp_ternaryKeyVec_pos' hk seq (i := i) (by omega)
    rw [show WithLp.toLp 2 (stdUnitKeyVec k seq i) =
      ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖⁻¹ • WithLp.toLp 2 (ternaryKeyVec k seq i) by
      ext s; simp [stdUnitKeyVec, hi0],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma std_dotProduct_unit_self {S : ℕ} {w : Fin S → ℝ} (hw : ‖WithLp.toLp 2 w‖ = 1) :
    dotProduct w w = 1 := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by rw [hw, one_pow]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)] at hsq
  rw [dotProduct, show (∑ s : Fin S, w s * w s) = ∑ s : Fin S, ‖w s‖ ^ 2 from
    Finset.sum_congr rfl fun s _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq], hsq]

private lemma std_two_mul_dotProduct_eq {S : ℕ} {u v : Fin S → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    2 * dotProduct u v = 2 - ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 := by
  have hdiff : ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = ∑ s : Fin S, (u s - v s) ^ 2 := by
    rw [show WithLp.toLp 2 u - WithLp.toLp 2 v = WithLp.toLp 2 (u - v) by ext s; rfl,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hexp : (∑ s : Fin S, (u s - v s) ^ 2) =
      dotProduct u u + dotProduct v v - 2 * dotProduct u v := by
    simp only [dotProduct]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [std_dotProduct_unit_self hu, std_dotProduct_unit_self hv]

private lemma std_dotProduct_unit_le_one {S : ℕ} {u v : Fin S → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) : dotProduct u v ≤ 1 := by
  linarith [std_two_mul_dotProduct_eq hu hv,
    sq_nonneg ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖]

private lemma tendsto_sum_finset' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {v : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (v i))) :
    Filter.Tendsto (fun κ ↦ ∑ i ∈ s, f i κ) Filter.atTop (nhds (∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of the ideal Layer 3 prediction `stdIdealPredict k` to `condKGram k` as
`κ₃ → ∞`. -/
lemma tendsto_stdIdealPredict_condKGram {k T S : ℕ} (hk : 1 ≤ k) (hT : k + 1 ≤ T)
    (seq : Fin T → Fin S) (hne : (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty) (x : Fin S) :
    Filter.Tendsto (fun κ₃ ↦ stdIdealPredict k (by omega) κ₃ seq x) Filter.atTop
      (nhds (condKGram k seq x)) := by
  have hT_pos : 0 < T := by omega
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
  let M := matchIndices k seq last
  have hMs : M ⊆ NeuralNetwork.causalMask T last := by
    dsimp only [M]; rw [matchIndices_def]; exact Finset.filter_subset _ _
  let zStar : ℝ := 3 * ((3 : ℝ) ^ k + 1) / 4
  have hz_last : stdIdealZ k last = zStar := by
    simp [stdIdealZ, show last.val ≠ 0 by dsimp [last]; omega,
      Nat.min_eq_left (show k ≤ last.val by dsimp [last]; omega), zStar]
  let c : ℝ := 2 * (zStar ^ 2 + 1)
  let δ : ℝ := ((3 : ℝ) ^ (-(k : ℤ))) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (zpow_pos (by norm_num) _)
  have hon : ∀ᶠ κ₃ in Filter.atTop, ∀ i ∈ M, |stdIdealScore3 k κ₃ seq last i - κ₃ * c| ≤ 0 :=
    Filter.Eventually.of_forall fun κ₃ i hiM ↦ by
      have hik : k ≤ i.val := le_val_of_mem_matchIndices hiM
      have hi_ne0 : i.val ≠ 0 := by omega
      have hzi : stdIdealZ k i = zStar := by simp [stdIdealZ, hi_ne0, Nat.min_eq_left hik, zStar]
      have hv_eq_u : stdUnitKeyVec k seq i = stdUnitQueryVec k seq last := by
        simp [stdUnitKeyVec, hi_ne0, stdUnitQueryVec,
          ternaryKeyVec_eq_ternaryQueryVec_of_historyMatches (mem_matchIndices_iff.mp hiM).2]
      have hdot : dotProduct (stdUnitKeyVec k seq i) (stdUnitQueryVec k seq last) = 1 := by
        rw [hv_eq_u]; exact std_dotProduct_unit_self (norm_toLp_stdUnitQueryVec hk seq last)
      rw [show stdIdealScore3 k κ₃ seq last i = κ₃ * c by
        simp only [stdIdealScore3, hzi, hz_last, hdot, c]; ring]; simp
  have hoff : ∀ᶠ κ₃ in Filter.atTop, ∀ j ∈ NeuralNetwork.causalMask T last, j ∉ M →
      stdIdealScore3 k κ₃ seq last j ≤ κ₃ * (c - δ) + 0 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with κ₃ hκ₃ j hj hjM
    have hj_le : j.val ≤ last.val := NeuralNetwork.mem_causalMask_iff.mp hj
    have hnot : ¬ HistoryMatches k seq j last := fun hm ↦ hjM (mem_matchIndices_iff.mpr ⟨hj_le, hm⟩)
    have hsc_le : 2 * (stdIdealZ k j * stdIdealZ k last +
        dotProduct (stdUnitKeyVec k seq j) (stdUnitQueryVec k seq last)) ≤ c - δ := by
      by_cases hjk : k ≤ j.val
      · have hj_ne0 : j.val ≠ 0 := by omega
        have hzj : stdIdealZ k j = zStar := by simp [stdIdealZ, hj_ne0, Nat.min_eq_left hjk, zStar]
        have herr := (lemma_normerror hk seq hjk (by dsimp [last]; omega) hnot).2.2
        rw [← (by ext s; simp [stdUnitKeyVec, hj_ne0, stdUnitQueryVec] :
          WithLp.toLp 2 (stdUnitKeyVec k seq j) - WithLp.toLp 2 (stdUnitQueryVec k seq last) =
            (‖WithLp.toLp 2 (ternaryKeyVec k seq j)‖⁻¹ • WithLp.toLp 2 (ternaryKeyVec k seq j)) -
            (‖WithLp.toLp 2 (ternaryQueryVec k seq last)‖⁻¹ •
              WithLp.toLp 2 (ternaryQueryVec k seq last)))] at herr
        have hsq : δ ≤ ‖WithLp.toLp 2 (stdUnitKeyVec k seq j) -
            WithLp.toLp 2 (stdUnitQueryVec k seq last)‖ ^ 2 :=
          pow_le_pow_left₀ (zpow_pos (by norm_num) _).le herr 2
        have hpol := std_two_mul_dotProduct_eq
          (norm_toLp_stdUnitKeyVec hk seq j) (norm_toLp_stdUnitQueryVec hk seq last)
        rw [hzj, hz_last]; dsimp only [c]; linarith
      · have hzStar_ge : 3 ≤ zStar := by
          dsimp only [zStar]
          linarith [show (3 : ℝ) ≤ (3 : ℝ) ^ k by
            simpa using pow_le_pow_right₀ (a := 3) (by norm_num) hk]
        have hδ_le_one : δ ≤ 1 := by
          dsimp only [δ]
          nlinarith [zpow_le_one_of_nonpos₀ (a := (3 : ℝ)) (by norm_num)
              (show -(k : ℤ) ≤ 0 by omega),
            (zpow_pos (a := (3 : ℝ)) (by norm_num) (-(k : ℤ))).le]
        have hzj_le : stdIdealZ k j ≤ zStar - 3 / 2 := by
          by_cases hj0 : j.val = 0
          · simp only [stdIdealZ, hj0, ↓reduceIte]; linarith
          · simp only [stdIdealZ, hj0, ↓reduceIte]
            have hpow : (3 : ℝ) ^ (min k j.val) ≤ (3 : ℝ) ^ (k - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h3k_split : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
            have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
            dsimp only [zStar]; linarith
        have hdot_le := std_dotProduct_unit_le_one
          (norm_toLp_stdUnitKeyVec hk seq j) (norm_toLp_stdUnitQueryVec hk seq last)
        rw [hz_last]
        have hmul_le := mul_le_mul_of_nonneg_right hzj_le (show 0 ≤ zStar by linarith)
        dsimp only [c]; nlinarith
    rw [add_zero, show stdIdealScore3 k κ₃ seq last j =
      κ₃ * (2 * (stdIdealZ k j * stdIdealZ k last +
      dotProduct (stdUnitKeyVec k seq j) (stdUnitQueryVec k seq last))) by
      simp only [stdIdealScore3]; ring]
    exact mul_le_mul_of_nonneg_left hsc_le hκ₃
  have hsoft : ∀ i ∈ NeuralNetwork.causalMask T last,
      Filter.Tendsto
        (fun κ₃ ↦ (NeuralNetwork.causalMask T last).softmax (stdIdealScore3 k κ₃ seq last) i)
        Filter.atTop (nhds (if i ∈ M then (M.card : ℝ)⁻¹ else 0)) := fun i hi ↦
    tendsto_softmax_uniform_of_gap hMs hne hδ_pos tendsto_const_nhds hon hoff i hi
  have hsum_lim : (∑ i ∈ NeuralNetwork.causalMask T last,
      (if i ∈ M then (M.card : ℝ)⁻¹ else 0) * oneHotVec (seq i) x) = condKGram k seq x := by
    simp_rw [show ∀ i : Fin T, (if i ∈ M then (M.card : ℝ)⁻¹ else 0) * oneHotVec (seq i) x =
      if i ∈ M then (M.card : ℝ)⁻¹ * oneHotVec (seq i) x else 0 from fun _ ↦ by split_ifs <;> ring]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hMs, ← Finset.mul_sum, inv_mul_eq_div,
      condKGram_eq_sum_oneHotVec k hT_pos seq x]
  exact tendsto_relu_of_nonneg (condKGram_nonneg k seq x)
    (hsum_lim ▸ tendsto_sum_finset' _ fun i hi ↦ (hsoft i hi).mul_const _)

private lemma exp_nat_mul_log_three' (m : ℕ) :
    Real.exp ((m : ℝ) * Real.log 3) = (3 : ℝ) ^ m := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- Closed form for `(∑ r : Fin m, 3^(r+1) * 3^(r+1)) / (∑ r : Fin m, 3^(r+1))`. -/
lemma ratio_pow_nine_three' {m : ℕ} (hm : 1 ≤ m) :
    (∑ r : Fin m, (3 : ℝ) ^ (r.val + 1) * (3 : ℝ) ^ (r.val + 1)) /
      (∑ r : Fin m, (3 : ℝ) ^ (r.val + 1)) = 3 * ((3 : ℝ) ^ m + 1) / 4 := by
  have hden : (∑ r : Fin m, (3 : ℝ) ^ (r.val + 1)) = 3 * ((3 : ℝ) ^ m - 1) / 2 := by
    have hs : ∀ r : Fin m, (3 : ℝ) ^ (r.val + 1) = 3 * (3 : ℝ) ^ r.val := fun r ↦ by
      rw [pow_succ']
    simp_rw [hs, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
      geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
    ring
  have hnum : (∑ r : Fin m, (3 : ℝ) ^ (r.val + 1) * (3 : ℝ) ^ (r.val + 1)) =
      9 * ((9 : ℝ) ^ m - 1) / 8 := by
    have hs : ∀ r : Fin m, (3 : ℝ) ^ (r.val + 1) * (3 : ℝ) ^ (r.val + 1) = 9 * (9 : ℝ) ^ r.val :=
      fun r ↦ by
        rw [← mul_pow, pow_succ', show (3 * 3 : ℝ) = 9 by norm_num]
    simp_rw [hs, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
      geom_sum_eq (by norm_num : (9 : ℝ) ≠ 1)]
    ring
  have h9 : (9 : ℝ) ^ m - 1 = ((3 : ℝ) ^ m - 1) * ((3 : ℝ) ^ m + 1) := by
    have hpow : (9 : ℝ) ^ m = ((3 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow]; ring
  have hpos : (3 : ℝ) ^ m - 1 ≠ 0 := by
    linarith [show (3 : ℝ) ≤ (3 : ℝ) ^ m by simpa using pow_le_pow_right₀ (a := 3) (by norm_num) hm]
  rw [hnum, hden, h9]; field_simp [hpos]; ring

/-- Convergence of tilted causal attention averages under asymptotically vanishing score errors. -/
lemma tendsto_tilted_causal_sum' {d T : ℕ} (hd : ℝ → RelPosHead d)
    (X : ℝ → Fin T → Fin d → ℝ) (t : Fin T) (P : Fin T → Prop) [DecidablePred P]
    (hM_ne : ((NeuralNetwork.causalMask T t).filter P).Nonempty)
    (hsc : ∃ η : ℝ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ᶠ κ in Filter.atTop, ∀ j : Fin T,
        |(hd κ).score (X κ) t j -
          (if P j then κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0)| ≤ η κ)
    (val : ℝ → Fin T → ℝ) (val₀ : Fin T → ℝ)
    (hval : ∀ j : Fin T, Filter.Tendsto (fun κ ↦ val κ j) Filter.atTop (nhds (val₀ j))) :
    let M := (NeuralNetwork.causalMask T t).filter P
    Filter.Tendsto
      (fun κ ↦ ∑ j ∈ NeuralNetwork.causalMask T t, (hd κ).attnWeights (X κ) t j * val κ j)
      Filter.atTop (nhds ((∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val) * val₀ m) /
        ∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val))) := by
  intro M
  rcases hsc with ⟨η, hη, hsc_ev⟩
  let r : Fin T → ℝ := fun j ↦ ((t.val - j.val : ℕ) : ℝ) * Real.log 3
  have hMs : M ⊆ NeuralNetwork.causalMask T t := Finset.filter_subset _ _
  have hon : ∀ᶠ κ in Filter.atTop, ∀ m ∈ M,
      |(hd κ).score (X κ) t m - (κ * 1 + r m)| ≤ η κ := by
    filter_upwards [hsc_ev] with κ hκ m hm
    have hmP : P m := (Finset.mem_filter.mp hm).2
    simpa [hmP, r] using hκ m
  have hoff : ∀ᶠ κ in Filter.atTop, ∀ j ∈ NeuralNetwork.causalMask T t, j ∉ M →
      (hd κ).score (X κ) t j ≤ κ * (1 - 1) + 1 := by
    filter_upwards [hsc_ev, hη.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with
        κ hκ hη1 j hj hjM
    have hjP : ¬ P j := fun hP ↦ hjM (Finset.mem_filter.mpr ⟨hj, hP⟩)
    have hbd := hκ j
    simp only [hjP, ↓reduceIte, sub_zero] at hbd
    have : (hd κ).score (X κ) t j ≤ η κ := (abs_le.mp hbd).2
    linarith [show κ * (1 - 1) + 1 = 1 by ring]
  have hexp_eq : (∑ m ∈ M, Real.exp (r m)) = ∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val) :=
    Finset.sum_congr rfl fun m _ ↦ exp_nat_mul_log_three' _
  have hlim_eq : (∑ j ∈ NeuralNetwork.causalMask T t,
      (if j ∈ M then Real.exp (r j) / ∑ m ∈ M, Real.exp (r m) else 0) * val₀ j) =
      (∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val) * val₀ m) / ∑ m ∈ M, (3 : ℝ) ^ (t.val - m.val) := by
    simp_rw [show ∀ j : Fin T,
      (if j ∈ M then Real.exp (r j) / ∑ m ∈ M, Real.exp (r m) else 0) * val₀ j =
        if j ∈ M then (Real.exp (r j) * val₀ j) / ∑ m ∈ M, Real.exp (r m) else 0 from
      fun _ ↦ by split_ifs <;> ring]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hMs, ← Finset.sum_div, hexp_eq]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [exp_nat_mul_log_three']
  rw [← hlim_eq]
  refine tendsto_sum_finset' _ fun j hj ↦ ?_
  have hsoft : Filter.Tendsto (fun κ ↦ (hd κ).attnWeights (X κ) t j) Filter.atTop
      (nhds (if j ∈ M then Real.exp (r j) / ∑ m ∈ M, Real.exp (r m) else 0)) := by
    have hmem : ∀ κ, (hd κ).attnWeights (X κ) t j =
        (NeuralNetwork.causalMask T t).softmax (fun s ↦ (hd κ).score (X κ) t s) j :=
      fun κ ↦ RelPosHead.attnWeights_of_mem _ _ _ hj
    simp_rw [hmem]
    exact tendsto_softmax_tilted_of_gap hMs hM_ne zero_lt_one r hη hon hoff j hj
  exact hsoft.mul (hval j)

/-- Convergence `(κ ^ n)⁻¹ → 0` as `κ → ∞` for `0 < n`. -/
lemma tendsto_inv_pow_atTop (n : ℕ) (hn : 0 < n) :
    Filter.Tendsto (fun κ : ℝ ↦ (κ ^ n)⁻¹) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun κ : ℝ ↦ κ⁻¹) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨ε⁻¹ + 1, fun κ hκ ↦ ?_⟩
    have hκ_pos : 0 < κ := by linarith [inv_pos.mpr hε]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr hκ_pos.le)]
    exact inv_lt_of_inv_lt₀ hε (by linarith)
  induction n, hn using Nat.le_induction with
  | base => simpa using h1
  | succ k hk ih =>
    simpa [pow_succ, mul_inv] using h1.mul ih

/-! ### Equational Interface Lemmas for Downstream Module Proofs -/

lemma stdHalfLN_apply {d₀ : ℕ} (v : Fin d₀ → ℝ) (a : Fin d₀) :
    stdHalfLN v a = Real.sqrt (d₀ : ℝ) * ‖WithLp.toLp 2 v‖⁻¹ * v a := by rfl

lemma hblock'_val {S : ℕ} (b : Fin 6) (s : Fin S) :
    (hblock' b s).val = 3 + b.val * S + s.val := by rfl

lemma hslot0_lt_three (S : ℕ) : (hslot0 S).val < 3 := by simp [hslot0]
lemma hslot1_lt_three (S : ℕ) : (hslot1 S).val < 3 := by simp [hslot1]
lemma hslot2_lt_three (S : ℕ) : (hslot2 S).val < 3 := by simp [hslot2]

lemma hblock'_ne_hslot0 {S : ℕ} (b : Fin 6) (s : Fin S) : hblock' b s ≠ hslot0 S := by
  intro h; have := Fin.val_eq_of_eq h; dsimp [hblock', hslot0] at this; omega

lemma halfPlaceBlock_apply_zero_of_lt_three {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ)
    {a : Fin (6 * S + 3)} (ha : a.val < 3) : halfPlaceBlock dst v a = 0 :=
  halfPlaceBlock_lt_three dst v ha

lemma halfPlaceBlock_apply_zero_of_not_mem {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ)
    {a : Fin (6 * S + 3)} (ha : ¬ (3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S)) :
    halfPlaceBlock dst v a = 0 := by
  simp [halfPlaceBlock, ha]

lemma halfPlaceBlock_eq_zero_or_eq_zero_of_ne {S : ℕ} {b₁ b₂ : Fin 6} (hb : b₁ ≠ b₂)
    (u v : Fin S → ℝ) (a : Fin (6 * S + 3)) :
    halfPlaceBlock b₁ u a = 0 ∨ halfPlaceBlock b₂ v a = 0 := by
  by_cases ha : 3 + b₁.val * S ≤ a.val ∧ a.val < 3 + (b₁.val + 1) * S
  · right
    apply halfPlaceBlock_apply_zero_of_not_mem
    intro ⟨h1, h2⟩
    have ha2 : a.val < 3 + (b₁.val * S + S) := by rw [← Nat.add_one_mul]; exact ha.2
    have h2' : a.val < 3 + (b₂.val * S + S) := by rw [← Nat.add_one_mul]; exact h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb) with h | h
    · have := Nat.mul_le_mul_right S h; rw [Nat.add_one_mul] at this; omega
    · have := Nat.mul_le_mul_right S h; rw [Nat.add_one_mul] at this; omega
  · left; exact halfPlaceBlock_apply_zero_of_not_mem b₁ u ha

lemma halfPlaceBlock_abs_le {S : ℕ} (dst : Fin 6) (v : Fin S → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ s : Fin S, |v s| ≤ B) (a : Fin (6 * S + 3)) :
    |halfPlaceBlock dst v a| ≤ B := by
  by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
  · simp only [halfPlaceBlock, ha]; exact hv _
  · rw [halfPlaceBlock_apply_zero_of_not_mem dst v ha, abs_zero]; exact hB

lemma tendsto_halfPlaceBlock_apply {S : ℕ} (dst : Fin 6) (f : ℝ → Fin S → ℝ) (v₀ : Fin S → ℝ)
    (hf : ∀ s, Filter.Tendsto (fun κ ↦ f κ s) Filter.atTop (nhds (v₀ s)))
    (a : Fin (6 * S + 3)) :
    Filter.Tendsto (fun κ ↦ halfPlaceBlock dst (f κ) a) Filter.atTop
      (nhds (halfPlaceBlock dst v₀ a)) := by
  by_cases ha : 3 + dst.val * S ≤ a.val ∧ a.val < 3 + (dst.val + 1) * S
  · simp only [halfPlaceBlock, ha]; exact hf _
  · simp only [halfPlaceBlock, ha]; exact tendsto_const_nhds

lemma halfPosKWindow_hslot1 (W : ℕ → Prop) [DecidablePred W] (S l : ℕ) :
    halfPosKWindow W S l (hslot1 S) = if W l then 1 else 0 := by
  have h10 : hslot1 S ≠ hslot0 S := fun h ↦ by
    have := Fin.val_eq_of_eq h; simp [hslot1, hslot0] at this
  simp [halfPosKWindow]

lemma halfPosKWindow_hslot2 (W : ℕ → Prop) [DecidablePred W] (S l : ℕ) :
    halfPosKWindow W S l (hslot2 S) = if W l then (l : ℝ) * Real.log 3 else 0 := by
  have h21 : hslot2 S ≠ hslot1 S := fun h ↦ by
    have := Fin.val_eq_of_eq h; simp [hslot2, hslot1] at this
  simp [halfPosKWindow, h21]

lemma halfPosV2_hslot0 (k S lag : ℕ) :
    halfPosV2 k S lag (hslot0 S) = if 1 ≤ lag ∧ lag ≤ k then (3 : ℝ) ^ lag else 0 := by
  simp [halfPosV2]

lemma halfPosV2_of_ne (k S lag : ℕ) {a : Fin (6 * S + 3)} (ha : a ≠ hslot0 S) :
    halfPosV2 k S lag a = 0 := by
  simp [halfPosV2, ha]

lemma stdConstDepthModel_emb (k S : ℕ) (κ κ₃ : ℝ) (s : Fin S) :
    (stdConstDepthModel k S κ κ₃).emb s =
      antipodalVec (halfPlaceBlock 0 ((κ ^ 4)⁻¹ • oneHotVec s)) := by rfl

lemma stdConstDepthModel_layers_zero (k S : ℕ) (κ κ₃ : ℝ) :
    let s0inv := (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹
    (stdConstDepthModel k S κ κ₃).layers ⟨0, by omega⟩ =
      stdLayerFromHalf
        (s0inv • halfPosQueryMat S κ) (halfSlot12ProjMat S)
        (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1)
        (halfPosKWindow (· < k) S) 0
        (halfCopyMat 1 1) (s0inv • halfCopyMat 1 2) := by
  simp [stdConstDepthModel]

lemma stdConstDepthModel_layers_one (k S : ℕ) (κ κ₃ : ℝ) :
    let s0inv := (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹
    (stdConstDepthModel k S κ κ₃).layers ⟨1, by omega⟩ =
      stdLayerFromHalf
        ((κ ^ 4 * s0inv) • halfPosQueryMat S κ) (halfSlot12ProjMat S)
        (halfLayer2ValMat S (κ ^ 5 * s0inv))
        (halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S) (halfPosV2 k S)
        (halfCopyMat 3 3) ((κ ^ 2 * s0inv) • halfCopyMat 3 4) := by
  simp [stdConstDepthModel]

lemma stdConstDepthModel_layers_two (k S : ℕ) (κ κ₃ : ℝ) :
    let s0inv := (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹
    (stdConstDepthModel k S κ κ₃).layers ⟨2, by omega⟩ =
      stdLayerFromHalf
        (halfSlot0BlockMat 2 (2 * κ₃ * κ ^ 2 * s0inv) (2 * κ₃ * κ ^ 2 * s0inv))
        (halfSlot0BlockMat 4 (κ ^ 2 * s0inv) s0inv)
        ((κ ^ 6 * s0inv) • halfCopyMat 0 5) 0 0
        (halfCopyMat 4 4) (halfCopyMat 4 3) := by
  simp [stdConstDepthModel]

lemma stdConstDepthModel_outLinear (k S : ℕ) (κ κ₃ : ℝ) :
    (stdConstDepthModel k S κ κ₃).outLinear = stdOutReadout S := by rfl

lemma stdUnitQueryVec_apply (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (n : Fin T) (s : Fin S) :
    stdUnitQueryVec k seq n s =
      ‖WithLp.toLp 2 (ternaryQueryVec k seq n)‖⁻¹ * ternaryQueryVec k seq n s := by rfl

lemma stdUnitKeyVec_zero (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) {i : Fin T} (hi : i.val = 0) :
    stdUnitKeyVec k seq i = oneHotVec (seq i) := by
  simp [stdUnitKeyVec, hi]

lemma stdUnitKeyVec_pos (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) {i : Fin T} (hi : i.val ≠ 0) :
    stdUnitKeyVec k seq i =
      ‖WithLp.toLp 2 (ternaryKeyVec k seq i)‖⁻¹ • ternaryKeyVec k seq i := by
  simp [stdUnitKeyVec, hi]

lemma stdIdealZ_zero (k : ℕ) {T : ℕ} {i : Fin T} (hi : i.val = 0) : stdIdealZ k i = 0 := by
  simp [stdIdealZ, hi]

lemma stdIdealZ_pos (k : ℕ) {T : ℕ} {i : Fin T} (hi : i.val ≠ 0) :
    stdIdealZ k i = 3 * ((3 : ℝ) ^ (min k i.val) + 1) / 4 := by
  simp [stdIdealZ, hi]

lemma stdIdealScore3_def (k : ℕ) {T S : ℕ} (κ₃ : ℝ) (seq : Fin T → Fin S) (n i : Fin T) :
    stdIdealScore3 k κ₃ seq n i =
      2 * κ₃ * (stdIdealZ k i * stdIdealZ k n +
        dotProduct (stdUnitKeyVec k seq i) (stdUnitQueryVec k seq n)) := by rfl

lemma stdIdealPredict_def (k : ℕ) {T S : ℕ} (hT : 0 < T) (κ₃ : ℝ)
    (seq : Fin T → Fin S) (x : Fin S) :
    stdIdealPredict k hT κ₃ seq x =
      let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
      NeuralNetwork.relu (∑ i ∈ NeuralNetwork.causalMask T last,
        (NeuralNetwork.causalMask T last).softmax (stdIdealScore3 k κ₃ seq last) i *
          oneHotVec (seq i) x) := by rfl

lemma stdLayerFromHalf_attn_heads_zero {d₀ : ℕ}
    (wQ wK wV : Matrix (Fin d₀) (Fin d₀) ℝ) (posK posV : ℕ → Fin d₀ → ℝ)
    (w1 w2 : Matrix (Fin d₀) (Fin d₀) ℝ) :
    (stdLayerFromHalf wQ wK wV posK posV w1 w2).attn.heads 0 =
      ⟨halfLiftMat wQ, halfLiftMat wK, antipodalLiftMat wV,
        fun l ↦ antipodalVec (posK l), fun l ↦ antipodalVec (posV l)⟩ := by
  simp [stdLayerFromHalf]

end Papers.arxiv_2407_17686
