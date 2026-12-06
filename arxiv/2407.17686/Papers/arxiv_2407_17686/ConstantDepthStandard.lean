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

public import Papers.arxiv_2407_17686.SoftmaxApprox

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2407_17686.ConstantDepth
import Papers.arxiv_2407_17686.StandardLayerHalf

/-!
# Constant-Depth Standard Pre-LN Transformer Construction (`Figure 1`)

This module extends Section 5 of `arXiv:2407.17686v1` (`constant-depth.tex:6`, `main.tex:476-535`)
under standard Lean axioms, proving that a 3-layer, 1-head-per-layer standard Pre-LN transformer
(`StandardTransformer` from `Figure 1`, with `LN1` before attention and `LN2` before FFN) with
relative position encodings and unregularized coordinatewise layer normalization (`eps = 0`)
uniformly represents the conditional $k$-gram model for every order $k \in \mathbb{N}$ using
embedding dimension $12 S + 6 = O(S)$ independent of $k$ and $T$.

## Main declarations

- `Papers.arxiv_2407_17686.theorem_main_standard`: `StandardRepresentsCondKGram k S 3 (12 * S + 6)
  (fun _ ↦ 1)` for every `k S : ℕ`.
- `Papers.arxiv_2407_17686.exists_constant_depth_standard_represents_condKGram`: uniform $O(S)$
  constant-depth expressivity across all `k : ℕ` for the `Figure 1` Pre-LN architecture.
- `Papers.arxiv_2407_17686.exists_nonvacuous_constant_depth_standard_condKGram`: concrete
  non-vacuity witness at $k = 2, S = 2, T = 6$ with interior probability $0 < p < 1$.

## Source correspondence

From `arXiv:2407.17686v1`:

- `main.tex:476-535` (`Figure 1`) and `constant-depth.tex:6, 130-132`: `theorem_main_standard`,
  `exists_constant_depth_standard_represents_condKGram`.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Layer 1 and Layer 2 Hidden-State Definitions and Asymptotics -/

private lemma continuous_norm_toLp {n : ℕ} :
    Continuous (fun v : Fin n → ℝ ↦ ‖WithLp.toLp 2 v‖) := by
  have heq : (fun v : Fin n → ℝ ↦ ‖WithLp.toLp 2 v‖) =
      fun v ↦ Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) := by
    ext v; rw [EuclideanSpace.norm_eq]
  rw [heq]
  have hsum : Continuous (fun v : Fin n → ℝ ↦ ∑ i : Fin n, ‖v i‖ ^ 2) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).norm.pow 2).add ih
  exact Continuous.sqrt hsum

private lemma tendsto_sum_finset'' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {v : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (v i))) :
    Filter.Tendsto (fun κ ↦ ∑ i ∈ s, f i κ) Filter.atTop (nhds (∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma oneHotVec_le_one {S : ℕ} (x y : Fin S) : oneHotVec x y ≤ 1 := by
  by_cases h : x = y <;> simp [oneHotVec_apply, h, eq_comm]

private noncomputable def stdV0 {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ) (t : Fin T) :
    Fin (6 * S + 3) → ℝ :=
  halfPlaceBlock 0 ((κ ^ 4)⁻¹ • oneHotVec (seq t))

private noncomputable def stdAvg1 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) (s : Fin S) : ℝ :=
  let s0inv := (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹
  let hd1 : RelPosHead (2 * (6 * S + 3)) :=
    ⟨halfLiftMat (s0inv • halfPosQueryMat S κ), halfLiftMat (halfSlot12ProjMat S),
      antipodalLiftMat (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1),
      fun l ↦ antipodalVec (halfPosKWindow (· < k) S l), fun _ ↦ antipodalVec 0⟩
  ∑ i ∈ NeuralNetwork.causalMask T t,
    hd1.attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i *
      oneHotVec (seq i) s

private noncomputable def stdXTilde1 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) : Fin (6 * S + 3) → ℝ :=
  stdV0 seq κ t + halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t)

private noncomputable def stdF1 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) (s : Fin S) : ℝ :=
  (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * stdHalfLN (stdXTilde1 k seq κ t) (hblock' 1 s)

private noncomputable def stdV1 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) : Fin (6 * S + 3) → ℝ :=
  stdXTilde1 k seq κ t + halfPlaceBlock 2 (stdF1 k seq κ t)

private noncomputable def stdZ2 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) : ℝ :=
  let s0inv := (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹
  let hd2 : RelPosHead (2 * (6 * S + 3)) :=
    ⟨halfLiftMat ((κ ^ 4 * s0inv) • halfPosQueryMat S κ), halfLiftMat (halfSlot12ProjMat S),
      antipodalLiftMat (halfLayer2ValMat S (κ ^ 5 * s0inv)),
      fun l ↦ antipodalVec (halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S l),
      fun l ↦ antipodalVec (halfPosV2 k S l)⟩
  ∑ i ∈ NeuralNetwork.causalMask T t,
    hd2.attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV1 k seq κ j))) t i *
      (if 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k then (3 : ℝ) ^ (t.val - i.val) else 0)

private noncomputable def stdAvg2 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) (s : Fin S) : ℝ :=
  let s0inv := (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹
  let hd2 : RelPosHead (2 * (6 * S + 3)) :=
    ⟨halfLiftMat ((κ ^ 4 * s0inv) • halfPosQueryMat S κ), halfLiftMat (halfSlot12ProjMat S),
      antipodalLiftMat (halfLayer2ValMat S (κ ^ 5 * s0inv)),
      fun l ↦ antipodalVec (halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S l),
      fun l ↦ antipodalVec (halfPosV2 k S l)⟩
  ∑ i ∈ NeuralNetwork.causalMask T t,
    hd2.attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV1 k seq κ j))) t i *
      (‖WithLp.toLp 2 (stdV1 k seq κ i)‖⁻¹ * oneHotVec (seq i) s)

private noncomputable def stdXTilde2 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) : Fin (6 * S + 3) → ℝ :=
  stdV1 k seq κ t + (fun a ↦ if a = hslot0 S then stdZ2 k seq κ t else 0) +
    halfPlaceBlock 3 (κ • stdAvg2 k seq κ t)

private noncomputable def stdF2 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) (s : Fin S) : ℝ :=
  (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * stdHalfLN (stdXTilde2 k seq κ t) (hblock' 3 s)

private noncomputable def stdV2 (k : ℕ) {T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ)
    (t : Fin T) : Fin (6 * S + 3) → ℝ :=
  stdXTilde2 k seq κ t + halfPlaceBlock 4 ((κ ^ 2) • stdF2 k seq κ t)

private lemma stdV0_ne {T S : ℕ} (seq : Fin T → Fin S) {κ : ℝ} (hκ : 1 ≤ κ) (j : Fin T) :
    stdV0 seq κ j ≠ 0 := fun h0 ↦ by
  have hval := congr_fun h0 (hblock' 0 (seq j))
  simp only [stdV0, halfPlaceBlock_hblock_self, Pi.smul_apply, smul_eq_mul, oneHotVec_apply,
    ↓reduceIte, mul_one, Pi.zero_apply] at hval
  have : (0 : ℝ) < (κ ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
  linarith

private lemma stdHalfLN_stdV0 {T S : ℕ} (seq : Fin T → Fin S) {κ : ℝ} (hκ : 1 ≤ κ) (j : Fin T) :
    stdHalfLN (stdV0 seq κ j) =
      Real.sqrt ((6 * S + 3 : ℕ) : ℝ) • halfPlaceBlock 0 (oneHotVec (seq j)) := by
  have hc : (0 : ℝ) < (κ ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
  rw [show stdV0 seq κ j = (κ ^ 4)⁻¹ • halfPlaceBlock 0 (oneHotVec (seq j)) from
    halfPlaceBlock_smul 0 _ _, stdHalfLN_smul_pos hc]
  ext a
  rw [stdHalfLN_apply, norm_toLp_halfPlaceBlock, norm_toLp_oneHotVec, inv_one, mul_one,
    Pi.smul_apply, smul_eq_mul]

private lemma stdAvg1_nonneg {k T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ) (t : Fin T) (s : Fin S) :
    0 ≤ stdAvg1 k seq κ t s :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (RelPosHead.attnWeights_nonneg _ _ _ _) (oneHotVec_nonneg _ _)

private lemma stdAvg1_le_one {k T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ) (t : Fin T) (s : Fin S) :
    stdAvg1 k seq κ t s ≤ 1 := by
  calc stdAvg1 k seq κ t s
    _ ≤ ∑ i ∈ NeuralNetwork.causalMask T t, _ * 1 :=
        Finset.sum_le_sum fun _ _ ↦
          mul_le_mul_of_nonneg_left (oneHotVec_le_one _ _) (RelPosHead.attnWeights_nonneg _ _ _ _)
    _ = 1 := by simp_rw [mul_one]; exact RelPosHead.sum_attnWeights_causalMask _ _ t

private lemma stdV1_abs_le_three {k T S : ℕ} (seq : Fin T → Fin S) {κ : ℝ} (hκ : 1 ≤ κ)
    (t : Fin T) (a : Fin (6 * S + 3)) : |stdV1 k seq κ t a| ≤ 3 := by
  have hκ_pos : 0 < κ := by linarith
  have hs0_pos : (0 : ℝ) < Real.sqrt ((6 * S + 3 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs0_mul : (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * Real.sqrt ((6 * S + 3 : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ hs0_pos.ne'
  have hv0_bd : |stdV0 seq κ t a| ≤ 1 := by
    refine halfPlaceBlock_abs_le 0 _ zero_le_one (fun s ↦ ?_) a
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hκ_pos 4))]
    have h1 : (κ ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hκ)
    rw [abs_of_nonneg (oneHotVec_nonneg _ _)]
    nlinarith [oneHotVec_le_one (seq t) s, oneHotVec_nonneg (seq t) s]
  have hb1_bd : |halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) a| ≤ 1 := by
    refine halfPlaceBlock_abs_le 1 _ zero_le_one (fun s ↦ ?_) a
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hκ_pos 2))]
    have h1 : (κ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hκ)
    rw [abs_of_nonneg (stdAvg1_nonneg seq κ t s)]
    nlinarith [stdAvg1_le_one (k := k) seq κ t s, stdAvg1_nonneg (k := k) seq κ t s]
  have hf1_bd : ∀ s' : Fin S, |stdF1 k seq κ t s'| ≤ 1 := fun s' ↦ by
    have hle_norm : |stdF1 k seq κ t s'| ≤ ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (stdF1 k seq κ t)) s'
    have hf1_n_le : ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ≤ 1 := by
      have hsq : ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 ≤ 1 := by
        have hf1_eq : stdF1 k seq κ t =
            ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖⁻¹ • ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) := by
          ext s''
          simp only [stdF1, stdHalfLN_apply, Pi.smul_apply, smul_eq_mul, stdXTilde1, Pi.add_apply,
            stdV0, halfPlaceBlock_hblock_of_ne (by decide : (1 : Fin 6) ≠ 0),
            halfPlaceBlock_hblock_self, zero_add]
          field_simp [hs0_pos.ne']
        have h2_le : ‖WithLp.toLp 2 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t)‖ ≤
            ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖ := by
          rw [← norm_toLp_halfPlaceBlock (1 : Fin 6),
            EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          apply Real.sqrt_le_sqrt
          have hsum_x : ∑ b : Fin (6 * S + 3), ‖stdXTilde1 k seq κ t b‖ ^ 2 =
              (∑ b : Fin (6 * S + 3), ‖stdV0 seq κ t b‖ ^ 2) +
                ∑ b : Fin (6 * S + 3),
                  ‖halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) b‖ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [stdXTilde1, Pi.add_apply, Real.norm_eq_abs, sq_abs]
            rcases halfPlaceBlock_eq_zero_or_eq_zero_of_ne (by decide : (0 : Fin 6) ≠ 1)
                ((κ ^ 4)⁻¹ • oneHotVec (seq t)) ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) b with
                hb0 | hb1
            · have hb0' : stdV0 seq κ t b = 0 := hb0
              rw [hb0']; ring
            · rw [hb1]; ring
          simp only [Real.norm_eq_abs, sq_abs] at hsum_x ⊢
          change ∑ b : Fin (6 * S + 3), (halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) b) ^ 2 ≤
            ∑ b : Fin (6 * S + 3), (stdXTilde1 k seq κ t b) ^ 2
          linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ sq_nonneg (stdV0 seq κ t b)]
        rw [show WithLp.toLp 2 (stdF1 k seq κ t) =
            ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖⁻¹ •
              WithLp.toLp 2 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) from by ext s''; simp [hf1_eq],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow]
        by_cases hx0 : ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖ = 0
        · simp [hx0]
        · rw [← div_eq_inv_mul, div_le_one (sq_pos_of_ne_zero hx0)]
          exact pow_le_pow_left₀ (norm_nonneg _) h2_le 2
      nlinarith [norm_nonneg (WithLp.toLp 2 (stdF1 k seq κ t))]
    exact hle_norm.trans hf1_n_le
  have hb2_bd : |halfPlaceBlock 2 (stdF1 k seq κ t) a| ≤ 1 :=
    halfPlaceBlock_abs_le 2 _ zero_le_one hf1_bd a
  calc |stdV1 k seq κ t a|
    _ ≤ |stdXTilde1 k seq κ t a| + |halfPlaceBlock 2 (stdF1 k seq κ t) a| := abs_add_le _ _
    _ ≤ |stdV0 seq κ t a| + |halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) a| +
          |halfPlaceBlock 2 (stdF1 k seq κ t) a| := by gcongr; exact abs_add_le _ _
    _ ≤ 1 + 1 + 1 := by linarith
    _ = 3 := by norm_num

private lemma std_s0_pos (S : ℕ) : 0 < Real.sqrt ((6 * S + 3 : ℕ) : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))

private lemma std_s0_inv_mul (S : ℕ) :
    (Real.sqrt ((6 * S + 3 : ℕ) : ℝ))⁻¹ * Real.sqrt ((6 * S + 3 : ℕ) : ℝ) = 1 :=
  inv_mul_cancel₀ (std_s0_pos S).ne'

private lemma std_layer1_props {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S) (κ₃ : ℝ) :
    (∀ κ ≥ (1 : ℝ), (stdConstDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) =
      fun t ↦ antipodalVec (stdV1 k seq κ t)) ∧
    (∀ t s, Filter.Tendsto (fun κ ↦ stdF1 k seq κ t s) Filter.atTop
      (nhds (stdUnitQueryVec k seq t s))) ∧
    (∀ t, Filter.Tendsto (fun κ ↦ κ * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1|)
      Filter.atTop (nhds 0)) := by
  have hs0_pos : (0 : ℝ) < Real.sqrt ((6 * S + 3 : ℕ) : ℝ) := std_s0_pos S
  let s0 : ℝ := Real.sqrt ((6 * S + 3 : ℕ) : ℝ)
  let s0inv : ℝ := s0⁻¹
  have hs0_mul : s0inv * s0 = 1 := std_s0_inv_mul S
  let hd1 : ℝ → RelPosHead (2 * (6 * S + 3)) := fun κ ↦
    ⟨halfLiftMat (s0inv • halfPosQueryMat S κ), halfLiftMat (halfSlot12ProjMat S),
      antipodalLiftMat (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1),
      fun l ↦ antipodalVec (halfPosKWindow (· < k) S l), fun _ ↦ antipodalVec 0⟩
  have havg1_norm_le : ∀ κ t, ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ≤ 1 := fun κ t ↦ by
    have hsum1 : ∑ i ∈ NeuralNetwork.causalMask T t,
        (hd1 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i = 1 :=
      RelPosHead.sum_attnWeights_causalMask _ _ t
    have hvec : WithLp.toLp 2 (stdAvg1 k seq κ t) = ∑ i ∈ NeuralNetwork.causalMask T t,
        (hd1 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i •
          WithLp.toLp 2 (oneHotVec (seq i)) := by
      ext s; simp [stdAvg1, hd1, s0inv, s0, Finset.sum_apply]
    rw [hvec]
    calc ‖∑ i ∈ NeuralNetwork.causalMask T t,
          (hd1 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i •
            WithLp.toLp 2 (oneHotVec (seq i))‖
      _ ≤ ∑ i ∈ NeuralNetwork.causalMask T t,
          ‖(hd1 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i •
            WithLp.toLp 2 (oneHotVec (seq i))‖ := norm_sum_le _ _
      _ = ∑ i ∈ NeuralNetwork.causalMask T t,
          (hd1 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (RelPosHead.attnWeights_nonneg _ _ _ _),
            norm_toLp_oneHotVec, mul_one]
      _ = 1 := hsum1
  let M1 (t : Fin T) := (NeuralNetwork.causalMask T t).filter (fun i ↦ t.val - i.val < k)
  let N1 (t : Fin T) : ℝ := ∑ m ∈ M1 t, (3 : ℝ) ^ (t.val - m.val)
  let avg1_lim (t : Fin T) : Fin S → ℝ := (N1 t)⁻¹ • ternaryQueryVec k seq t
  have hN1_pos : ∀ t : Fin T, 0 < N1 t := fun t ↦
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun m _ ↦ by positivity)
      (Finset.mem_filter.mpr ⟨NeuralNetwork.self_mem_causalMask t, by omega⟩))
  have havg1_lim_ne : ∀ t : Fin T, avg1_lim t ≠ 0 := fun t h0 ↦ by
    have hpos := norm_toLp_ternaryQueryVec_pos' hk seq t
    have hq0 : ternaryQueryVec k seq t = 0 := by
      ext s
      have := congr_fun h0 s
      simp only [avg1_lim, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
      rcases this with hinv | hs
      · exact absurd (inv_eq_zero.mp hinv) (hN1_pos t).ne'
      · exact hs
    rw [hq0] at hpos; simp at hpos
  have havg1_lim_eq : ∀ t s,
      (∑ m ∈ M1 t, (3 : ℝ) ^ (t.val - m.val) * oneHotVec (seq m) s) / N1 t = avg1_lim t s := by
    intro t s
    dsimp only [avg1_lim]
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    congr 1
    rw [ternaryQueryVec_apply]
    refine Finset.sum_bij (fun m hm ↦ ⟨t.val - m.val, by
        have hm' := Finset.mem_filter.mp hm
        have hle := NeuralNetwork.mem_causalMask_iff.mp hm'.1
        exact lt_min hm'.2 (Nat.lt_succ_of_le (Nat.sub_le t.val m.val))⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ hm₁ m₂ hm₂ h ↦ Fin.ext (by
        have h1 := NeuralNetwork.mem_causalMask_iff.mp (Finset.mem_filter.mp hm₁).1
        have h2 := NeuralNetwork.mem_causalMask_iff.mp (Finset.mem_filter.mp hm₂).1
        have hv : t.val - m₁.val = t.val - m₂.val := Fin.val_eq_of_eq h
        omega))
      (fun r _ ↦
        have hrt : r.val ≤ t.val := Nat.lt_succ_iff.mp (lt_of_lt_of_le r.isLt (min_le_right _ _))
        have hrk : r.val < k := lt_of_lt_of_le r.isLt (min_le_left _ _)
        ⟨⟨t.val - r.val, by omega⟩, Finset.mem_filter.mpr
          ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega), by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
      (fun m hm ↦ by
        have h1 := NeuralNetwork.mem_causalMask_iff.mp (Finset.mem_filter.mp hm).1
        have hseq : (⟨t.val - (t.val - m.val), by omega⟩ : Fin T) = m :=
          Fin.ext (by dsimp; omega)
        rw [hseq])
  have havg1_tendsto : ∀ t s, Filter.Tendsto (fun κ ↦ stdAvg1 k seq κ t s) Filter.atTop
      (nhds (avg1_lim t s)) := by
    intro t s
    have hM1_ne : (M1 t).Nonempty := ⟨t, Finset.mem_filter.mpr
      ⟨NeuralNetwork.self_mem_causalMask t, by omega⟩⟩
    have hsc1 : ∃ η : ℝ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
        ∀ᶠ κ in Filter.atTop, ∀ j : Fin T,
          |(hd1 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV0 seq κ r))) t j -
            (if t.val - j.val < k then
              κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0)| ≤ η κ := by
      refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ j
      rw [show (hd1 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV0 seq κ r))) t j =
          dotProduct ((halfSlot12ProjMat S).mulVec (stdHalfLN (stdV0 seq κ j) +
              halfPosKWindow (· < k) S (t.val - j.val)))
            ((s0inv • halfPosQueryMat S κ).mulVec (stdHalfLN (stdV0 seq κ t))) from
        halfRelPosHead_score_antipodal _ _ _ _ _ _ t j]
      rw [Matrix.smul_mulVec, dotProduct_smul, stdHalfLN_stdV0 seq hκ j, stdHalfLN_stdV0 seq hκ t]
      have hv0_blk : ∀ s', (s0 • halfPlaceBlock 0 (oneHotVec (seq t))) (hblock' 0 s') =
          s0 * oneHotVec (seq t) s' := fun s' ↦ by simp [halfPlaceBlock_hblock_self]
      rw [dotProduct_halfSlot12_posQuery κ _ _ hv0_blk]
      have hs1 : (s0 • halfPlaceBlock 0 (oneHotVec (seq j)) +
          halfPosKWindow (· < k) S (t.val - j.val)) (hslot1 S) =
          if t.val - j.val < k then 1 else 0 := by
        simp [halfPlaceBlock_lt_three, hslot1_lt_three, halfPosKWindow_hslot1]
      have hs2 : (s0 • halfPlaceBlock 0 (oneHotVec (seq j)) +
          halfPosKWindow (· < k) S (t.val - j.val)) (hslot2 S) =
          if t.val - j.val < k then ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0 := by
        simp [halfPlaceBlock_lt_three, hslot2_lt_three, halfPosKWindow_hslot2]
      rw [hs1, hs2, smul_eq_mul, ← mul_assoc, hs0_mul, one_mul]
      by_cases hlt : t.val - j.val < k <;> simp [hlt]
    rw [← havg1_lim_eq t s]
    exact tendsto_tilted_causal_sum' hd1 (fun κ r ↦ antipodalVec (stdHalfLN (stdV0 seq κ r))) t
      (fun i ↦ t.val - i.val < k) hM1_ne hsc1 (fun _ i ↦ oneHotVec (seq i) s)
      (fun i ↦ oneHotVec (seq i) s) (fun _ ↦ tendsto_const_nhds)
  have hhidden1 : ∀ κ ≥ (1 : ℝ),
      (stdConstDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) =
        fun t ↦ antipodalVec (stdV1 k seq κ t) := fun κ hκ ↦ by
    ext t a
    rw [StandardTransformer.hiddenAt_succ]
    have hL := stdConstDepthModel_layers_zero k S κ κ₃
    dsimp only at hL
    rw [hL]
    have h_emb : (stdConstDepthModel k S κ κ₃).hiddenAt 0 seq 0 (by omega) =
        fun j ↦ antipodalVec (stdV0 seq κ j) := by
      ext j b; simp [stdConstDepthModel_emb, stdV0]
    rw [h_emb]
    have hval1 : ∀ i : Fin T,
        (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1).mulVec (stdHalfLN (stdV0 seq κ i) + 0) =
          (κ ^ 2)⁻¹ • halfPlaceBlock 1 (oneHotVec (seq i)) := fun i ↦ by
      rw [add_zero, stdHalfLN_stdV0 seq hκ i, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
        show (κ ^ 2)⁻¹ * s0inv * s0 = (κ ^ 2)⁻¹ from by rw [mul_assoc, hs0_mul, mul_one],
        halfCopyMat_mulVec_eq]
      congr 1; congr 1; ext s; exact halfPlaceBlock_hblock_self 0 (oneHotVec (seq i)) s
    have hsum_v : (∑ i ∈ NeuralNetwork.causalMask T t,
        (hd1 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i •
          (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1).mulVec (stdHalfLN (stdV0 seq κ i) + 0)) =
        halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) := by
      simp_rw [hval1, smul_smul, ← halfPlaceBlock_smul, ← halfPlaceBlock_sum]
      congr 1; ext s
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, stdAvg1, hd1, s0inv, s0,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hxT_ne : stdXTilde1 k seq κ t ≠ 0 := fun h0 ↦ by
      have hval := congr_fun h0 (hblock' 0 (seq t))
      simp only [stdXTilde1, Pi.add_apply, stdV0, halfPlaceBlock_hblock_self, Pi.smul_apply,
        smul_eq_mul, oneHotVec_apply, ↓reduceIte, mul_one,
        halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 1), add_zero, Pi.zero_apply] at hval
      have : (0 : ℝ) < (κ ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
      linarith
    have hstep := stdLayerFromHalf_eval_antipodal
      (s0inv • halfPosQueryMat S κ) (halfSlot12ProjMat S) (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1)
      (halfPosKWindow (· < k) S) 0 (halfCopyMat 1 1) (s0inv • halfCopyMat 1 2)
      (stdV0 seq κ) (stdV0_ne seq hκ) t
    have hxT_eq : stdV0 seq κ t + ∑ i ∈ NeuralNetwork.causalMask T t,
        (hd1 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV0 seq κ j))) t i •
          (((κ ^ 2)⁻¹ * s0inv) • halfCopyMat 0 1).mulVec (stdHalfLN (stdV0 seq κ i) + 0) =
        stdXTilde1 k seq κ t := by
      dsimp only [stdXTilde1]; rw [hsum_v]
    have hstep' := hstep (by
      rw [stdLayerFromHalf_attn_heads_zero]; simp only [Pi.zero_apply]; exact hxT_eq ▸ hxT_ne)
    rw [stdLayerFromHalf_attn_heads_zero] at hstep'
    simp only [Pi.zero_apply] at hstep'
    rw [hstep', hxT_eq]
    have hrelu_pos : ∀ s : Fin S,
        NeuralNetwork.relu ((halfCopyMat 1 1).mulVec
            (stdHalfLN (stdXTilde1 k seq κ t)) (hblock' 1 s)) =
          stdHalfLN (stdXTilde1 k seq κ t) (hblock' 1 s) := fun s ↦ by
      rw [halfCopyMat_mulVec_eq, halfPlaceBlock_hblock_self]
      apply NeuralNetwork.relu_eq_self_of_nonneg
      simp only [stdHalfLN_apply, stdXTilde1, Pi.add_apply,
        halfPlaceBlock_hblock_of_ne (by decide : (1 : Fin 6) ≠ 0), halfPlaceBlock_hblock_self,
        Pi.smul_apply, smul_eq_mul, zero_add, stdV0]
      exact mul_nonneg (mul_nonneg hs0_pos.le (inv_nonneg.mpr (norm_nonneg _)))
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) 2)) (stdAvg1_nonneg seq κ t s))
    have hffn1 : (s0inv • halfCopyMat 1 2).mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu
          ((halfCopyMat 1 1).mulVec (stdHalfLN (stdXTilde1 k seq κ t)))) =
        halfPlaceBlock 2 (stdF1 k seq κ t) := by
      rw [Matrix.smul_mulVec, halfCopyMat_mulVec_eq, ← halfPlaceBlock_smul]
      congr 1; ext s
      simp only [Pi.smul_apply, smul_eq_mul, NeuralNetwork.multidimAct_apply, stdF1, s0inv, s0]
      rw [hrelu_pos s]
    change (antipodalVec (stdXTilde1 k seq κ t + (s0inv • halfCopyMat 1 2).mulVec _)) a = _
    rw [hffn1]; rfl
  have hf1_tendsto : ∀ t s, Filter.Tendsto (fun κ ↦ stdF1 k seq κ t s) Filter.atTop
      (nhds (stdUnitQueryVec k seq t s)) := by
    intro t s
    let g : ℝ → Fin (6 * S + 3) → ℝ := fun κ ↦
      halfPlaceBlock 1 (stdAvg1 k seq κ t) + halfPlaceBlock 0 ((κ ^ 2)⁻¹ • oneHotVec (seq t))
    have hg_eq : ∀ᶠ κ in Filter.atTop, stdHalfLN (stdXTilde1 k seq κ t) = stdHalfLN (g κ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
      have hc : (0 : ℝ) < (κ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 2)
      rw [← stdHalfLN_smul_pos hc (g κ)]
      congr 1; ext a
      simp only [stdXTilde1, stdV0, g, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        halfPlaceBlock_smul]
      ring
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (halfPlaceBlock 1 (avg1_lim t))) := by
      refine tendsto_pi_nhds.mpr fun a ↦ ?_
      have h1 : Filter.Tendsto (fun κ ↦ halfPlaceBlock 1 (stdAvg1 k seq κ t) a) Filter.atTop
          (nhds (halfPlaceBlock 1 (avg1_lim t) a)) :=
        tendsto_halfPlaceBlock_apply 1 _ _ (havg1_tendsto t) a
      have h2 : Filter.Tendsto (fun κ ↦ halfPlaceBlock 0 (((κ ^ 2 : ℝ)⁻¹) • oneHotVec (seq t)) a)
          Filter.atTop (nhds 0) := by
        rw [show (0 : ℝ) = halfPlaceBlock 0 (0 : Fin S → ℝ) a by
          rw [← zero_smul ℝ (0 : Fin S → ℝ), halfPlaceBlock_smul]; simp]
        refine tendsto_halfPlaceBlock_apply 0 _ _ (fun s' ↦ ?_) a
        simpa using (tendsto_inv_pow_atTop 2 (by omega)).mul_const (oneHotVec (seq t) s')
      simpa [g] using h1.add h2
    have hlim_ne : halfPlaceBlock 1 (avg1_lim t) ≠ 0 := fun h0 ↦
      havg1_lim_ne t (funext fun s' ↦ by
        have := congr_fun h0 (hblock' 1 s'); simpa [halfPlaceBlock_hblock_self] using this)
    have hln_tendsto := (continuousAt_stdHalfLN hlim_ne).tendsto.comp hg_tendsto
    have hln_lim : stdHalfLN (halfPlaceBlock 1 (avg1_lim t)) (hblock' 1 s) =
        s0 * stdUnitQueryVec k seq t s := by
      rw [stdHalfLN_apply, norm_toLp_halfPlaceBlock, halfPlaceBlock_hblock_self]
      have hnorm_lim : ‖WithLp.toLp 2 (avg1_lim t)‖ =
          (N1 t)⁻¹ * ‖WithLp.toLp 2 (ternaryQueryVec k seq t)‖ := by
        rw [show WithLp.toLp 2 (avg1_lim t) = (N1 t)⁻¹ • WithLp.toLp 2 (ternaryQueryVec k seq t)
            from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hN1_pos t).le)]
      rw [hnorm_lim, mul_inv_rev, inv_inv]
      dsimp only [avg1_lim]
      rw [Pi.smul_apply, smul_eq_mul, stdUnitQueryVec_apply]
      have hNne := (hN1_pos t).ne'
      field_simp [hNne]; ring
    have hf1_ev : ∀ᶠ κ in Filter.atTop,
        stdF1 k seq κ t s = s0inv * stdHalfLN (g κ) (hblock' 1 s) := by
      filter_upwards [hg_eq] with κ hκ; simp [stdF1, s0inv, s0, hκ]
    rw [Filter.tendsto_congr' hf1_ev,
      show stdUnitQueryVec k seq t s = s0inv * (s0 * stdUnitQueryVec k seq t s) by
        rw [← mul_assoc, hs0_mul, one_mul], ← hln_lim]
    exact ((continuous_apply (hblock' 1 s)).continuousAt.tendsto.comp hln_tendsto).const_mul s0inv
  have hv1_norm_rate : ∀ t : Fin T,
      Filter.Tendsto (fun κ ↦ κ * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1|)
        Filter.atTop (nhds 0) := by
    intro t
    have havg1_lim_norm_pos : 0 < ‖WithLp.toLp 2 (avg1_lim t)‖ :=
      norm_pos_iff.mpr fun h0 ↦
        havg1_lim_ne t (funext fun s ↦ congr_fun ((WithLp.toLp_eq_zero 2).mp h0) s)
    let c0 := ‖WithLp.toLp 2 (avg1_lim t)‖ / 2
    have hc0_pos : 0 < c0 := by positivity
    have havg1_ev_lb : ∀ᶠ κ in Filter.atTop, c0 ≤ ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ := by
      have hnt : Filter.Tendsto (fun κ ↦ ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖) Filter.atTop
          (nhds ‖WithLp.toLp 2 (avg1_lim t)‖) :=
        continuous_norm_toLp.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (havg1_tendsto t))
      exact hnt.eventually (Ici_mem_nhds (by dsimp [c0]; linarith))
    have hf1_norm_ev : ∀ᶠ κ in Filter.atTop, 1 / 2 ≤ ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ := by
      have hnt : Filter.Tendsto (fun κ ↦ ‖WithLp.toLp 2 (stdF1 k seq κ t)‖) Filter.atTop
          (nhds ‖WithLp.toLp 2 (stdUnitQueryVec k seq t)‖) :=
        continuous_norm_toLp.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (hf1_tendsto t))
      rw [norm_toLp_stdUnitQueryVec hk seq t] at hnt
      exact hnt.eventually (Ici_mem_nhds (by norm_num))
    have hx_sq : ∀ κ ≥ (1 : ℝ),
        ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖ ^ 2 =
          (κ ^ 4)⁻¹ ^ 2 + (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 := fun κ hκ ↦ by
      have hdisj : ∀ a : Fin (6 * S + 3),
          (stdXTilde1 k seq κ t a) ^ 2 =
            (stdV0 seq κ t a) ^ 2 + (halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) a) ^ 2 := by
        intro a; simp only [stdXTilde1, Pi.add_apply]
        rcases halfPlaceBlock_eq_zero_or_eq_zero_of_ne (by decide : (0 : Fin 6) ≠ 1)
            ((κ ^ 4)⁻¹ • oneHotVec (seq t)) ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) a with
            hb0 | hb1
        · have hb0' : stdV0 seq κ t a = 0 := hb0
          rw [hb0']; ring
        · rw [hb1]; ring
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp_rw [Real.norm_eq_abs, sq_abs, hdisj, Finset.sum_add_distrib]
      have hn0 : ∑ a : Fin (6 * S + 3), (stdV0 seq κ t a) ^ 2 = (κ ^ 4)⁻¹ ^ 2 := by
        have h := congr_arg (· ^ 2) (norm_toLp_halfPlaceBlock (0 : Fin 6)
          ((κ ^ 4)⁻¹ • oneHotVec (seq t)))
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          show WithLp.toLp 2 ((κ ^ 4)⁻¹ • oneHotVec (seq t)) =
            (κ ^ 4)⁻¹ • WithLp.toLp 2 (oneHotVec (seq t)) from rfl,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) 4)),
          norm_toLp_oneHotVec, mul_one] at h
        simpa [stdV0, Real.norm_eq_abs, sq_abs] using h
      have hn1 : ∑ a : Fin (6 * S + 3), (halfPlaceBlock 1 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) a) ^ 2 =
          (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 := by
        have h := congr_arg (· ^ 2) (norm_toLp_halfPlaceBlock (1 : Fin 6)
          ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t))
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          show WithLp.toLp 2 ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) =
            (κ ^ 2)⁻¹ • WithLp.toLp 2 (stdAvg1 k seq κ t) from rfl,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) 2)),
          mul_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hn0, hn1]
    have hv1_sq : ∀ κ ≥ (1 : ℝ),
        ‖WithLp.toLp 2 (stdV1 k seq κ t)‖ ^ 2 =
          ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖ ^ 2 + ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 := by
      intro κ hκ
      have hdisj : ∀ a : Fin (6 * S + 3),
          (stdV1 k seq κ t a) ^ 2 =
            (stdXTilde1 k seq κ t a) ^ 2 + (halfPlaceBlock 2 (stdF1 k seq κ t) a) ^ 2 := by
        intro a; simp only [stdV1, stdXTilde1, stdV0, Pi.add_apply]
        rcases halfPlaceBlock_eq_zero_or_eq_zero_of_ne (by decide : (0 : Fin 6) ≠ 2)
            ((κ ^ 4)⁻¹ • oneHotVec (seq t)) (stdF1 k seq κ t) a with h0 | h2
        · rcases halfPlaceBlock_eq_zero_or_eq_zero_of_ne (by decide : (1 : Fin 6) ≠ 2)
              ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) (stdF1 k seq κ t) a with h1 | h2
          · rw [h0, h1]; ring
          · rw [h2]; ring
        · rw [h2]; ring
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp_rw [Real.norm_eq_abs, sq_abs, hdisj, Finset.sum_add_distrib]
      have hx' : ∑ a : Fin (6 * S + 3), (stdXTilde1 k seq κ t a) ^ 2 =
          ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖ ^ 2 := by
        have h := congr_arg (· ^ 2) (EuclideanSpace.norm_eq (WithLp.toLp 2 (stdXTilde1 k seq κ t)))
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hn2 : ∑ a : Fin (6 * S + 3), (halfPlaceBlock 2 (stdF1 k seq κ t) a) ^ 2 =
          ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 := by
        have h := congr_arg (· ^ 2) (norm_toLp_halfPlaceBlock (2 : Fin 6) (stdF1 k seq κ t))
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hx', hn2]
    have hf1_sq : ∀ κ ≥ (1 : ℝ),
        ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 =
          ((κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2) /
            ((κ ^ 4)⁻¹ ^ 2 + (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2) := by
      intro κ hκ
      have hf1_eq : stdF1 k seq κ t =
          ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖⁻¹ • ((κ ^ 2)⁻¹ • stdAvg1 k seq κ t) := by
        ext s
        simp only [stdF1, stdHalfLN_apply, Pi.smul_apply, smul_eq_mul, stdXTilde1, Pi.add_apply,
          stdV0, halfPlaceBlock_hblock_of_ne (by decide : (1 : Fin 6) ≠ 0),
          halfPlaceBlock_hblock_self, zero_add]
        field_simp [hs0_pos.ne']
      rw [show WithLp.toLp 2 (stdF1 k seq κ t) =
          ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖⁻¹ • ((κ ^ 2)⁻¹ • WithLp.toLp 2 (stdAvg1 k seq κ t))
          from by ext s; simp [hf1_eq],
        norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) 2)),
        mul_pow, mul_pow, inv_pow, hx_sq κ hκ]
      ring
    have hbound : ∀ᶠ κ in Filter.atTop,
        κ * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1| ≤
          (2 * (2 + 1 / c0 ^ 2)) * (κ ^ 3)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), havg1_ev_lb, hf1_norm_ev] with
          κ hκ havg_lb hf1_lb
      have hκ_pos : 0 < κ := by linarith
      have hden_pos : 0 <
          (κ ^ 4)⁻¹ ^ 2 + (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 := by
        positivity
      have hpow_le : (κ ^ 4)⁻¹ ^ 2 ≤ (κ ^ 4)⁻¹ := by
        calc (κ ^ 4)⁻¹ ^ 2 = (κ ^ 4)⁻¹ * (κ ^ 4)⁻¹ := sq _
          _ ≤ (κ ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left
              (inv_le_one_of_one_le₀ (one_le_pow₀ hκ)) (by positivity)
          _ = (κ ^ 4)⁻¹ := mul_one _
      have h1_sub_f1 : 0 ≤ 1 - ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 ∧
          1 - ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 ≤ (κ ^ 4)⁻¹ / c0 ^ 2 := by
        rw [hf1_sq κ hκ, one_sub_div hden_pos.ne', add_sub_cancel_right]
        refine ⟨div_nonneg (by positivity) hden_pos.le, ?_⟩
        have hnum_eq : (κ ^ 4)⁻¹ ^ 2 = (κ ^ 2)⁻¹ ^ 2 * (κ ^ 4)⁻¹ := by
          field_simp [hκ_pos.ne']
        have havg_sq_le : c0 ^ 2 ≤ ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 :=
          pow_le_pow_left₀ hc0_pos.le havg_lb 2
        have hden_ge : (κ ^ 2)⁻¹ ^ 2 * c0 ^ 2 ≤
            (κ ^ 4)⁻¹ ^ 2 + (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 := by
          nlinarith [sq_nonneg (κ ^ 4)⁻¹, sq_nonneg (κ ^ 2)⁻¹]
        calc (κ ^ 4)⁻¹ ^ 2 /
              ((κ ^ 4)⁻¹ ^ 2 + (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2)
          _ ≤ (κ ^ 4)⁻¹ ^ 2 / ((κ ^ 2)⁻¹ ^ 2 * c0 ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = ((κ ^ 2)⁻¹ ^ 2 * (κ ^ 4)⁻¹) / ((κ ^ 2)⁻¹ ^ 2 * c0 ^ 2) := by rw [hnum_eq]
          _ = (κ ^ 4)⁻¹ / c0 ^ 2 := by
              have hne : (κ ^ 2)⁻¹ ^ 2 ≠ 0 := by positivity
              field_simp [hne]
      have hdiff_v1 : |‖WithLp.toLp 2 (stdV1 k seq κ t)‖ ^ 2 - 1| ≤
          (2 + 1 / c0 ^ 2) * (κ ^ 4)⁻¹ := by
        rw [hv1_sq κ hκ, hx_sq κ hκ]
        have htail : (κ ^ 4)⁻¹ ^ 2 + (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 ≤
            2 * (κ ^ 4)⁻¹ := by
          have hk22 : (κ ^ 2)⁻¹ ^ 2 = (κ ^ 4)⁻¹ := by field_simp [hκ_pos.ne']
          have havg_sq1 : ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ (norm_nonneg _) (havg1_norm_le κ t) 2
          nlinarith [hpow_le, show 0 ≤ (κ ^ 4)⁻¹ by positivity]
        have hdiv : (κ ^ 4)⁻¹ / c0 ^ 2 = (1 / c0 ^ 2) * (κ ^ 4)⁻¹ := by ring
        have hsub_le' : 1 - ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 ≤ (1 / c0 ^ 2) * (κ ^ 4)⁻¹ :=
          hdiv ▸ h1_sub_f1.2
        rw [abs_le]
        constructor <;> linarith [h1_sub_f1.1, hsub_le', htail, show 0 ≤
          (κ ^ 4)⁻¹ ^ 2 + (κ ^ 2)⁻¹ ^ 2 * ‖WithLp.toLp 2 (stdAvg1 k seq κ t)‖ ^ 2 by positivity]
      have hv_ge : 1 / 2 ≤ ‖WithLp.toLp 2 (stdV1 k seq κ t)‖ := by
        have hv_sq_ge : (1 / 2 : ℝ) ^ 2 ≤ ‖WithLp.toLp 2 (stdV1 k seq κ t)‖ ^ 2 := by
          rw [hv1_sq κ hκ]
          have h1 : (1 / 2 : ℝ) ^ 2 ≤ ‖WithLp.toLp 2 (stdF1 k seq κ t)‖ ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hf1_lb 2
          linarith [sq_nonneg ‖WithLp.toLp 2 (stdXTilde1 k seq κ t)‖]
        nlinarith [norm_nonneg (WithLp.toLp 2 (stdV1 k seq κ t))]
      have hn_pos : 0 < ‖WithLp.toLp 2 (stdV1 k seq κ t)‖ := by linarith
      have hid : ‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1 =
          -(‖WithLp.toLp 2 (stdV1 k seq κ t)‖ ^ 2 - 1) /
            (‖WithLp.toLp 2 (stdV1 k seq κ t)‖ * (‖WithLp.toLp 2 (stdV1 k seq κ t)‖ + 1)) := by
        field_simp [hn_pos.ne', (show ‖WithLp.toLp 2 (stdV1 k seq κ t)‖ + 1 ≠ 0 by linarith)]
        ring
      have hden_ge : 1 / 2 ≤ ‖WithLp.toLp 2 (stdV1 k seq κ t)‖ *
          (‖WithLp.toLp 2 (stdV1 k seq κ t)‖ + 1) := by nlinarith
      have hinv_le : |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1| ≤
          2 * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖ ^ 2 - 1| := by
        rw [hid, abs_div, abs_neg,
          abs_of_pos (show 0 < ‖WithLp.toLp 2 (stdV1 k seq κ t)‖ *
            (‖WithLp.toLp 2 (stdV1 k seq κ t)‖ + 1) by linarith),
          div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg (‖WithLp.toLp 2 (stdV1 k seq κ t)‖ ^ 2 - 1)]
      have hpow_mul : κ * (κ ^ 4)⁻¹ = (κ ^ 3)⁻¹ := by
        field_simp [hκ_pos.ne']
      calc κ * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1|
        _ ≤ κ * (2 * ((2 + 1 / c0 ^ 2) * (κ ^ 4)⁻¹)) :=
            mul_le_mul_of_nonneg_left
              (hinv_le.trans (mul_le_mul_of_nonneg_left hdiff_v1 (by norm_num))) hκ_pos.le
        _ = (2 * (2 + 1 / c0 ^ 2)) * (κ * (κ ^ 4)⁻¹) := by ring
        _ = (2 * (2 + 1 / c0 ^ 2)) * (κ ^ 3)⁻¹ := by rw [hpow_mul]
    exact squeeze_zero'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ mul_nonneg hx (abs_nonneg _))
      hbound
      (by convert (tendsto_inv_pow_atTop 3 (by omega)).const_mul (2 * (2 + 1 / c0 ^ 2)); simp)
  exact ⟨hhidden1, hf1_tendsto, hv1_norm_rate⟩

/-! ### Layer 2 and Layer 3 Asymptotics -/

private lemma stdV1_ne {k T S : ℕ} (seq : Fin T → Fin S) {κ : ℝ} (hκ : 1 ≤ κ) (j : Fin T) :
    stdV1 k seq κ j ≠ 0 := fun h0 ↦ by
  have hval := congr_fun h0 (hblock' 0 (seq j))
  simp only [stdV1, stdXTilde1, stdV0, Pi.add_apply, halfPlaceBlock_hblock_self,
    halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 1),
    halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 2),
    Pi.smul_apply, smul_eq_mul, oneHotVec_apply, ↓reduceIte, mul_one, add_zero,
    Pi.zero_apply] at hval
  have : (0 : ℝ) < (κ ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
  linarith

private lemma stdV1_hblock0 {k T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ) (j : Fin T) (s : Fin S) :
    stdV1 k seq κ j (hblock' 0 s) = (κ ^ 4)⁻¹ * oneHotVec (seq j) s := by
  simp [stdV1, stdXTilde1, stdV0, halfPlaceBlock_hblock_self,
    halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 1),
    halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 2)]

private lemma stdV1_lt_three {k T S : ℕ} (seq : Fin T → Fin S) (κ : ℝ) (j : Fin T)
    {a : Fin (6 * S + 3)} (ha : a.val < 3) : stdV1 k seq κ j a = 0 := by
  simp [stdV1, stdXTilde1, stdV0, halfPlaceBlock_lt_three _ _ ha]

private lemma std_layer2_props {k T S : ℕ} (hk : 1 ≤ k) (seq : Fin T → Fin S) (κ₃ : ℝ)
    (h1 : ∀ κ ≥ (1 : ℝ), (stdConstDepthModel k S κ κ₃).hiddenAt 0 seq 1 (by omega) =
      fun t ↦ antipodalVec (stdV1 k seq κ t))
    (hrate : ∀ t, Filter.Tendsto (fun κ ↦ κ * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1|)
      Filter.atTop (nhds 0)) :
    (∀ κ ≥ (1 : ℝ), (stdConstDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega) =
      fun t ↦ antipodalVec (stdV2 k seq κ t)) ∧
    (∀ t, Filter.Tendsto (fun κ ↦ stdZ2 k seq κ t) Filter.atTop (nhds (stdIdealZ k t))) ∧
    (∀ t s, Filter.Tendsto (fun κ ↦ stdF2 k seq κ t s) Filter.atTop
      (nhds (stdUnitKeyVec k seq t s))) ∧
    (∀ t, Filter.Tendsto (fun κ ↦ κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ t)‖⁻¹)
      Filter.atTop (nhds 1)) := by
  have hs0_pos : (0 : ℝ) < Real.sqrt ((6 * S + 3 : ℕ) : ℝ) := std_s0_pos S
  let s0 : ℝ := Real.sqrt ((6 * S + 3 : ℕ) : ℝ)
  let s0inv : ℝ := s0⁻¹
  have hs0_mul : s0inv * s0 = 1 := std_s0_inv_mul S
  let hd2 : ℝ → RelPosHead (2 * (6 * S + 3)) := fun κ ↦
    ⟨halfLiftMat ((κ ^ 4 * s0inv) • halfPosQueryMat S κ), halfLiftMat (halfSlot12ProjMat S),
      antipodalLiftMat (halfLayer2ValMat S (κ ^ 5 * s0inv)),
      fun l ↦ antipodalVec (halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S l),
      fun l ↦ antipodalVec (halfPosV2 k S l)⟩
  have hv1_inv_tendsto : ∀ j : Fin T,
      Filter.Tendsto (fun κ ↦ ‖WithLp.toLp 2 (stdV1 k seq κ j)‖⁻¹) Filter.atTop (nhds 1) := by
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hrate j)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hκ
  have havg2_nonneg : ∀ κ t s, 0 ≤ stdAvg2 k seq κ t s := fun κ t s ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (RelPosHead.attnWeights_nonneg _ _ _ _)
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (oneHotVec_nonneg _ _))
  have hscore2_eq : ∀ κ ≥ (1 : ℝ), ∀ (t j : Fin T),
      (hd2 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV1 k seq κ r))) t j =
        ‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ *
          (if 1 ≤ t.val - j.val ∧ t.val - j.val ≤ k then
            κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0) := by
    intro κ hκ t j
    rw [show (hd2 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV1 k seq κ r))) t j =
        dotProduct ((halfSlot12ProjMat S).mulVec (stdHalfLN (stdV1 k seq κ j) +
            halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S (t.val - j.val)))
          (((κ ^ 4 * s0inv) • halfPosQueryMat S κ).mulVec (stdHalfLN (stdV1 k seq κ t))) from
      halfRelPosHead_score_antipodal _ _ _ _ _ _ t j]
    have hv1_blk : ∀ s', stdHalfLN (stdV1 k seq κ t) (hblock' 0 s') =
        (s0 * ‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ * (κ ^ 4)⁻¹) * oneHotVec (seq t) s' :=
      fun s' ↦ by
        rw [stdHalfLN_apply, stdV1_hblock0]
        simp only [s0]; ring
    rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_halfSlot12_posQuery κ _ _ hv1_blk]
    have hs1 : (stdHalfLN (stdV1 k seq κ j) +
        halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S (t.val - j.val)) (hslot1 S) =
        if 1 ≤ t.val - j.val ∧ t.val - j.val ≤ k then 1 else 0 := by
      simp [stdHalfLN_apply, stdV1_lt_three seq κ j (hslot1_lt_three S), halfPosKWindow_hslot1]
    have hs2 : (stdHalfLN (stdV1 k seq κ j) +
        halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S (t.val - j.val)) (hslot2 S) =
        if 1 ≤ t.val - j.val ∧ t.val - j.val ≤ k then
          ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0 := by
      simp [stdHalfLN_apply, stdV1_lt_three seq κ j (hslot2_lt_three S), halfPosKWindow_hslot2]
    rw [hs1, hs2, smul_eq_mul]
    have hκ0 : κ ≠ 0 := by linarith
    have hcoeff : (κ ^ 4 * s0inv) * (s0 * ‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ * (κ ^ 4)⁻¹) =
        ‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ := by
      dsimp only [s0inv, s0]; field_simp [hs0_pos.ne', hκ0]
    rw [← mul_assoc, hcoeff]
    have hiff : (1 ≤ t.val - j.val ∧ t.val - j.val ≤ k) ↔
        (1 ≤ t.val - j.val ∧ t.val ≤ k + j.val) := by omega
    by_cases hP : 1 ≤ t.val - j.val ∧ t.val - j.val ≤ k
    · simp [hP]
    · simp only [hP, ↓reduceIte, zero_mul, add_zero, mul_zero]
  have hsc2 : ∀ t : Fin T, ∃ η : ℝ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ᶠ κ in Filter.atTop, ∀ j : Fin T,
        |(hd2 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV1 k seq κ r))) t j -
          (if 1 ≤ t.val - j.val ∧ t.val - j.val ≤ k then
            κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3 else 0)| ≤ η κ := by
    intro t
    refine ⟨fun κ ↦ κ * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1| +
      ((k : ℝ) * Real.log 3) * |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1|, ?_, ?_⟩
    · have h2 : Filter.Tendsto (fun κ ↦ ((k : ℝ) * Real.log 3) *
          |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1|) Filter.atTop (nhds 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hv1_inv_tendsto t)).const_mul
          ((k : ℝ) * Real.log 3)
      simpa using (hrate t).add h2
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ j
      rw [hscore2_eq κ hκ t j]
      by_cases hP : 1 ≤ t.val - j.val ∧ t.val - j.val ≤ k
      · simp only [hP, and_self, ↓reduceIte]
        have hfac : ‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ *
              (κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3) -
            (κ * 1 + ((t.val - j.val : ℕ) : ℝ) * Real.log 3) =
            (‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1) *
              (κ + ((t.val - j.val : ℕ) : ℝ) * Real.log 3) := by ring
        rw [hfac, abs_mul]
        have hsum_le : |κ + ((t.val - j.val : ℕ) : ℝ) * Real.log 3| ≤
            κ + (k : ℝ) * Real.log 3 := by
          have hlog_pos : 0 ≤ ((t.val - j.val : ℕ) : ℝ) * Real.log 3 :=
            mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
          rw [abs_of_nonneg (by linarith)]
          gcongr
          exact_mod_cast hP.2
        calc |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1| *
              |κ + ((t.val - j.val : ℕ) : ℝ) * Real.log 3|
          _ ≤ |‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ - 1| * (κ + (k : ℝ) * Real.log 3) :=
              mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
          _ = _ := by ring
      · simp only [hP, ↓reduceIte, mul_zero, sub_zero, abs_zero]
        exact add_nonneg (mul_nonneg (by linarith) (abs_nonneg _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
            (abs_nonneg _))
  let M2 (t : Fin T) :=
    (NeuralNetwork.causalMask T t).filter (fun i ↦ 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k)
  let N2 (t : Fin T) : ℝ := ∑ m ∈ M2 t, (3 : ℝ) ^ (t.val - m.val)
  let avg2_lim (t : Fin T) : Fin S → ℝ :=
    if t.val = 0 then oneHotVec (seq t) else (3 / N2 t) • ternaryKeyVec k seq t
  have hN2_pos : ∀ {t : Fin T}, 1 ≤ t.val → 0 < N2 t := fun {t} ht ↦
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun m _ ↦ by positivity)
      (Finset.mem_filter.mpr ⟨NeuralNetwork.mem_causalMask_iff.mpr
        (show (⟨t.val - 1, by omega⟩ : Fin T).val ≤ t.val by dsimp; omega),
        ⟨by dsimp; omega, by dsimp; omega⟩⟩))
  have havg2_lim_ne : ∀ t : Fin T, avg2_lim t ≠ 0 := fun t h0 ↦ by
    by_cases ht0 : t.val = 0
    · simp only [avg2_lim, ht0, ↓reduceIte] at h0
      have := congr_fun h0 (seq t); simp [oneHotVec_apply] at this
    · have ht1 : 1 ≤ t.val := Nat.pos_of_ne_zero ht0
      have hpos := norm_toLp_ternaryKeyVec_pos' hk seq ht1
      have hk0 : ternaryKeyVec k seq t = 0 := by
        ext s
        have := congr_fun h0 s
        simp only [avg2_lim, ht0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          mul_eq_zero, div_eq_zero_iff] at this
        rcases this with (h3 | hN) | hs
        · norm_num at h3
        · exact absurd hN (hN2_pos ht1).ne'
        · exact hs
      rw [hk0] at hpos; simp at hpos
  have hz2_tendsto : ∀ t : Fin T,
      Filter.Tendsto (fun κ ↦ stdZ2 k seq κ t) Filter.atTop (nhds (stdIdealZ k t)) := by
    intro t
    by_cases ht0 : t.val = 0
    · have hz_zero : ∀ κ, stdZ2 k seq κ t = 0 := fun κ ↦ by
        dsimp only [stdZ2]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hle := NeuralNetwork.mem_causalMask_iff.mp hi
        have hnot : ¬ (1 ≤ t.val - i.val ∧ t.val - i.val ≤ k) := by omega
        simp only [hnot, ↓reduceIte, mul_zero]
      simp_rw [hz_zero, stdIdealZ_zero k ht0]
      exact tendsto_const_nhds
    · have ht1 : 1 ≤ t.val := Nat.pos_of_ne_zero ht0
      have hM2_ne : (M2 t).Nonempty := ⟨⟨t.val - 1, by omega⟩, Finset.mem_filter.mpr
        ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega),
          ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩
      have hlim_eq :
          (∑ m ∈ M2 t, (3 : ℝ) ^ (t.val - m.val) * (3 : ℝ) ^ (t.val - m.val)) /
            (∑ m ∈ M2 t, (3 : ℝ) ^ (t.val - m.val)) = stdIdealZ k t := by
        have hm1 : 1 ≤ min k t.val := by omega
        rw [stdIdealZ_pos k ht0, ← ratio_pow_nine_three' hm1]
        congr 1
        · refine Finset.sum_bij (fun m hm ↦ ⟨t.val - m.val - 1, by
              have := (Finset.mem_filter.mp hm).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun m₁ hm₁ m₂ hm₂ h ↦ Fin.ext (by
              have h1 := (Finset.mem_filter.mp hm₁).2
              have h2 := (Finset.mem_filter.mp hm₂).2
              have hv : t.val - m₁.val - 1 = t.val - m₂.val - 1 := Fin.val_eq_of_eq h
              omega))
            (fun r _ ↦ ⟨⟨t.val - (r.val + 1), by omega⟩, Finset.mem_filter.mpr
              ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega),
                ⟨by dsimp; omega, by dsimp; have := r.isLt; omega⟩⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun m hm ↦ by
              have h1 := (Finset.mem_filter.mp hm).2
              simp only [show t.val - m.val - 1 + 1 = t.val - m.val by omega])
        · refine Finset.sum_bij (fun m hm ↦ ⟨t.val - m.val - 1, by
              have := (Finset.mem_filter.mp hm).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun m₁ hm₁ m₂ hm₂ h ↦ Fin.ext (by
              have h1 := (Finset.mem_filter.mp hm₁).2
              have h2 := (Finset.mem_filter.mp hm₂).2
              have hv : t.val - m₁.val - 1 = t.val - m₂.val - 1 := Fin.val_eq_of_eq h
              omega))
            (fun r _ ↦ ⟨⟨t.val - (r.val + 1), by omega⟩, Finset.mem_filter.mpr
              ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega),
                ⟨by dsimp; omega, by dsimp; have := r.isLt; omega⟩⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun m hm ↦ by
              have h1 := (Finset.mem_filter.mp hm).2
              simp only [show t.val - m.val - 1 + 1 = t.val - m.val by omega])
      have hres := tendsto_tilted_causal_sum' hd2
        (fun κ r ↦ antipodalVec (stdHalfLN (stdV1 k seq κ r))) t
        (fun i ↦ 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k) hM2_ne (hsc2 t)
        (fun _ i ↦ if 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k then (3 : ℝ) ^ (t.val - i.val) else 0)
        (fun i ↦ if 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k then (3 : ℝ) ^ (t.val - i.val) else 0)
        (fun _ ↦ tendsto_const_nhds)
      rw [← hlim_eq]
      dsimp only [stdZ2, hd2, s0inv, s0]
      convert hres using 2
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hhm := (Finset.mem_filter.mp hm).2
      simp only [hhm, and_self, ↓reduceIte]
  have havg2_tendsto : ∀ t s,
      Filter.Tendsto (fun κ ↦ stdAvg2 k seq κ t s) Filter.atTop (nhds (avg2_lim t s)) := by
    intro t s
    by_cases ht0 : t.val = 0
    · have heq : ∀ κ, stdAvg2 k seq κ t s =
          ‖WithLp.toLp 2 (stdV1 k seq κ t)‖⁻¹ * oneHotVec (seq t) s := fun κ ↦ by
        have hmask : NeuralNetwork.causalMask T t = {t} := by
          ext i
          rw [NeuralNetwork.mem_causalMask_iff, Finset.mem_singleton, Fin.ext_iff]
          omega
        simp only [stdAvg2, hmask, Finset.sum_singleton]
        have hsum1 := RelPosHead.sum_attnWeights_causalMask
          (hd2 κ) (fun j ↦ antipodalVec (stdHalfLN (stdV1 k seq κ j))) t
        rw [hmask, Finset.sum_singleton] at hsum1
        change (hd2 κ).attnWeights _ t t * _ = _
        rw [hsum1, one_mul]
      simp_rw [heq]; dsimp only [avg2_lim]; simp only [ht0, ↓reduceIte]
      simpa using (hv1_inv_tendsto t).mul_const (oneHotVec (seq t) s)
    · have ht1 : 1 ≤ t.val := Nat.pos_of_ne_zero ht0
      have hM2_ne : (M2 t).Nonempty := ⟨⟨t.val - 1, by omega⟩, Finset.mem_filter.mpr
        ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega),
          ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩
      have hlim_eq :
          (∑ m ∈ M2 t, (3 : ℝ) ^ (t.val - m.val) * oneHotVec (seq m) s) / N2 t =
            avg2_lim t s := by
        simp only [avg2_lim, ht0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
        rw [show 3 * (N2 t)⁻¹ * ternaryKeyVec k seq t s =
            (3 * ternaryKeyVec k seq t s) * (N2 t)⁻¹ by ring]
        congr 1
        rw [ternaryKeyVec_apply, Finset.mul_sum]
        refine Finset.sum_bij (fun m hm ↦ ⟨t.val - m.val - 1, by
            have := (Finset.mem_filter.mp hm).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun m₁ hm₁ m₂ hm₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hm₁).2
            have h2 := (Finset.mem_filter.mp hm₂).2
            have hv : t.val - m₁.val - 1 = t.val - m₂.val - 1 := Fin.val_eq_of_eq h
            omega))
          (fun r _ ↦ ⟨⟨t.val - (r.val + 1), by omega⟩, Finset.mem_filter.mpr
            ⟨NeuralNetwork.mem_causalMask_iff.mpr (by dsimp; omega),
              ⟨by dsimp; omega, by dsimp; have := r.isLt; omega⟩⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun m hm ↦ by
            have h1 := (Finset.mem_filter.mp hm).2
            have hsub : t.val - m.val = (t.val - m.val - 1) + 1 := by omega
            have hidx : (⟨t.val - 1 - (t.val - m.val - 1), by omega⟩ : Fin T) = m :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            (conv_lhs => rw [hsub, pow_succ'])
            ring)
      rw [← hlim_eq]
      exact tendsto_tilted_causal_sum' hd2
        (fun κ r ↦ antipodalVec (stdHalfLN (stdV1 k seq κ r))) t
        (fun i ↦ 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k) hM2_ne (hsc2 t)
        (fun κ i ↦ ‖WithLp.toLp 2 (stdV1 k seq κ i)‖⁻¹ * oneHotVec (seq i) s)
        (fun i ↦ oneHotVec (seq i) s)
        (fun i ↦ by simpa using (hv1_inv_tendsto i).mul_const (oneHotVec (seq i) s))
  have hhidden2 : ∀ κ ≥ (1 : ℝ),
      (stdConstDepthModel k S κ κ₃).hiddenAt 0 seq 2 (by omega) =
        fun t ↦ antipodalVec (stdV2 k seq κ t) := fun κ hκ ↦ by
    ext t a
    rw [StandardTransformer.hiddenAt_succ, h1 κ hκ]
    have hL := stdConstDepthModel_layers_one k S κ κ₃
    dsimp only at hL
    rw [hL]
    have hval2 : ∀ i : Fin T,
        (halfLayer2ValMat S (κ ^ 5 * s0inv)).mulVec
            (stdHalfLN (stdV1 k seq κ i) + halfPosV2 k S (t.val - i.val)) =
          (fun b ↦ if b = hslot0 S then
              if 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k then (3 : ℝ) ^ (t.val - i.val) else 0
            else 0) +
            halfPlaceBlock 3 (κ • (‖WithLp.toLp 2 (stdV1 k seq κ i)‖⁻¹ • oneHotVec (seq i))) := by
      intro i
      ext b
      by_cases hb0 : b = hslot0 S
      · subst hb0
        rw [halfLayer2ValMat_mulVec_hslot0, Pi.add_apply, Pi.add_apply,
          halfPlaceBlock_lt_three 3 _ (hslot0_lt_three S), add_zero]
        simp [stdHalfLN_apply, stdV1_lt_three seq κ i (hslot0_lt_three S), halfPosV2_hslot0]
      · by_cases hb3 : 3 + 3 * S ≤ b.val ∧ b.val < 3 + 4 * S
        · let s : Fin S := ⟨b.val - (3 + 3 * S), by omega⟩
          have hb_eq : b = hblock' 3 s := Fin.ext (by rw [hblock'_val]; dsimp [s]; omega)
          have hne0 := hblock'_ne_hslot0 (S := S) 3 s
          have hpv0 := halfPosV2_of_ne k S (t.val - i.val) (hblock'_ne_hslot0 (S := S) 0 s)
          rw [hb_eq, halfLayer2ValMat_mulVec_hblock3]
          simp only [Pi.add_apply, halfPlaceBlock_hblock_self, Pi.smul_apply, smul_eq_mul,
            hpv0, add_zero, stdHalfLN_apply, stdV1_hblock0, hne0, ↓reduceIte, zero_add]
          have hκ0 : κ ≠ 0 := by linarith
          dsimp only [s0inv, s0]
          field_simp [hs0_pos.ne', hκ0]
        · rw [halfLayer2ValMat_mulVec_other _ _ hb0 hb3, Pi.add_apply,
            halfPlaceBlock_apply_zero_of_not_mem 3 _ hb3, add_zero]
          simp [hb0]
    have hxT_eq : stdV1 k seq κ t + ∑ i ∈ NeuralNetwork.causalMask T t,
        (hd2 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV1 k seq κ j))) t i •
          (halfLayer2ValMat S (κ ^ 5 * s0inv)).mulVec
            (stdHalfLN (stdV1 k seq κ i) + halfPosV2 k S (t.val - i.val)) =
        stdXTilde2 k seq κ t := by
      simp_rw [hval2, smul_add, Finset.sum_add_distrib]
      have hslot_sum : (∑ i ∈ NeuralNetwork.causalMask T t,
          (hd2 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV1 k seq κ j))) t i •
            fun b : Fin (6 * S + 3) ↦ if b = hslot0 S then
              if 1 ≤ t.val - i.val ∧ t.val - i.val ≤ k then (3 : ℝ) ^ (t.val - i.val) else 0
            else 0) = fun b ↦ if b = hslot0 S then stdZ2 k seq κ t else 0 := by
        ext b
        rw [Finset.sum_apply]
        by_cases hb0 : b = hslot0 S
        · subst hb0
          simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, stdZ2, hd2, s0inv, s0]
        · simp [hb0]
      have hblk3_sum : (∑ i ∈ NeuralNetwork.causalMask T t,
          (hd2 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV1 k seq κ j))) t i •
            halfPlaceBlock 3 (κ • (‖WithLp.toLp 2 (stdV1 k seq κ i)‖⁻¹ • oneHotVec (seq i)))) =
          halfPlaceBlock 3 (κ • stdAvg2 k seq κ t) := by
        simp_rw [← halfPlaceBlock_smul, ← halfPlaceBlock_sum]
        congr 1; ext s
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, stdAvg2, hd2, s0inv, s0,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hslot_sum, hblk3_sum, stdXTilde2, add_assoc]
    have hxT_ne : stdXTilde2 k seq κ t ≠ 0 := fun h0 ↦ by
      have hval := congr_fun h0 (hblock' 0 (seq t))
      have hne0 := hblock'_ne_hslot0 (S := S) 0 (seq t)
      simp only [stdXTilde2, Pi.add_apply, stdV1_hblock0, hne0, ↓reduceIte,
        halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 3), oneHotVec_apply,
        mul_one, add_zero, Pi.zero_apply] at hval
      have : (0 : ℝ) < (κ ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
      linarith
    have hstep := stdLayerFromHalf_eval_antipodal
      ((κ ^ 4 * s0inv) • halfPosQueryMat S κ) (halfSlot12ProjMat S)
      (halfLayer2ValMat S (κ ^ 5 * s0inv))
      (halfPosKWindow (fun l ↦ 1 ≤ l ∧ l ≤ k) S) (halfPosV2 k S)
      (halfCopyMat 3 3) ((κ ^ 2 * s0inv) • halfCopyMat 3 4)
      (stdV1 k seq κ) (stdV1_ne seq hκ) t
    dsimp only at hstep
    rw [stdLayerFromHalf_attn_heads_zero] at hstep
    have hstep' := hstep (hxT_eq ▸ hxT_ne)
    rw [hstep', hxT_eq]
    have hxT_blk3 : ∀ s : Fin S, stdXTilde2 k seq κ t (hblock' 3 s) = κ * stdAvg2 k seq κ t s :=
      fun s ↦ by
        have hne0 := hblock'_ne_hslot0 (S := S) 3 s
        simp only [stdXTilde2, stdV1, stdXTilde1, stdV0, Pi.add_apply,
          halfPlaceBlock_hblock_of_ne (by decide : (3 : Fin 6) ≠ 0),
          halfPlaceBlock_hblock_of_ne (by decide : (3 : Fin 6) ≠ 1),
          halfPlaceBlock_hblock_of_ne (by decide : (3 : Fin 6) ≠ 2),
          hne0, ↓reduceIte, halfPlaceBlock_hblock_self, Pi.smul_apply, smul_eq_mul,
          zero_add, add_zero]
    have hrelu_pos : ∀ s : Fin S,
        NeuralNetwork.relu ((halfCopyMat 3 3).mulVec
            (stdHalfLN (stdXTilde2 k seq κ t)) (hblock' 3 s)) =
          stdHalfLN (stdXTilde2 k seq κ t) (hblock' 3 s) := fun s ↦ by
      rw [halfCopyMat_mulVec_eq, halfPlaceBlock_hblock_self]
      apply NeuralNetwork.relu_eq_self_of_nonneg
      rw [stdHalfLN_apply, hxT_blk3]
      exact mul_nonneg (mul_nonneg hs0_pos.le (inv_nonneg.mpr (norm_nonneg _)))
        (mul_nonneg (by linarith) (havg2_nonneg κ t s))
    have hffn2 : ((κ ^ 2 * s0inv) • halfCopyMat 3 4).mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu
          ((halfCopyMat 3 3).mulVec (stdHalfLN (stdXTilde2 k seq κ t)))) =
        halfPlaceBlock 4 ((κ ^ 2) • stdF2 k seq κ t) := by
      rw [Matrix.smul_mulVec, halfCopyMat_mulVec_eq, ← halfPlaceBlock_smul]
      congr 1; ext s
      simp only [Pi.smul_apply, smul_eq_mul, NeuralNetwork.multidimAct_apply, stdF2, s0inv, s0]
      rw [hrelu_pos s]; ring
    change (antipodalVec (stdXTilde2 k seq κ t +
      ((κ ^ 2 * s0inv) • halfCopyMat 3 4).mulVec _)) a = _
    rw [hffn2]; rfl
  have hv1_pow_tendsto : ∀ n : ℕ, 0 < n → ∀ t a,
      Filter.Tendsto (fun κ ↦ (κ ^ n)⁻¹ * stdV1 k seq κ t a) Filter.atTop (nhds 0) := by
    intro n hn t a
    have hbd : ∀ᶠ κ in Filter.atTop, |(κ ^ n)⁻¹ * stdV1 k seq κ t a| ≤ 3 * (κ ^ n)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
      have hκ_pos : 0 < κ := by linarith
      rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hκ_pos n))]
      exact (mul_le_mul_of_nonneg_left (stdV1_abs_le_three (k := k) seq hκ t a)
        (inv_nonneg.mpr (pow_nonneg hκ_pos.le n))).trans_eq (mul_comm _ _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hbd.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
        (by simpa using (tendsto_inv_pow_atTop n hn).const_mul 3))
  have hf2_tendsto : ∀ t s, Filter.Tendsto (fun κ ↦ stdF2 k seq κ t s) Filter.atTop
      (nhds (stdUnitKeyVec k seq t s)) := by
    intro t s
    let g : ℝ → Fin (6 * S + 3) → ℝ := fun κ ↦
      κ⁻¹ • stdV1 k seq κ t + (fun a ↦ if a = hslot0 S then κ⁻¹ * stdZ2 k seq κ t else 0) +
        halfPlaceBlock 3 (stdAvg2 k seq κ t)
    have hg_eq : ∀ᶠ κ in Filter.atTop, stdHalfLN (stdXTilde2 k seq κ t) = stdHalfLN (g κ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
      have hκ_pos : 0 < κ := by linarith
      rw [← stdHalfLN_smul_pos (inv_pos.mpr hκ_pos) (stdXTilde2 k seq κ t)]
      congr 1; ext a
      simp only [stdXTilde2, g, Pi.smul_apply, smul_eq_mul, Pi.add_apply, halfPlaceBlock_smul]
      by_cases ha : a = hslot0 S
      · simp [ha, mul_add]; field_simp [hκ_pos.ne']
      · simp [ha, mul_add]; field_simp [hκ_pos.ne']
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (halfPlaceBlock 3 (avg2_lim t))) := by
      refine tendsto_pi_nhds.mpr fun a ↦ ?_
      have h_v1 : Filter.Tendsto (fun κ ↦ κ⁻¹ * stdV1 k seq κ t a) Filter.atTop (nhds 0) := by
        simpa using hv1_pow_tendsto 1 (by omega) t a
      have h_slot : Filter.Tendsto (fun κ ↦ if a = hslot0 S then κ⁻¹ * stdZ2 k seq κ t else 0)
          Filter.atTop (nhds 0) := by
        by_cases ha : a = hslot0 S
        · simp only [ha, ↓reduceIte]
          simpa using (tendsto_inv_pow_atTop 1 (by omega)).mul (hz2_tendsto t)
        · simp only [ha, ↓reduceIte]; exact tendsto_const_nhds
      have h_blk3 : Filter.Tendsto (fun κ ↦ halfPlaceBlock 3 (stdAvg2 k seq κ t) a)
          Filter.atTop (nhds (halfPlaceBlock 3 (avg2_lim t) a)) :=
        tendsto_halfPlaceBlock_apply 3 _ _ (havg2_tendsto t) a
      change Filter.Tendsto (fun κ ↦
          (κ⁻¹ * stdV1 k seq κ t a + if a = hslot0 S then κ⁻¹ * stdZ2 k seq κ t else 0) +
            halfPlaceBlock 3 (stdAvg2 k seq κ t) a)
        Filter.atTop (nhds (halfPlaceBlock 3 (avg2_lim t) a))
      simpa using (h_v1.add h_slot).add h_blk3
    have hlim_ne : halfPlaceBlock 3 (avg2_lim t) ≠ 0 := fun h0 ↦
      havg2_lim_ne t (funext fun s' ↦ by
        have := congr_fun h0 (hblock' 3 s'); simpa [halfPlaceBlock_hblock_self] using this)
    have hln_tendsto := (continuousAt_stdHalfLN hlim_ne).tendsto.comp hg_tendsto
    have hln_lim : stdHalfLN (halfPlaceBlock 3 (avg2_lim t)) (hblock' 3 s) =
        s0 * stdUnitKeyVec k seq t s := by
      rw [stdHalfLN_apply, norm_toLp_halfPlaceBlock, halfPlaceBlock_hblock_self]
      by_cases ht0 : t.val = 0
      · simp [avg2_lim, ht0, stdUnitKeyVec_zero, s0]
      · have ht1 : 1 ≤ t.val := Nat.pos_of_ne_zero ht0
        have h3N_pos : 0 < 3 / N2 t := div_pos (by norm_num) (hN2_pos ht1)
        have hnorm_lim : ‖WithLp.toLp 2 (avg2_lim t)‖ =
            (3 / N2 t) * ‖WithLp.toLp 2 (ternaryKeyVec k seq t)‖ := by
          simp only [avg2_lim, ht0, ↓reduceIte]
          rw [show WithLp.toLp 2 ((3 / N2 t) • ternaryKeyVec k seq t) =
              (3 / N2 t) • WithLp.toLp 2 (ternaryKeyVec k seq t) from rfl,
            norm_smul, Real.norm_of_nonneg h3N_pos.le]
        rw [hnorm_lim, mul_inv_rev]
        dsimp only [avg2_lim]
        simp only [ht0, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
          stdUnitKeyVec_pos k seq ht0, s0]
        field_simp [(hN2_pos ht1).ne']
    have hf2_ev : ∀ᶠ κ in Filter.atTop,
        stdF2 k seq κ t s = s0inv * stdHalfLN (g κ) (hblock' 3 s) := by
      filter_upwards [hg_eq] with κ hκ; simp [stdF2, s0inv, s0, hκ]
    rw [Filter.tendsto_congr' hf2_ev,
      show stdUnitKeyVec k seq t s = s0inv * (s0 * stdUnitKeyVec k seq t s) by
        rw [← mul_assoc, hs0_mul, one_mul], ← hln_lim]
    exact ((continuous_apply (hblock' 3 s)).continuousAt.tendsto.comp hln_tendsto).const_mul s0inv
  have hv2_norm_rate : ∀ t : Fin T,
      Filter.Tendsto (fun κ ↦ κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ t)‖⁻¹)
        Filter.atTop (nhds 1) := by
    intro t
    let w : ℝ → Fin (6 * S + 3) → ℝ := fun κ ↦ (κ ^ 2)⁻¹ • stdV2 k seq κ t
    have hw_tendsto : Filter.Tendsto w Filter.atTop
        (nhds (halfPlaceBlock 4 (stdUnitKeyVec k seq t))) := by
      refine tendsto_pi_nhds.mpr fun a ↦ ?_
      have hw_eq : ∀ᶠ κ in Filter.atTop, w κ a =
          (κ ^ 2)⁻¹ * stdV1 k seq κ t a +
            (if a = hslot0 S then (κ ^ 2)⁻¹ * stdZ2 k seq κ t else 0) +
            halfPlaceBlock 3 (κ⁻¹ • stdAvg2 k seq κ t) a +
            halfPlaceBlock 4 (stdF2 k seq κ t) a := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
        have hκ0 : κ ≠ 0 := by linarith
        simp only [w, stdV2, stdXTilde2, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
          halfPlaceBlock_smul]
        by_cases ha : a = hslot0 S
        · simp only [ha, ↓reduceIte, mul_add]; field_simp [hκ0]
        · simp only [ha, ↓reduceIte, mul_add, mul_zero]; field_simp [hκ0]
      have h_t1 : Filter.Tendsto (fun κ ↦ (κ ^ 2)⁻¹ * stdV1 k seq κ t a) Filter.atTop (nhds 0) :=
        hv1_pow_tendsto 2 (by omega) t a
      have h_t2 : Filter.Tendsto (fun κ ↦ if a = hslot0 S then (κ ^ 2)⁻¹ * stdZ2 k seq κ t else 0)
          Filter.atTop (nhds 0) := by
        by_cases ha : a = hslot0 S
        · simp only [ha, ↓reduceIte]
          simpa using (tendsto_inv_pow_atTop 2 (by omega)).mul (hz2_tendsto t)
        · simp only [ha, ↓reduceIte]; exact tendsto_const_nhds
      have h_t3 : Filter.Tendsto (fun κ ↦ halfPlaceBlock 3 (κ⁻¹ • stdAvg2 k seq κ t) a)
          Filter.atTop (nhds 0) := by
        have hz3 : halfPlaceBlock 3 (0 : Fin S → ℝ) a = 0 := by
          rw [← zero_smul ℝ (0 : Fin S → ℝ), halfPlaceBlock_smul, zero_smul, Pi.zero_apply]
        rw [← hz3]
        refine tendsto_halfPlaceBlock_apply 3 _ _ (fun s' ↦ ?_) a
        simpa using (tendsto_inv_pow_atTop 1 (by omega)).mul (havg2_tendsto t s')
      have h_t4 : Filter.Tendsto (fun κ ↦ halfPlaceBlock 4 (stdF2 k seq κ t) a)
          Filter.atTop (nhds (halfPlaceBlock 4 (stdUnitKeyVec k seq t) a)) :=
        tendsto_halfPlaceBlock_apply 4 _ _ (hf2_tendsto t) a
      rw [Filter.tendsto_congr' hw_eq]
      simpa using ((h_t1.add h_t2).add h_t3).add h_t4
    have hnorm_w : Filter.Tendsto (fun κ ↦ ‖WithLp.toLp 2 (w κ)‖) Filter.atTop (nhds 1) := by
      have h1 : ‖WithLp.toLp 2 (halfPlaceBlock 4 (stdUnitKeyVec k seq t))‖ = 1 := by
        rw [norm_toLp_halfPlaceBlock, norm_toLp_stdUnitKeyVec hk seq t]
      rw [← h1]
      exact continuous_norm_toLp.continuousAt.tendsto.comp hw_tendsto
    have hinv_w : Filter.Tendsto (fun κ ↦ (‖WithLp.toLp 2 (w κ)‖)⁻¹) Filter.atTop (nhds 1) := by
      simpa using hnorm_w.inv₀ one_ne_zero
    have heq_ev : ∀ᶠ κ in Filter.atTop,
        κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ t)‖⁻¹ = (‖WithLp.toLp 2 (w κ)‖)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
      have hκ_pos : 0 < κ := by linarith
      rw [show WithLp.toLp 2 (w κ) = (κ ^ 2)⁻¹ • WithLp.toLp 2 (stdV2 k seq κ t) from rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hκ_pos.le 2)),
        mul_inv_rev, inv_inv, mul_comm]
    exact Filter.Tendsto.congr' (heq_ev.mono fun _ h ↦ h.symm) hinv_w
  exact ⟨hhidden2, hz2_tendsto, hf2_tendsto, hv2_norm_rate⟩

private lemma stdV2_ne {k T S : ℕ} (seq : Fin T → Fin S) {κ : ℝ} (hκ : 1 ≤ κ) (j : Fin T) :
    stdV2 k seq κ j ≠ 0 := fun h0 ↦ by
  have hval := congr_fun h0 (hblock' 0 (seq j))
  have hne0 := hblock'_ne_hslot0 (S := S) 0 (seq j)
  simp only [stdV2, stdXTilde2, Pi.add_apply, stdV1_hblock0, hne0, ↓reduceIte,
    halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 3),
    halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 4),
    oneHotVec_apply, mul_one, add_zero, Pi.zero_apply] at hval
  have : (0 : ℝ) < (κ ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
  linarith

private lemma tendsto_softmax_of_tendsto' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ℝ → ι → ℝ} {g₀ : ι → ℝ}
    (hg : ∀ j ∈ s, Filter.Tendsto (fun κ ↦ g κ j) Filter.atTop (nhds (g₀ j))) (i : ι) (hi : i ∈ s) :
    Filter.Tendsto (fun κ ↦ s.softmax (g κ) i) Filter.atTop (nhds (s.softmax g₀ i)) := by
  simp only [Finset.softmax_apply]
  have hexp : ∀ j ∈ s,
      Filter.Tendsto (fun κ ↦ Real.exp (g κ j)) Filter.atTop (nhds (Real.exp (g₀ j))) :=
    fun j hj ↦ (Real.continuous_exp.tendsto _).comp (hg j hj)
  exact (hexp i hi).div (tendsto_sum_finset'' s hexp) (Finset.sum_exp_pos hs g₀).ne'

private lemma tendsto_stdConstDepthModel_stdIdealPredict {k T S : ℕ} (hk : 1 ≤ k) (hT : k + 1 ≤ T)
    (κ₃ : ℝ) (seq : Fin T → Fin S) (x : Fin S) :
    Filter.Tendsto (fun κ ↦ (stdConstDepthModel k S κ κ₃).predict 0 seq x) Filter.atTop
      (nhds (stdIdealPredict k (by omega) κ₃ seq x)) := by
  have hT_pos : 0 < T := by omega
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
  have hs0_pos : (0 : ℝ) < Real.sqrt ((6 * S + 3 : ℕ) : ℝ) := std_s0_pos S
  let s0 : ℝ := Real.sqrt ((6 * S + 3 : ℕ) : ℝ)
  let s0inv : ℝ := s0⁻¹
  have hs0_mul : s0inv * s0 = 1 := std_s0_inv_mul S
  rcases std_layer1_props hk seq κ₃ with ⟨hhid1, hf1_tendsto, hv1_norm_rate⟩
  rcases std_layer2_props hk seq κ₃ hhid1 hv1_norm_rate with
    ⟨hhid2, hz2_tendsto, hf2_tendsto, hv2_norm_rate⟩
  let hd3 : ℝ → RelPosHead (2 * (6 * S + 3)) := fun κ ↦
    ⟨halfLiftMat (halfSlot0BlockMat 2 (2 * κ₃ * κ ^ 2 * s0inv) (2 * κ₃ * κ ^ 2 * s0inv)),
      halfLiftMat (halfSlot0BlockMat 4 (κ ^ 2 * s0inv) s0inv),
      antipodalLiftMat ((κ ^ 6 * s0inv) • halfCopyMat 0 5),
      fun _ ↦ antipodalVec 0, fun _ ↦ antipodalVec 0⟩
  have hv2_slot0 : ∀ κ j, stdV2 k seq κ j (hslot0 S) = stdZ2 k seq κ j := fun κ j ↦ by
    have hlt0 := hslot0_lt_three S
    simp [stdV2, stdXTilde2, stdV1_lt_three seq κ j hlt0,
      halfPlaceBlock_lt_three _ _ hlt0]
  have hv2_blk0 : ∀ κ j s, stdV2 k seq κ j (hblock' 0 s) = (κ ^ 4)⁻¹ * oneHotVec (seq j) s :=
    fun κ j s ↦ by
      have hne0 := hblock'_ne_hslot0 (S := S) 0 s
      simp [stdV2, stdXTilde2, stdV1_hblock0, hne0,
        halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 3),
        halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 4)]
  have hv2_blk2 : ∀ κ j s, stdV2 k seq κ j (hblock' 2 s) = stdF1 k seq κ j s := fun κ j s ↦ by
    have hne0 := hblock'_ne_hslot0 (S := S) 2 s
    simp [stdV2, stdXTilde2, stdV1, stdXTilde1, stdV0, hne0,
      halfPlaceBlock_hblock_of_ne (by decide : (2 : Fin 6) ≠ 0),
      halfPlaceBlock_hblock_of_ne (by decide : (2 : Fin 6) ≠ 1),
      halfPlaceBlock_hblock_of_ne (by decide : (2 : Fin 6) ≠ 3),
      halfPlaceBlock_hblock_of_ne (by decide : (2 : Fin 6) ≠ 4),
      halfPlaceBlock_hblock_self]
  have hv2_blk4 : ∀ κ j s, stdV2 k seq κ j (hblock' 4 s) = κ ^ 2 * stdF2 k seq κ j s :=
    fun κ j s ↦ by
      have hne0 := hblock'_ne_hslot0 (S := S) 4 s
      simp [stdV2, stdXTilde2, stdV1, stdXTilde1, stdV0, hne0,
        halfPlaceBlock_hblock_of_ne (by decide : (4 : Fin 6) ≠ 0),
        halfPlaceBlock_hblock_of_ne (by decide : (4 : Fin 6) ≠ 1),
        halfPlaceBlock_hblock_of_ne (by decide : (4 : Fin 6) ≠ 2),
        halfPlaceBlock_hblock_of_ne (by decide : (4 : Fin 6) ≠ 3),
        halfPlaceBlock_hblock_self]
  have hv2_blk5 : ∀ κ j s, stdV2 k seq κ j (hblock' 5 s) = 0 := fun κ j s ↦ by
    have hne0 := hblock'_ne_hslot0 (S := S) 5 s
    simp [stdV2, stdXTilde2, stdV1, stdXTilde1, stdV0, hne0,
      halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 0),
      halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 1),
      halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 2),
      halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 3),
      halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 4)]
  have hpred_ev : ∀ᶠ κ in Filter.atTop,
      (stdConstDepthModel k S κ κ₃).predict 0 seq x =
        NeuralNetwork.relu (∑ i ∈ NeuralNetwork.causalMask T last,
          (hd3 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV2 k seq κ j))) last i *
            ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ i)‖⁻¹) * oneHotVec (seq i) x)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with κ hκ
    have hκ0 : κ ≠ 0 := by linarith
    rw [StandardTransformer.predict_of_pos hT_pos, StandardTransformer.logits_apply]
    congr 1
    rw [StandardTransformer.finalHidden_def, StandardTransformer.hiddenAt_succ, hhid2 κ hκ]
    have hL := stdConstDepthModel_layers_two k S κ κ₃
    dsimp only at hL
    rw [hL]
    let xTilde3 : Fin (6 * S + 3) → ℝ :=
      stdV2 k seq κ last + ∑ i ∈ NeuralNetwork.causalMask T last,
        (hd3 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV2 k seq κ j))) last i •
          ((κ ^ 6 * s0inv) • halfCopyMat 0 5).mulVec (stdHalfLN (stdV2 k seq κ i) + 0)
    have hxT3_ne : xTilde3 ≠ 0 := fun h0 ↦ by
      have hval := congr_fun h0 (hblock' 0 (seq last))
      simp only [xTilde3, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_zero,
        Matrix.smul_mulVec, halfCopyMat_mulVec_eq,
        halfPlaceBlock_hblock_of_ne (by decide : (0 : Fin 6) ≠ 5), mul_zero,
        Finset.sum_const_zero, hv2_blk0, oneHotVec_apply, ↓reduceIte, mul_one,
        Pi.zero_apply] at hval
      have : (0 : ℝ) < (κ ^ 4)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 4)
      linarith
    have hstep := stdLayerFromHalf_eval_antipodal
      (halfSlot0BlockMat 2 (2 * κ₃ * κ ^ 2 * s0inv) (2 * κ₃ * κ ^ 2 * s0inv))
      (halfSlot0BlockMat 4 (κ ^ 2 * s0inv) s0inv)
      ((κ ^ 6 * s0inv) • halfCopyMat 0 5) 0 0 (halfCopyMat 4 4) (halfCopyMat 4 3)
      (stdV2 k seq κ) (stdV2_ne seq hκ) last
    have hstep' := hstep (by
      rw [stdLayerFromHalf_attn_heads_zero]; simp only [Pi.zero_apply]; exact hxT3_ne)
    rw [stdLayerFromHalf_attn_heads_zero] at hstep'
    simp only [Pi.zero_apply] at hstep'
    rw [stdConstDepthModel_outLinear]
    change (stdOutReadout S).eval ((stdLayerFromHalf _ _ _ _ _ _ _).eval 0
        (fun j ↦ antipodalVec (stdV2 k seq κ j)) last) x = _
    rw [hstep', stdOutReadout_eval_antipodal, Pi.add_apply]
    have hffn3 : (halfCopyMat 4 3).mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
        ((halfCopyMat 4 4).mulVec (stdHalfLN xTilde3))) (hblock' 5 x) = 0 := by
      rw [halfCopyMat_mulVec_eq, halfPlaceBlock_hblock_of_ne (by decide : (5 : Fin 6) ≠ 3)]
    change xTilde3 (hblock' 5 x) +
      (halfCopyMat 4 3).mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
        ((halfCopyMat 4 4).mulVec (stdHalfLN xTilde3))) (hblock' 5 x) = _
    rw [hffn3, add_zero]
    dsimp only [xTilde3]
    rw [Pi.add_apply, hv2_blk5, zero_add, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, add_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      halfCopyMat_mulVec_eq, halfPlaceBlock_hblock_self, stdHalfLN_apply, hv2_blk0]
    have hcoeff : (κ ^ 6 * s0inv) * (Real.sqrt ↑(6 * S + 3) *
        ‖WithLp.toLp 2 (stdV2 k seq κ i)‖⁻¹ * ((κ ^ 4)⁻¹ * oneHotVec (seq i) x)) =
        κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ i)‖⁻¹ * oneHotVec (seq i) x := by
      rw [show (κ ^ 6 * s0inv) * (Real.sqrt ↑(6 * S + 3) *
          ‖WithLp.toLp 2 (stdV2 k seq κ i)‖⁻¹ * ((κ ^ 4)⁻¹ * oneHotVec (seq i) x)) =
          (s0inv * s0) * (κ ^ 6 * (κ ^ 4)⁻¹) *
            (‖WithLp.toLp 2 (stdV2 k seq κ i)‖⁻¹ * oneHotVec (seq i) x) by simp only [s0]; ring,
        hs0_mul]
      have : κ ^ 6 * (κ ^ 4)⁻¹ = κ ^ 2 := by field_simp [hκ0]
      rw [this]; ring
    rw [hcoeff]
  have hsc3 : ∀ j ∈ NeuralNetwork.causalMask T last,
      Filter.Tendsto
        (fun κ ↦ (hd3 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV2 k seq κ r))) last j)
        Filter.atTop (nhds (stdIdealScore3 k κ₃ seq last j)) := by
    intro j _
    have hsc_eq : ∀ κ : ℝ,
        (hd3 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV2 k seq κ r))) last j =
          2 * κ₃ * (((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹) * stdZ2 k seq κ j) *
            ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹) * stdZ2 k seq κ last) +
            ∑ s : Fin S, ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹) * stdF2 k seq κ j s) *
              ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹) * stdF1 k seq κ last s)) := by
      intro κ
      rw [show (hd3 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV2 k seq κ r))) last j =
          dotProduct
            ((halfSlot0BlockMat 4 (κ ^ 2 * s0inv) s0inv).mulVec (stdHalfLN (stdV2 k seq κ j)))
            ((halfSlot0BlockMat 2 (2 * κ₃ * κ ^ 2 * s0inv) (2 * κ₃ * κ ^ 2 * s0inv)).mulVec
              (stdHalfLN (stdV2 k seq κ last))) by
        have h := halfRelPosHead_score_antipodal
          (halfSlot0BlockMat 2 (2 * κ₃ * κ ^ 2 * s0inv) (2 * κ₃ * κ ^ 2 * s0inv))
          (halfSlot0BlockMat 4 (κ ^ 2 * s0inv) s0inv)
          ((κ ^ 6 * s0inv) • halfCopyMat 0 5) 0 0
          (fun r ↦ stdHalfLN (stdV2 k seq κ r)) last j
        simpa [hd3, Pi.zero_apply, add_zero] using h]
      rw [dotProduct_halfSlot0BlockMat]
      simp only [stdHalfLN_apply, hv2_slot0, hv2_blk4, hv2_blk2]
      have hterm1 : (κ ^ 2 * s0inv * (Real.sqrt ↑(6 * S + 3) *
            ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹ * stdZ2 k seq κ j)) *
          (2 * κ₃ * κ ^ 2 * s0inv * (Real.sqrt ↑(6 * S + 3) *
            ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹ * stdZ2 k seq κ last)) =
          2 * κ₃ * ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹ * stdZ2 k seq κ j) *
            (κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹ * stdZ2 k seq κ last)) := by
        calc _ = 2 * κ₃ * ((s0inv * s0) * (s0inv * s0)) *
            ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹ * stdZ2 k seq κ j) *
            (κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹ * stdZ2 k seq κ last)) := by
              simp only [s0]; ring
          _ = _ := by rw [hs0_mul]; ring
      have hterm2 : s0inv * (2 * κ₃ * κ ^ 2 * s0inv) * ∑ s : Fin S,
          (Real.sqrt ↑(6 * S + 3) * ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹ *
            (κ ^ 2 * stdF2 k seq κ j s)) *
          (Real.sqrt ↑(6 * S + 3) * ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹ *
            stdF1 k seq κ last s) =
          2 * κ₃ * ∑ s : Fin S, (κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹ *
            stdF2 k seq κ j s) *
            (κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹ * stdF1 k seq κ last s) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        calc _ = 2 * κ₃ * ((s0inv * s0) * (s0inv * s0)) *
            ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ j)‖⁻¹ * stdF2 k seq κ j s) *
            (κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ last)‖⁻¹ * stdF1 k seq κ last s)) := by
              simp only [s0]; ring
          _ = _ := by rw [hs0_mul]; ring
      rw [hterm1, hterm2, mul_add]
    simp_rw [hsc_eq]
    rw [show stdIdealScore3 k κ₃ seq last j =
        2 * κ₃ * ((1 * stdIdealZ k j) * (1 * stdIdealZ k last) +
          ∑ s : Fin S, (1 * stdUnitKeyVec k seq j s) * (1 * stdUnitQueryVec k seq last s)) by
      simp [stdIdealScore3_def, dotProduct]]
    refine Filter.Tendsto.const_mul (2 * κ₃) ?_
    refine (((hv2_norm_rate j).mul (hz2_tendsto j)).mul
      ((hv2_norm_rate last).mul (hz2_tendsto last))).add
      (tendsto_sum_finset'' _ fun s _ ↦
        ((hv2_norm_rate j).mul (hf2_tendsto j s)).mul
          ((hv2_norm_rate last).mul (hf1_tendsto last s)))
  have hsum_tendsto : Filter.Tendsto (fun κ ↦ ∑ i ∈ NeuralNetwork.causalMask T last,
        (hd3 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV2 k seq κ j))) last i *
          ((κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ i)‖⁻¹) * oneHotVec (seq i) x))
      Filter.atTop (nhds (∑ i ∈ NeuralNetwork.causalMask T last,
        (NeuralNetwork.causalMask T last).softmax (stdIdealScore3 k κ₃ seq last) i *
          oneHotVec (seq i) x)) := by
    refine tendsto_sum_finset'' _ fun i hi ↦ ?_
    have hw_eq : ∀ κ, (hd3 κ).attnWeights (fun j ↦ antipodalVec (stdHalfLN (stdV2 k seq κ j)))
          last i =
        (NeuralNetwork.causalMask T last).softmax
          (fun j ↦ (hd3 κ).score (fun r ↦ antipodalVec (stdHalfLN (stdV2 k seq κ r))) last j) i :=
      fun κ ↦ RelPosHead.attnWeights_of_mem _ _ _ hi
    simp_rw [hw_eq]
    have hsoft := tendsto_softmax_of_tendsto' (NeuralNetwork.causalMask_nonempty last) hsc3 i hi
    have hval : Filter.Tendsto
        (fun κ ↦ (κ ^ 2 * ‖WithLp.toLp 2 (stdV2 k seq κ i)‖⁻¹) * oneHotVec (seq i) x)
        Filter.atTop (nhds (1 * oneHotVec (seq i) x)) :=
      (hv2_norm_rate i).mul_const _
    rw [one_mul] at hval
    exact hsoft.mul hval
  rw [Filter.tendsto_congr' hpred_ev, stdIdealPredict_def]
  exact (NeuralNetwork.continuous_relu.tendsto _).comp hsum_tendsto

/-! ### Main Theorem and Non-Vacuity Witness for `StandardTransformer` -/

/-- Every conditional $k$-gram model over an alphabet of size $S$ is uniformly represented by a
3-layer, 1-head-per-layer standard Pre-LN transformer (`StandardTransformer` from `Figure 1`)
with relative position encodings, ReLU feed-forward networks, and unregularized coordinatewise
layer normalization (`eps = 0`) using embedding dimension $12 S + 6 = O(S)$ independent of $k$
and $T$. -/
theorem theorem_main_standard (k S : ℕ) :
    StandardRepresentsCondKGram k S 3 (12 * S + 6) (fun _ ↦ 1) := by
  rw [show 12 * S + 6 = 2 * (6 * S + 3) by omega]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact stdRepresentsCondKGram_zero S
  · rw [standardRepresentsCondKGram_iff]; intro T hT ε hε
    let last : Fin T := ⟨T - 1, by omega⟩
    let P : (Fin T → Fin S) × Fin S → Prop := fun p ↦ (matchIndices k p.1 last).Nonempty
    rcases exists_uniform_approx_of_tendsto (P := P)
        (F := fun κ₃ p ↦ stdIdealPredict k (by omega) κ₃ p.1 p.2)
        (G := fun p ↦ condKGram k p.1 p.2)
        (fun p hp ↦ tendsto_stdIdealPredict_condKGram hk hT p.1 hp p.2) (half_pos hε) with ⟨κ₃, hκ₃⟩
    rcases exists_uniform_approx_of_tendsto (P := P)
        (F := fun κ p ↦ (stdConstDepthModel k S κ κ₃).predict 0 p.1 p.2)
        (G := fun p ↦ stdIdealPredict k (by omega) κ₃ p.1 p.2)
        (fun p _ ↦ tendsto_stdConstDepthModel_stdIdealPredict hk hT κ₃ p.1 p.2)
        (half_pos hε) with ⟨κ, hκ⟩
    refine ⟨stdConstDepthModel k S κ κ₃, fun seq hne x ↦ ?_⟩
    have h1 := hκ (seq, x) hne; have h2 := hκ₃ (seq, x) hne; dsimp only at h1 h2
    linarith [abs_sub_le ((stdConstDepthModel k S κ κ₃).predict 0 seq x)
      (stdIdealPredict k (by omega) κ₃ seq x) (condKGram k seq x)]

/-- Uniform $O(S)$-width constant-depth expressivity across all Markov orders $k \in \mathbb{N}$
for the standard Pre-LN `Figure 1` architecture (`StandardTransformer`): for every alphabet size
$S$, a single embedding dimension $d \le 12 S + 6$ suffices for 3-layer, 1-head-per-layer
standard Pre-LN transformers to represent the conditional $k$-gram model for every $k$. -/
theorem exists_constant_depth_standard_represents_condKGram (S : ℕ) :
    ∃ d : ℕ, d ≤ 12 * S + 6 ∧ ∀ k : ℕ, StandardRepresentsCondKGram k S 3 d (fun _ ↦ 1) :=
  ⟨12 * S + 6, le_rfl, fun k ↦ theorem_main_standard k S⟩

/-- Non-vacuity witness for `theorem_main_standard` at Markov order $k = 2$ and binary alphabet
$S = 2$: there exists an explicit sequence `seq : Fin 6 → Fin 2` whose trailing 2-gram appears
twice with distinct continuation symbols (`0 < condKGram 2 seq 0 < 1`) together with a concrete
3-layer `StandardTransformer 2 3 30 (fun _ ↦ 1)` approximating `condKGram 2 seq` within `1 / 10`. -/
theorem exists_nonvacuous_constant_depth_standard_condKGram :
    ∃ (seq : Fin 6 → Fin 2) (M : StandardTransformer 2 3 30 (fun _ ↦ 1)),
      (matchIndices 2 seq ⟨5, by omega⟩).Nonempty ∧
      (0 < condKGram 2 seq 0 ∧ condKGram 2 seq 0 < 1) ∧
      ∀ x : Fin 2, |M.predict 0 seq x - condKGram 2 seq x| < 1 / 10 := by
  let seq : Fin 6 → Fin 2 := ![0, 0, 1, 0, 0, 0]
  let i2 : Fin 6 := ⟨2, by omega⟩; let i5 : Fin 6 := ⟨5, by omega⟩
  have hm2 : i2 ∈ matchIndices 2 seq i5 := mem_matchIndices_iff.mpr
    ⟨by decide, historyMatches_iff.mpr ⟨by decide, by decide, fun j ↦ by fin_cases j <;> rfl⟩⟩
  have hm5 : i5 ∈ matchIndices 2 seq i5 := mem_matchIndices_iff.mpr
    ⟨by decide, historyMatches_iff.mpr ⟨by decide, by decide, fun j ↦ by fin_cases j <;> rfl⟩⟩
  have hne : (matchIndices 2 seq i5).Nonempty := ⟨i5, hm5⟩
  have hcond_pos : 0 < condKGram 2 seq 0 := by
    rw [condKGram_of_pos 2 (by omega)]; exact div_pos (Nat.cast_pos.mpr
      (Finset.Nonempty.card_pos ⟨i5, Finset.mem_filter.mpr ⟨hm5, rfl⟩⟩))
      (Nat.cast_pos.mpr hne.card_pos)
  have hcond_lt : condKGram 2 seq 0 < 1 := by
    rw [condKGram_of_pos 2 (by omega), div_lt_one (Nat.cast_pos.mpr hne.card_pos)]
    exact_mod_cast Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
      have hseq2 : seq i2 = 0 := (Finset.mem_filter.mp (hsub hm2)).2; revert hseq2; decide⟩
  rcases (standardRepresentsCondKGram_iff.mp (theorem_main_standard 2 2)) 6 (by omega)
    (1 / 10) (by norm_num) with ⟨M, hM⟩
  exact ⟨seq, M, hne, ⟨hcond_pos, hcond_lt⟩, hM seq hne⟩

end Papers.arxiv_2407_17686
