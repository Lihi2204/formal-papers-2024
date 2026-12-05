module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Sawicki, "Compactness in Lorentz
   sequence spaces", arXiv:2406.09565, https://arxiv.org/abs/2406.09565. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09565.UniformDecay

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Head and Tail Functionals and Section 4 Tail Estimates

This module formalizes the head/tail functionals (`tailSeq`, `tailSeqLorentz`, `tailComplementPow`,
`invWeight`, `normHead`, `normTail`, `weightHead`, `weightTail`, `tailNormPow`), Lemma 4.4
(`mainlem4_chain`), and Remark 4.2 (`isEquinormed_of_uniform_tailNormPow`) from Section 4 of Paweł
Sawicki's paper *Compactness in Lorentz sequence spaces* (`arXiv:2406.09565`) under standard Lean
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal Pointwise Topology

/-! ### Tail and head functionals (`tailSeq`, `tailComplementPow`, `invWeight`, `normHead`,
`normTail`, `weightHead`, `weightTail`, `tailNormPow`) -/

/-- The `i`-shifted tail sequence `k ↦ a (i + k)` of `a : ℕ → ℝ`. -/
def tailSeq (i : ℕ) (a : ℕ → ℝ) : ℕ → ℝ := fun k ↦ a (i + k)

/-- Definitional unfolding of `tailSeq`. -/
theorem tailSeq_def (i : ℕ) (a : ℕ → ℝ) : tailSeq i a = fun k ↦ a (i + k) := rfl

/-- Pointwise evaluation of `tailSeq`. -/
@[simp, grind =]
theorem tailSeq_apply (i : ℕ) (a : ℕ → ℝ) (k : ℕ) : tailSeq i a k = a (i + k) := rfl

/-- Shifting by `0` leaves a sequence unchanged. -/
@[simp]
theorem tailSeq_zero (a : ℕ → ℝ) : tailSeq 0 a = a := by ext k; simp [tailSeq_apply]

/-- Shifting commutes with pointwise addition. -/
theorem tailSeq_add (i : ℕ) (a b : ℕ → ℝ) : tailSeq i (a + b) = tailSeq i a + tailSeq i b := rfl

/-- Shifting commutes with scalar multiplication. -/
theorem tailSeq_smul (i : ℕ) (c : ℝ) (a : ℕ → ℝ) : tailSeq i (c • a) = c • tailSeq i a := rfl

/-- Iterated tail shifts compose by adding offsets. -/
theorem tailSeq_tailSeq (i j : ℕ) (a : ℕ → ℝ) :
    tailSeq i (tailSeq j a) = tailSeq (j + i) a := by ext k; simp [tailSeq_apply, Nat.add_assoc]

/-- Shifting does not increase `eLorentzNorm`. -/
theorem eLorentzNorm_tailSeq_le {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (i : ℕ) (a : ℕ → ℝ) :
    eLorentzNorm p w (tailSeq i a) ≤ eLorentzNorm p w a := by
  rw [eLorentzNorm_eq_iSup_embedding, eLorentzNorm_eq_iSup_embedding]
  refine ENNReal.rpow_le_rpow (iSup_le fun σ ↦ ?_) (one_div_nonneg.mpr hp.le)
  let σ' : ℕ ↪ ℕ := ⟨fun k ↦ i + σ k, fun _ _ h ↦ σ.injective (Nat.add_left_cancel h)⟩
  have heq : eLorentzPermSum (tailSeq i a) p w σ = eLorentzPermSum a p w σ' := by
    rw [eLorentzPermSum_def, eLorentzPermSum_def]; rfl
  rw [heq]
  exact le_iSup (fun τ : ℕ ↪ ℕ ↦ eLorentzPermSum a p w τ) σ'

/-- `MemLorentzSeq` is closed under tail shifting. -/
theorem MemLorentzSeq.tailSeq {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (i : ℕ) {a : ℕ → ℝ}
    (ha : MemLorentzSeq p w a) : MemLorentzSeq p w (tailSeq i a) :=
  lt_of_le_of_lt (eLorentzNorm_tailSeq_le hp w i a) ha

/-- The continuous linear tail-shift operator `LorentzSeq p hp w →L[ℝ] LorentzSeq p hp w`
mapping `a` to `k ↦ a (i + k)`. -/
noncomputable def tailSeqLorentz (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ) :
    LorentzSeq p hp w →L[ℝ] LorentzSeq p hp w :=
  LinearMap.mkContinuous
    { toFun a := ⟨tailSeq i a, a.mem_lorentz.tailSeq (zero_lt_one.trans_le hp) w i⟩
      map_add' _ _ := by ext k; rfl
      map_smul' _ _ := by ext k; rfl }
    1 fun a ↦ by
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      rw [one_mul, LorentzSeq.norm_def, LorentzSeq.norm_def, LorentzSeq.coe_mk]
      exact ENNReal.toReal_mono (memLorentzSeq_iff.mp a.mem_lorentz).ne
        (eLorentzNorm_tailSeq_le hp_pos w i a)

/-- Definitional unfolding of `tailSeqLorentz`. -/
theorem tailSeqLorentz_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    tailSeqLorentz p hp w i a =
      ⟨tailSeq i a, a.mem_lorentz.tailSeq (zero_lt_one.trans_le hp) w i⟩ := rfl

/-- Coercion of `tailSeqLorentz p hp w i a` to `ℕ → ℝ` agrees with `tailSeq i a`. -/
theorem coe_tailSeqLorentz (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ⇑(tailSeqLorentz p hp w i a) = tailSeq i a := rfl

/-- Pointwise evaluation of `tailSeqLorentz`. -/
@[simp, grind =]
theorem tailSeqLorentz_apply (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) (k : ℕ) : tailSeqLorentz p hp w i a k = a (i + k) := rfl

/-- Tail shifting does not increase the Lorentz norm. -/
theorem norm_tailSeqLorentz_le (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ‖tailSeqLorentz p hp w i a‖ ≤ ‖a‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [tailSeqLorentz_def, LorentzSeq.norm_def, LorentzSeq.norm_def, LorentzSeq.coe_mk]
  exact ENNReal.toReal_mono (memLorentzSeq_iff.mp a.mem_lorentz).ne
    (eLorentzNorm_tailSeq_le hp_pos w i a)

/-- Tail shifting at index `0` is the identity operator. -/
@[simp]
theorem tailSeqLorentz_zero_index (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (a : LorentzSeq p hp w) : tailSeqLorentz p hp w 0 a = a := by
  ext k; simp [tailSeqLorentz_apply]

/-- Composing two tail shifts adds their offsets. -/
theorem tailSeqLorentz_add_index (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i j : ℕ)
    (a : LorentzSeq p hp w) :
    tailSeqLorentz p hp w (i + j) a =
      tailSeqLorentz p hp w j (tailSeqLorentz p hp w i a) := by
  ext k; simp [tailSeqLorentz_apply, Nat.add_assoc]

/-- The tail complement `\tilde{S}_i(a)` of the seminorm `S_i(a)`, computed with the shifted
weight sequence `shiftedWeight w i`. -/
noncomputable def tailComplementPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  (eLorentzNorm p (shiftedWeight w i) (tailSeq i a)).toReal ^ p

/-- Definitional unfolding of `tailComplementPow`. -/
theorem tailComplementPow_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    tailComplementPow p hp w i a =
      (eLorentzNorm p (shiftedWeight w i) (tailSeq i a)).toReal ^ p := rfl

/-- `tailComplementPow` is nonnegative. -/
theorem tailComplementPow_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ tailComplementPow p hp w i a :=
  Real.rpow_nonneg ENNReal.toReal_nonneg p

/-- For every `a ∈ L_{p, w}`, `tailSeq i a` has finite norm with respect to `shiftedWeight w i`. -/
theorem memLorentzSeq_shiftedWeight_tailSeq (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : MemLorentzSeq p (shiftedWeight w i) (tailSeq i a) :=
  (a.mem_lorentz.tailSeq (zero_lt_one.trans_le hp) w i).mono (zero_lt_one.trans_le hp)
    (shiftedWeight_nonneg w i) (fun _ ↦ le_rfl) (shiftedWeight_le w i)

private lemma eLorentzNorm_shiftedWeight_tailSeq_rpow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (i : ℕ) (a : LorentzSeq p hp w) :
    eLorentzNorm p (shiftedWeight w i) (tailSeq i a) ^ p =
      ENNReal.ofReal (tailComplementPow p hp w i a) := by
  have hmem := memLorentzSeq_shiftedWeight_tailSeq p hp w i a
  have hlt : eLorentzNorm p (shiftedWeight w i) (tailSeq i a) < ⊤ := memLorentzSeq_iff.mp hmem
  rw [tailComplementPow_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (zero_le_one.trans hp), ENNReal.ofReal_toReal hlt.ne]

private lemma summable_shiftedWeight_tailSeq_embedding (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (i : ℕ) (a : LorentzSeq p hp w) (σ : ℕ ↪ ℕ) :
    Summable (fun k : ℕ ↦ |tailSeq i a (σ k)| ^ p * shiftedWeight w i k) :=
  (memLorentzSeq_shiftedWeight_tailSeq p hp w i a).summable_embedding (zero_lt_one.trans_le hp)
    (shiftedWeight_nonneg w i) σ

private lemma tsum_embedding_le_tailComplementPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (i : ℕ) (a : LorentzSeq p hp w) (σ : ℕ ↪ ℕ) :
    ∑' k : ℕ, |tailSeq i a (σ k)| ^ p * shiftedWeight w i k ≤ tailComplementPow p hp w i a := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hle : ENNReal.ofReal (∑' k : ℕ, |tailSeq i a (σ k)| ^ p * shiftedWeight w i k) ≤
      ENNReal.ofReal (tailComplementPow p hp w i a) := by
    rw [← eLorentzPermSum_eq_of_summable (shiftedWeight_nonneg w i)
      (summable_shiftedWeight_tailSeq_embedding p hp w i a σ),
      ← eLorentzNorm_shiftedWeight_tailSeq_rpow p hp w i a]
    exact eLorentzPermSum_le_eLorentzNorm_rpow hp_pos (shiftedWeight w i) (tailSeq i a) σ
  exact (ENNReal.ofReal_le_ofReal_iff (tailComplementPow_nonneg p hp w i a)).mp hle

/-- Supremum formula for `tailComplementPow` over all injections `ℕ ↪ ℕ`. -/
theorem tailComplementPow_eq_iSup_embedding (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    tailComplementPow p hp w i a =
      ⨆ σ : ℕ ↪ ℕ, ∑' k : ℕ, |tailSeq i a (σ k)| ^ p * shiftedWeight w i k := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (tsum_embedding_le_tailComplementPow p hp w i a) fun M hM ↦ ?_).symm
  by_cases hM0 : M < 0
  · exact ⟨Function.Embedding.refl ℕ, hM0.trans_le (tsum_nonneg fun k ↦
      mul_nonneg (by positivity) (shiftedWeight_nonneg w i k))⟩
  · have hM_nonneg : 0 ≤ M := not_lt.mp hM0
    have ha_pos : 0 < tailComplementPow p hp w i a := lt_of_le_of_lt hM_nonneg hM
    have hlt : ENNReal.ofReal M <
        ⨆ σ : ℕ ↪ ℕ, eLorentzPermSum (tailSeq i a) p (shiftedWeight w i) σ := by
      rw [← eLorentzNorm_rpow_eq_iSup_embedding hp_pos,
        eLorentzNorm_shiftedWeight_tailSeq_rpow p hp w i a]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hM
    obtain ⟨σ, hσ⟩ := lt_iSup_iff.mp hlt
    refine ⟨σ, ?_⟩
    rw [eLorentzPermSum_eq_of_summable (shiftedWeight_nonneg w i)
      (summable_shiftedWeight_tailSeq_embedding p hp w i a σ)] at hσ
    by_contra! hle
    exact hσ.not_ge (ENNReal.ofReal_le_ofReal hle)

/-- The inverse-pulled-back weight `j ↦ w (σ⁻¹ j)` extended by `0` outside `Set.range σ`. -/
noncomputable def invWeight (w : WeightSequence) (σ : ℕ ↪ ℕ) (j : ℕ) : ℝ := by
  classical
  exact if h : j ∈ Set.range σ then w (Classical.choose h) else 0

/-- Definitional unfolding of `invWeight`. -/
theorem invWeight_def (w : WeightSequence) (σ : ℕ ↪ ℕ) (j : ℕ) :
    invWeight w σ j = by
      classical
      exact if h : j ∈ Set.range σ then w (Classical.choose h) else 0 := rfl

/-- `invWeight w σ j` is always nonnegative. -/
theorem invWeight_nonneg (w : WeightSequence) (σ : ℕ ↪ ℕ) (j : ℕ) : 0 ≤ invWeight w σ j := by
  classical
  rw [invWeight_def]; split_ifs <;> [exact w.nonneg _; exact le_rfl]

/-- `invWeight w σ j` is at most `1`. -/
theorem invWeight_le_one (w : WeightSequence) (σ : ℕ ↪ ℕ) (j : ℕ) : invWeight w σ j ≤ 1 := by
  classical
  rw [invWeight_def]; split_ifs <;> [exact w.le_one _; exact zero_le_one]

/-- Evaluating `invWeight w σ` along `σ k` recovers `w k`. -/
theorem invWeight_apply_eq (w : WeightSequence) (σ : ℕ ↪ ℕ) (k : ℕ) :
    invWeight w σ (σ k) = w k := by
  classical
  have hk : σ k ∈ Set.range σ := ⟨k, rfl⟩
  rw [invWeight_def]; simp only [hk, ↓reduceDIte]
  rw [σ.injective (Classical.choose_spec hk)]

/-- Outside the range of `σ`, `invWeight w σ` vanishes. -/
theorem invWeight_eq_zero_of_notMem (w : WeightSequence) (σ : ℕ ↪ ℕ) {j : ℕ}
    (hj : j ∉ Set.range σ) : invWeight w σ j = 0 := by
  classical
  rw [invWeight_def]; simp [hj]

/-- Summability of `j ↦ |a j| ^ p * invWeight w σ j` for any `a ∈ L_{p, w}` and injection `σ`. -/
theorem summable_abs_rpow_mul_invWeight {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) (σ : ℕ ↪ ℕ) :
    Summable (fun j : ℕ ↦ |a j| ^ p * invWeight w σ j) := by
  refine (σ.injective.summable_iff fun j hj ↦ ?_).mp ?_
  · rw [invWeight_eq_zero_of_notMem w σ hj, mul_zero]
  · exact (a.summable_embedding σ).congr fun k ↦ by simp [Function.comp_apply, invWeight_apply_eq]

/-- Reindexing `∑' j, |a j| ^ p * invWeight w σ j` along `σ` gives `∑' k, |a (σ k)| ^ p * w k`. -/
theorem tsum_abs_rpow_mul_invWeight {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) (σ : ℕ ↪ ℕ) :
    ∑' j : ℕ, |a j| ^ p * invWeight w σ j = ∑' k : ℕ, |a (σ k)| ^ p * w k := by
  have hsupp : Function.support (fun j : ℕ ↦ |a j| ^ p * invWeight w σ j) ⊆ Set.range σ := by
    intro j hj; by_contra hj_not
    rw [Function.mem_support, invWeight_eq_zero_of_notMem w σ hj_not, mul_zero] at hj; exact hj rfl
  rw [← σ.injective.tsum_eq hsupp]
  exact tsum_congr fun k ↦ by rw [invWeight_apply_eq]

/-- `HasSum` identity for `j ↦ |a j| ^ p * invWeight w σ j` to `‖a‖ ^ p` when `σ` is a
nonincreasing rearrangement covering the support of `a`. -/
theorem hasSum_abs_rpow_mul_invWeight_of_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) {σ : ℕ ↪ ℕ} (hσ : Antitone (fun k : ℕ ↦ |a (σ k)|))
    (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) :
    HasSum (fun j : ℕ ↦ |a j| ^ p * invWeight w σ j) (‖a‖ ^ p) := by
  have hs := summable_abs_rpow_mul_invWeight a σ
  have htsum : ∑' j : ℕ, |a j| ^ p * invWeight w σ j = ‖a‖ ^ p := by
    rw [tsum_abs_rpow_mul_invWeight, a.norm_rpow_eq_tsum_of_antitone hσ hcov]
  exact htsum ▸ hs.hasSum

/-- Summability of `j ↦ |a j| ^ p * invWeight w σ j` for a nonincreasing rearrangement covering
the support of `a`. -/
theorem summable_abs_rpow_mul_invWeight_of_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) {σ : ℕ ↪ ℕ} (hσ : Antitone (fun k : ℕ ↦ |a (σ k)|))
    (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) :
    Summable (fun j : ℕ ↦ |a j| ^ p * invWeight w σ j) :=
  (hasSum_abs_rpow_mul_invWeight_of_antitone a hσ hcov).summable

/-- Evaluation of `∑' j, |a j| ^ p * invWeight w σ j = ‖a‖ ^ p` for a nonincreasing rearrangement
covering the support of `a`. -/
theorem tsum_abs_rpow_mul_invWeight_of_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) {σ : ℕ ↪ ℕ} (hσ : Antitone (fun k : ℕ ↦ |a (σ k)|))
    (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) :
    ∑' j : ℕ, |a j| ^ p * invWeight w σ j = ‖a‖ ^ p :=
  (hasSum_abs_rpow_mul_invWeight_of_antitone a hσ hcov).tsum_eq

/-- Parametric head sum of the weighted `p`-norm along an injection `σ : ℕ ↪ ℕ`. -/
noncomputable def normHeadOf (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  ∑ j ∈ Finset.range i, |a j| ^ p * invWeight w σ j

/-- Definitional unfolding of `normHeadOf`. -/
theorem normHeadOf_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normHeadOf p hp w σ i a = ∑ j ∈ Finset.range i, |a j| ^ p * invWeight w σ j := rfl

/-- `normHeadOf` is nonnegative. -/
theorem normHeadOf_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ normHeadOf p hp w σ i a :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (invWeight_nonneg w σ _)

/-- Parametric tail sum of the weighted `p`-norm along an injection `σ : ℕ ↪ ℕ`. -/
noncomputable def normTailOf (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  ∑' j : ℕ, |a (i + j)| ^ p * invWeight w σ (i + j)

/-- Definitional unfolding of `normTailOf`. -/
theorem normTailOf_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normTailOf p hp w σ i a = ∑' j : ℕ, |a (i + j)| ^ p * invWeight w σ (i + j) := rfl

/-- `normTailOf` is nonnegative. -/
theorem normTailOf_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ normTailOf p hp w σ i a :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (invWeight_nonneg w σ _)

/-- Splitting `normHeadOf + normTailOf` recovers the full inverse-weight series. -/
theorem normHeadOf_add_normTailOf (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normHeadOf p hp w σ i a + normTailOf p hp w σ i a =
      ∑' j : ℕ, |a j| ^ p * invWeight w σ j := by
  rw [normHeadOf_def, normTailOf_def]
  have hshift : (∑' j : ℕ, |a (i + j)| ^ p * invWeight w σ (i + j)) =
      ∑' j : ℕ, |a (j + i)| ^ p * invWeight w σ (j + i) :=
    tsum_congr fun j ↦ by simp only [add_comm i j]
  rw [hshift]
  exact (summable_abs_rpow_mul_invWeight a σ).sum_add_tsum_nat_add i

/-- The canonical head of the norm `H_i(a)` using `optimalRearrangement a`. -/
noncomputable def normHead (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  normHeadOf p hp w (optimalRearrangement a) i a

/-- Definitional unfolding of `normHead`. -/
theorem normHead_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normHead p hp w i a = normHeadOf p hp w (optimalRearrangement a) i a := rfl

/-- `normHead` is nonnegative. -/
theorem normHead_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ normHead p hp w i a :=
  normHeadOf_nonneg p hp w (optimalRearrangement a) i a

/-- The canonical tail of the norm `\tilde{H}_i(a)` using `optimalRearrangement a`. -/
noncomputable def normTail (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  normTailOf p hp w (optimalRearrangement a) i a

/-- Definitional unfolding of `normTail`. -/
theorem normTail_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normTail p hp w i a = normTailOf p hp w (optimalRearrangement a) i a := rfl

/-- `normTail` is nonnegative. -/
theorem normTail_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ normTail p hp w i a :=
  normTailOf_nonneg p hp w (optimalRearrangement a) i a

/-- Decomposition `H_i(a) + \tilde{H}_i(a) = ‖a‖ ^ p`. -/
theorem normHead_add_normTail (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : normHead p hp w i a + normTail p hp w i a = ‖a‖ ^ p := by
  rw [normHead_def, normTail_def, normHeadOf_add_normTailOf]
  exact tsum_abs_rpow_mul_invWeight_of_antitone a (optimalRearrangement_antitone a)
    fun _ hm ↦ mem_range_optimalRearrangement_of_ne_zero a hm

/-- The head by weight of the norm `W_i(a)`. -/
noncomputable def weightHead (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  ∑ j ∈ Finset.range i, |a (optimalRearrangement a j)| ^ p * w j

/-- Definitional unfolding of `weightHead`. -/
theorem weightHead_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    weightHead p hp w i a = ∑ j ∈ Finset.range i, |a (optimalRearrangement a j)| ^ p * w j := rfl

/-- `weightHead` is nonnegative. -/
theorem weightHead_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ weightHead p hp w i a :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (w.nonneg j)

/-- The tail by weight of the norm `\tilde{W}_i(a)`. -/
noncomputable def weightTail (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  ∑' j : ℕ, |a (optimalRearrangement a (i + j))| ^ p * w (i + j)

/-- Definitional unfolding of `weightTail`. -/
theorem weightTail_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    weightTail p hp w i a =
      ∑' j : ℕ, |a (optimalRearrangement a (i + j))| ^ p * w (i + j) := rfl

/-- `weightTail` is nonnegative. -/
theorem weightTail_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ weightTail p hp w i a :=
  tsum_nonneg fun j ↦ mul_nonneg (by positivity) (w.nonneg (i + j))

/-- Decomposition `W_i(a) + \tilde{W}_i(a) = ‖a‖ ^ p`. -/
theorem weightHead_add_weightTail (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : weightHead p hp w i a + weightTail p hp w i a = ‖a‖ ^ p := by
  rw [weightHead_def, weightTail_def, norm_rpow_eq_tsum_optimalRearrangement]
  have hshift : (∑' j : ℕ, |a (optimalRearrangement a (i + j))| ^ p * w (i + j)) =
      ∑' j : ℕ, |a (optimalRearrangement a (j + i))| ^ p * w (j + i) :=
    tsum_congr fun j ↦ by simp only [add_comm i j]
  rw [hshift]
  exact (a.summable_embedding (optimalRearrangement a)).sum_add_tsum_nat_add i

/-- The `p`-th power `T_i(a) = ‖tailSeqLorentz p hp w i a‖ ^ p` of the `i`-th tail norm. -/
noncomputable def tailNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  ‖tailSeqLorentz p hp w i a‖ ^ p

/-- Definitional unfolding of `tailNormPow`. -/
theorem tailNormPow_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : tailNormPow p hp w i a = ‖tailSeqLorentz p hp w i a‖ ^ p := rfl

/-- Evaluation of `tailNormPow`. -/
@[simp, grind =]
theorem tailNormPow_apply (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : tailNormPow p hp w i a = ‖tailSeqLorentz p hp w i a‖ ^ p := rfl

/-- `tailNormPow` is nonnegative. -/
theorem tailNormPow_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : 0 ≤ tailNormPow p hp w i a := Real.rpow_nonneg (norm_nonneg _) p

/-- `tailNormPow` is antitone in the tail offset `i`. -/
theorem antitone_tailNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (a : LorentzSeq p hp w) :
    Antitone (fun i : ℕ ↦ tailNormPow p hp w i a) := by
  intro i j hij; dsimp only
  rw [tailNormPow_apply, tailNormPow_apply, ← Nat.add_sub_of_le hij,
    tailSeqLorentz_add_index p hp w i (j - i) a]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_tailSeqLorentz_le p hp w (j - i) _)
    (zero_le_one.trans hp)

/-- `tailNormPow p hp w i a` is bounded above by `‖a‖ ^ p`. -/
theorem tailNormPow_le_norm_rpow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : tailNormPow p hp w i a ≤ ‖a‖ ^ p := by
  rw [tailNormPow_apply]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_tailSeqLorentz_le p hp w i a)
    (zero_le_one.trans hp)

/-! ### Section 4 tail inequalities (`mainlem4` and `mainrem2`) -/

/-- Inequality relating the truncation and tail-complement norm powers:
`S_i(a) + \tilde{S}_i(a) ≤ ‖a‖ ^ p`. -/
theorem truncNormPow_add_tailComplementPow_le (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    truncNormPow p hp w i a + tailComplementPow p hp w i a ≤ ‖a‖ ^ p := by
  obtain ⟨τ, hτ_lt, _, hτ_eq⟩ := exists_embedding_truncSeminorm_rpow_eq p hp w i a
  have : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  have hle_sub : tailComplementPow p hp w i a ≤ ‖a‖ ^ p - truncNormPow p hp w i a := by
    rw [tailComplementPow_eq_iSup_embedding]
    refine ciSup_le fun ψ ↦ ?_
    let ξfun : ℕ ↪ ℕ :=
      ⟨fun k ↦ if k < i then τ k else i + ψ (k - i), fun k₁ k₂ h ↦ by
        dsimp only at h
        by_cases hk₁ : k₁ < i <;> by_cases hk₂ : k₂ < i
        · simp only [hk₁, hk₂, ↓reduceIte] at h; exact τ.injective h
        · simp only [hk₁, hk₂, ↓reduceIte] at h; have := hτ_lt k₁ hk₁; omega
        · simp only [hk₁, hk₂, ↓reduceIte] at h; have := hτ_lt k₂ hk₂; omega
        · simp only [hk₁, hk₂, ↓reduceIte] at h
          have hsub := ψ.injective (Nat.add_left_cancel h); omega⟩
    have hsplit := (a.summable_embedding ξfun).sum_add_tsum_nat_add i
    have hhead : ∑ k ∈ Finset.range i, |a (ξfun k)| ^ p * w k = truncNormPow p hp w i a := by
      rw [truncNormPow_apply, hτ_eq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hξ : ξfun k = τ k := by
        change (if k < i then τ k else i + ψ (k - i)) = τ k
        simp only [Finset.mem_range.mp hk, ↓reduceIte]
      rw [hξ]
    have htail : ∑' k : ℕ, |a (ξfun (k + i))| ^ p * w (k + i) =
        ∑' k : ℕ, |tailSeq i a (ψ k)| ^ p * shiftedWeight w i k := by
      refine tsum_congr fun k ↦ ?_
      have hξ : ξfun (k + i) = i + ψ k := by
        change (if k + i < i then τ (k + i) else i + ψ (k + i - i)) = i + ψ k
        simp only [show ¬ k + i < i by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [hξ, tailSeq_apply, shiftedWeight_apply, add_comm k i]
    have htot := a.tsum_embedding_le_norm_rpow ξfun
    linarith
  linarith

private lemma le_orderEmbOfFin_tail {s : Finset ℕ} {m : ℕ} (hcard : s.card = m) (r : Fin m) :
    (r : ℕ) ≤ s.orderEmbOfFin hcard r := by
  rcases r with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hlt : s.orderEmbOfFin hcard ⟨k, hk'⟩ < s.orderEmbOfFin hcard ⟨k + 1, hk⟩ :=
      (s.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)

private lemma sum_filter_invWeight_le_norm_rpow {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (σ : ℕ ↪ ℕ) (a b : LorentzSeq p hp w) (S : Finset ℕ) (h : ℕ → ℕ) (M : ℕ)
    (hS_range : ∀ t ∈ S, t ∈ Set.range σ) (h_lt : ∀ t ∈ S, h t < M)
    (h_inj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, h t₁ = h t₂ → t₁ = t₂) (hb : ∀ t ∈ S, b (h t) = a t) :
    ∑ t ∈ S, |a t| ^ p * invWeight w σ t ≤ ‖b‖ ^ p := by
  classical
  let pick : ℕ → ℕ := fun t ↦ if ht : t ∈ Set.range σ then Classical.choose ht else 0
  have hpick_spec : ∀ t ∈ S, σ (pick t) = t := fun t ht ↦ by
    simp only [pick, hS_range t ht, ↓reduceDIte]
    exact Classical.choose_spec (hS_range t ht)
  let K : Finset ℕ := S.image pick
  let m : ℕ := K.card
  let e : Fin m ≃o K := K.orderIsoOfFin rfl
  have he_ge : ∀ r : Fin m, (r : ℕ) ≤ (e r).1 := fun r ↦ le_orderEmbOfFin_tail (s := K) rfl r
  have hσe_mem : ∀ r : Fin m, σ (e r).1 ∈ S := fun r ↦ by
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp (e r).2
    rw [← hteq, hpick_spec t ht]; exact ht
  have hbij : ∑ t ∈ S, |a t| ^ p * invWeight w σ t =
      ∑ k ∈ K, |a (σ k)| ^ p * invWeight w σ (σ k) := by
    refine Finset.sum_bij (fun t _ ↦ pick t) (fun _ ht ↦ Finset.mem_image_of_mem pick ht)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by rw [← hpick_spec t₁ ht₁, ← hpick_spec t₂ ht₂, heq])
      (fun k hk ↦ by obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk; exact ⟨t, ht, rfl⟩)
      (fun t ht ↦ by rw [hpick_spec t ht])
  let ξfun : ℕ ↪ ℕ :=
    ⟨fun r ↦ if hr : r < m then h (σ (e ⟨r, hr⟩).1) else M + r, fun r₁ r₂ heq ↦ by
      dsimp only at heq
      by_cases h1 : r₁ < m <;> by_cases h2 : r₂ < m
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hσeq := h_inj _ (hσe_mem ⟨r₁, h1⟩) _ (hσe_mem ⟨r₂, h2⟩) heq
        exact congrArg Fin.val (e.injective (Subtype.ext (σ.injective hσeq)))
      · simp only [h1, h2, ↓reduceDIte] at heq; have := h_lt _ (hσe_mem ⟨r₁, h1⟩); omega
      · simp only [h1, h2, ↓reduceDIte] at heq; have := h_lt _ (hσe_mem ⟨r₂, h2⟩); omega
      · simp only [h1, h2, ↓reduceDIte] at heq; omega⟩
  have hsum_le : ∑ t ∈ S, |a t| ^ p * invWeight w σ t ≤
      ∑ r ∈ Finset.range m, |b (ξfun r)| ^ p * w r := by
    rw [hbij, ← Finset.sum_coe_sort K]
    have hequiv : ∑ k : K, |a (σ k.1)| ^ p * invWeight w σ (σ k.1) =
        ∑ r : Fin m, |a (σ (e r).1)| ^ p * invWeight w σ (σ (e r).1) :=
      (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm
    rw [hequiv, Finset.sum_range]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [invWeight_apply_eq]
    have hξr : ξfun r.1 = h (σ (e r).1) := by
      change (if hr : r.1 < m then h (σ (e ⟨r.1, hr⟩).1) else M + r.1) = h (σ (e r).1)
      simp [r.2]
    rw [hξr, hb _ (hσe_mem r)]
    exact mul_le_mul_of_nonneg_left (w.antitone (he_ge r)) (by positivity)
  have htsum_le : ∑ r ∈ Finset.range m, |b (ξfun r)| ^ p * w r ≤ ‖b‖ ^ p :=
    ((b.summable_embedding ξfun).sum_le_tsum (Finset.range m) fun r _ ↦
      mul_nonneg (by positivity) (w.nonneg r)).trans (b.tsum_embedding_le_norm_rpow ξfun)
  exact hsum_le.trans htsum_le

/-- For any injection `σ : ℕ ↪ ℕ`, `normHeadOf p hp w σ i a ≤ truncNormPow p hp w i a`. -/
theorem normHeadOf_le_truncNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normHeadOf p hp w σ i a ≤ truncNormPow p hp w i a := by
  classical
  let S : Finset ℕ := (Finset.range i).filter (fun j ↦ j ∈ Set.range σ)
  have hsum_s : normHeadOf p hp w σ i a = ∑ t ∈ S, |a t| ^ p * invWeight w σ t := by
    rw [normHeadOf_def, ← Finset.sum_filter_add_sum_filter_not (Finset.range i)
      (fun j ↦ j ∈ Set.range σ)]
    have hzero : ∑ j ∈ (Finset.range i).filter (fun j ↦ ¬ j ∈ Set.range σ),
        |a j| ^ p * invWeight w σ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [invWeight_eq_zero_of_notMem w σ (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hzero, add_zero]
  rw [hsum_s, truncNormPow_apply, truncSeminorm_apply]
  exact sum_filter_invWeight_le_norm_rpow σ a (truncProj p hp w i a) S id i
    (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
    (fun _ ht ↦ Finset.mem_range.mp (Finset.mem_filter.mp ht).1) (fun _ _ _ _ h ↦ h)
    (fun _ ht ↦ truncProj_apply_lt p hp w a (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))

/-- Head bound: `normHead p hp w i a ≤ truncNormPow p hp w i a`. -/
theorem normHead_le_truncNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normHead p hp w i a ≤ truncNormPow p hp w i a :=
  normHeadOf_le_truncNormPow p hp w (optimalRearrangement a) i a

/-- For any injection `σ : ℕ ↪ ℕ`, `normTailOf p hp w σ i a ≤ tailNormPow p hp w i a`. -/
theorem normTailOf_le_tailNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (σ : ℕ ↪ ℕ) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normTailOf p hp w σ i a ≤ tailNormPow p hp w i a := by
  classical
  have hs_sum : Summable (fun j : ℕ ↦ |a (i + j)| ^ p * invWeight w σ (i + j)) :=
    ((summable_nat_add_iff i).mpr (summable_abs_rpow_mul_invWeight a σ)).congr fun j ↦ by
      simp only [add_comm j i]
  refine hs_sum.tsum_le_of_sum_le fun s₀ ↦ ?_
  let N : ℕ := s₀.sup id + 1
  have hs₀_le : ∑ j ∈ s₀, |a (i + j)| ^ p * invWeight w σ (i + j) ≤
      ∑ j ∈ Finset.range N, |a (i + j)| ^ p * invWeight w σ (i + j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))
      fun _ _ _ ↦ mul_nonneg (by positivity) (invWeight_nonneg w σ _)
  let s : Finset ℕ := (Finset.range N).filter (fun j ↦ (i + j) ∈ Set.range σ)
  let S : Finset ℕ := s.image (fun j ↦ i + j)
  have hsum_s : ∑ j ∈ Finset.range N, |a (i + j)| ^ p * invWeight w σ (i + j) =
      ∑ t ∈ S, |a t| ^ p * invWeight w σ t := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j ↦ (i + j) ∈ Set.range σ)]
    have hzero : ∑ j ∈ (Finset.range N).filter (fun j ↦ ¬ (i + j) ∈ Set.range σ),
        |a (i + j)| ^ p * invWeight w σ (i + j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [invWeight_eq_zero_of_notMem w σ (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hzero, add_zero, Finset.sum_image (f := fun t ↦ |a t| ^ p * invWeight w σ t)]
    intro _ _ _ _ heq; exact Nat.add_left_cancel heq
  rw [tailNormPow_apply]
  refine hs₀_le.trans (hsum_s ▸ sum_filter_invWeight_le_norm_rpow σ a
    (tailSeqLorentz p hp w i a) S (fun t ↦ t - i) N ?_ ?_ ?_ ?_)
  · intro t ht; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht; exact (Finset.mem_filter.mp hj).2
  · intro t ht; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
  · intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp ht₂; omega
  · intro t ht; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; simp [tailSeqLorentz_apply]

/-- Tail bound: `normTail p hp w i a ≤ tailNormPow p hp w i a`. -/
theorem normTail_le_tailNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    normTail p hp w i a ≤ tailNormPow p hp w i a :=
  normTailOf_le_tailNormPow p hp w (optimalRearrangement a) i a

/-- Chain of inequalities and identities relating `truncNormPow`, `tailComplementPow`,
`normHead`, `normTail`, `weightHead`, `weightTail`, and `tailNormPow`. -/
theorem mainlem4_chain (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    truncNormPow p hp w i a + tailComplementPow p hp w i a ≤ ‖a‖ ^ p ∧
      ‖a‖ ^ p = normHead p hp w i a + normTail p hp w i a ∧
      normHead p hp w i a + normTail p hp w i a =
        weightHead p hp w i a + weightTail p hp w i a ∧
      weightHead p hp w i a + weightTail p hp w i a ≤
        truncNormPow p hp w i a + tailNormPow p hp w i a := by
  have h1 := truncNormPow_add_tailComplementPow_le p hp w i a
  have h2 := (normHead_add_normTail p hp w i a).symm
  have h3 := (normHead_add_normTail p hp w i a).trans (weightHead_add_weightTail p hp w i a).symm
  have h4 : weightHead p hp w i a + weightTail p hp w i a ≤
      truncNormPow p hp w i a + tailNormPow p hp w i a := by
    rw [weightHead_add_weightTail, ← normHead_add_normTail p hp w i a]
    exact add_le_add (normHead_le_truncNormPow p hp w i a) (normTail_le_tailNormPow p hp w i a)
  exact ⟨h1, h2, h3, h4⟩

/-- Tail norm power upper bound on the norm-power gap:
`‖a‖ ^ p - truncNormPow p hp w i a ≤ tailNormPow p hp w i a`. -/
theorem norm_rpow_sub_truncNormPow_le_tailNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (i : ℕ) (a : LorentzSeq p hp w) :
    ‖a‖ ^ p - truncNormPow p hp w i a ≤ tailNormPow p hp w i a := by
  have ⟨_, h2, h3, h4⟩ := mainlem4_chain p hp w i a
  linarith

/-- If the tail norms `tailNormPow p hp w i a` tend to `0` uniformly on `A`, then `A` is
equinormed with respect to `truncSeminorm p hp w`. -/
theorem isEquinormed_of_uniform_tailNormPow {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)}
    (htail : ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, tailNormPow p hp w i a < ε) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [Seminorm.isEquinormed_def]
  intro ε hε
  obtain ⟨N, hN⟩ := htail (ε ^ p) (Real.rpow_pos_of_pos hε p)
  refine ⟨N, fun a ha ↦ ?_⟩
  have hsub := norm_rpow_sub_truncNormPow_le_tailNormPow p hp w N a
  have hT := hN a ha N le_rfl
  have hpow : ‖a‖ ^ p ≤ (ε + truncSeminorm p hp w N a) ^ p := by
    calc
      ‖a‖ ^ p ≤ truncNormPow p hp w N a + tailNormPow p hp w N a := by linarith
      _ ≤ (truncSeminorm p hp w N a) ^ p + ε ^ p := by
          rw [truncNormPow_apply]; exact add_le_add le_rfl hT.le
      _ ≤ (truncSeminorm p hp w N a + ε) ^ p :=
          Real.add_rpow_le_rpow_add (apply_nonneg (truncSeminorm p hp w N) a) hε.le hp
      _ = (ε + truncSeminorm p hp w N a) ^ p := by rw [add_comm]
  exact (Real.rpow_le_rpow_iff (norm_nonneg a)
    (add_nonneg hε.le (apply_nonneg (truncSeminorm p hp w N) a)) hp_pos).mp hpow

end Papers.arxiv_2406_09565
