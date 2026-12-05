module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Xiao Ma, "Coding Theorems for
   Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels",
   arXiv:2402.13603 (v1), https://arxiv.org/abs/2402.13603v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13603.Defs
public import PaperLib.InformationTheory.Coding.CoveringRate
import PaperLib.InformationTheory.Coding.SpherePacking
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Preliminary BIOS, RaS/Conv-RaS Parity-Bit, and Typicality Lemmas

Formalization of the preliminary lemmas (Lemmas 1–3, Appendix Lemma 2, and Conv-RaS suffix/segment
extensions) for `arXiv:2402.13603v1`:

1. **BIOS Partial Mutual Information (Lemma 1)**: `channelMutualInfo_bernoulliPMF`,
   `IsOutputSymmetric.partialMutualInfo₁_eq`,
   `IsOutputSymmetric.infoCapacity_eq_partialMutualInfo₀_half`, `partialMutualInfo₀_zero`,
   `partialMutualInfo₀_nonneg_of_lt_one`, `hasDerivAt_partialMutualInfo₀`,
   `continuousOn_partialMutualInfo₀`, `differentiableOn_partialMutualInfo₀`,
   `partialMutualInfo₀_monotoneOn`, `partialMutualInfo₀_strictMonoOn_of_ne`,
   `partialMutualInfo₀_pos_of_mem_Ioo`, support-inclusion `[0, 1]` extensions, and
   `pmfCondEntropyBase_becZMod2_one`.
2. **RaS & Conv-RaS Parity-Bit Distribution (Lemma 2 & Segment Law)**:
   `vecMul_rasEnsemblePMF_map`, `parityBitProb_ge_of_ne_zero`,
   `partialMutualInfo₀_parityBitProb_pos`, `abs_parityBitProb_sub_half_le`,
   `rasEnsemble_parityProb_le`, `vecMul_truncConvRaSEnsemblePMF_map`, prefix/suffix Conv-RaS
   splitting, and prefix/suffix bounds.
3. **Typicality & Suffix Typicality (Lemma 3)**: `condTypicalSlice_card_le`,
   `jointTypical_compl_tendsto_zero`, `binaryEmpiricalEntropy_le_of_mem_weakTypicalSet`,
   `card_binaryEmpiricalEntropy_le`, `subblockSuffix`, `suffixTypicalList`,
   `tendsto_suffixTypicalList_compl_zero`, and `card_suffixTypicalList_prefix_fiber_le`.

## Source correspondence

From `arXiv:2402.13603v1`:
- Section IV.A: Lemma 1.
- Section IV.A & Appendix: Lemma 2 and Conv-RaS segment distribution.
- Section IV.A & Section IV.D: Lemma 3 and suffix
  typicality bounds.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2402_13603

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · exact Or.inl (ZMod.val_injective 2 (by simpa [ZMod.val_zero] using h))
  · exact Or.inr (ZMod.val_injective 2 (by simpa [ZMod.val_one] using h))

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma pmf_zmod2_ext {μ ν : PMF (ZMod 2)} (h1 : μ 1 = ν 1) : μ = ν := by
  have hsum : ∀ η : PMF (ZMod 2), η 0 + η 1 = 1 := fun η ↦ by
    simpa [tsum_fintype, sum_zmod2] using η.tsum_coe
  have h01 : ν 1 + μ 0 = ν 1 + ν 0 := by
    calc ν 1 + μ 0 = μ 0 + μ 1 := by rw [add_comm, h1]
      _ = ν 0 + ν 1 := (hsum μ).trans (hsum ν).symm
      _ = ν 1 + ν 0 := add_comm _ _
  have h0 : μ 0 = ν 0 := (ENNReal.add_right_inj (ν.apply_ne_top 1)).mp h01
  ext x; rcases zmod2_eq_zero_or_one x with rfl | rfl <;> assumption

private lemma bernoulliPMF_congr {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : p = q) :
    bernoulliPMF p hp0 hp1 = bernoulliPMF q hq0 hq1 := by subst h; rfl

/-! ### Part 1: BIOS Partial Mutual Information -/

section PartialMutualInfo

variable {Y : Type*} [Fintype Y]

/-- Mutual information of a binary-input channel under a `bernoulliPMF p` input decomposes into
`(1 - p) * I_0(p) + p * I_1(p)`. -/
theorem channelMutualInfo_bernoulliPMF (W : DiscreteChannel (ZMod 2) Y) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelMutualInfo (bernoulliPMF p hp0 hp1) W =
      (1 - p) * partialMutualInfo₀ W p + p * partialMutualInfo₁ W p := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hout : ∀ y : Y, (channelOutputPMF (bernoulliPMF p hp0 hp1) W y).toReal =
      (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, sum_zmod2, toReal_bernoulliPMF_apply,
      toReal_bernoulliPMF_apply]; simp [h10]
  rw [channelMutualInfo_eq_sum, sum_zmod2]; simp_rw [toReal_bernoulliPMF_apply, hout]
  simp only [ite_true, h10, ite_false, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, partialMutualInfo₀_def, partialMutualInfo₁_def]

/-- Symmetry relation `I_1(p) = I_0(1 - p)` for a BIOS channel. -/
theorem IsOutputSymmetric.partialMutualInfo₁_eq {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y}
    (hW : IsOutputSymmetric W π) (p : ℝ) :
    partialMutualInfo₁ W p = partialMutualInfo₀ W (1 - p) := by
  rw [partialMutualInfo₁_def, partialMutualInfo₀_def]
  refine Fintype.sum_bijective π hW.bijective _ _ fun y ↦ ?_
  rw [hW.apply_one y, hW.apply_zero y]; ring_nf

/-- At `p = 1 / 2`, `I_1(1 / 2) = I_0(1 / 2)` for any BIOS channel. -/
theorem IsOutputSymmetric.partialMutualInfo₁_half_eq {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y}
    (hW : IsOutputSymmetric W π) :
    partialMutualInfo₁ W (1 / 2) = partialMutualInfo₀ W (1 / 2) := by
  rw [IsOutputSymmetric.partialMutualInfo₁_eq hW]; norm_num

/-- Capacity of a BIOS channel equals `I_0(1 / 2)`. -/
theorem IsOutputSymmetric.infoCapacity_eq_partialMutualInfo₀_half
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π) :
    infoCapacity W = partialMutualInfo₀ W (1 / 2) := by
  rw [hW.infoCapacity_eq_channelMutualInfo_uniformFintype, ← bernoulliPMF_half,
    channelMutualInfo_bernoulliPMF, IsOutputSymmetric.partialMutualInfo₁_half_eq hW]; ring

/-- Capacity of a BIOS channel equals `I_1(1 / 2)`. -/
theorem IsOutputSymmetric.infoCapacity_eq_partialMutualInfo₁_half
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π) :
    infoCapacity W = partialMutualInfo₁ W (1 / 2) :=
  (IsOutputSymmetric.infoCapacity_eq_partialMutualInfo₀_half hW).trans
    (IsOutputSymmetric.partialMutualInfo₁_half_eq hW).symm

/-- At `p = 0`, partial mutual information vanishes: `I_0(0) = 0`. -/
@[simp] theorem partialMutualInfo₀_zero (W : DiscreteChannel (ZMod 2) Y) :
    partialMutualInfo₀ W 0 = 0 := by
  rw [partialMutualInfo₀_def]
  exact Finset.sum_eq_zero fun y _ ↦ by by_cases hy : (W 0 y).toReal = 0 <;> simp [hy, div_self]

/-- Nonnegativity of `I_0(p)` for `p ∈ [0, 1)`. -/
theorem partialMutualInfo₀_nonneg_of_lt_one (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 ≤ partialMutualInfo₀ W p := by
  have hkl : partialMutualInfo₀ W p = discreteKLDiv (fun y ↦ (W 0 y).toReal)
      (fun y ↦ (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) / Real.log 2 := by
    rw [partialMutualInfo₀_def, discreteKLDiv_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [Real.logb]; ring
  rw [hkl]
  refine div_nonneg (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hp1.le) ENNReal.toReal_nonneg)
      (mul_nonneg hp0 ENNReal.toReal_nonneg))
    (W 0).sum_toReal_eq_one ?_ ?_) (Real.log_pos (by norm_num)).le
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, (W 0).sum_toReal_eq_one,
      (W 1).sum_toReal_eq_one]; ring
  · intro y hy
    have hmul0 : (1 - p) * (W 0 y).toReal = 0 := by
      nlinarith [ENNReal.toReal_nonneg (a := W 0 y), ENNReal.toReal_nonneg (a := W 1 y)]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_pos.mpr hp1).ne'

private lemma hasDerivAt_partialMutualInfo₀_of_denom_ne
    (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hd : ∀ y : Y, (W 0 y).toReal ≠ 0 → (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal ≠ 0) :
    HasDerivAt (partialMutualInfo₀ W)
      (∑ y : Y, (W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
        (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2)) p := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hterm : ∀ y ∈ (Finset.univ : Finset Y),
      HasDerivAt (fun t : ℝ ↦ (W 0 y).toReal * Real.logb 2 ((W 0 y).toReal /
        ((1 - t) * (W 0 y).toReal + t * (W 1 y).toReal)))
        ((W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
          (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2)) p := by
    intro y _; by_cases ha : (W 0 y).toReal = 0
    · simp only [ha, zero_mul, zero_div]; exact hasDerivAt_const p (0 : ℝ)
    · set a := (W 0 y).toReal; set b := (W 1 y).toReal; have hden := hd y ha
      have hden_d : HasDerivAt (fun t : ℝ ↦ (1 - t) * a + t * b) (b - a) p := by
        convert (((hasDerivAt_id p).const_sub (1 : ℝ)).mul_const a).add
          ((hasDerivAt_id p).mul_const b) using 1 <;> [ext t; ring]
        simp [sub_eq_add_neg]
      have hlogb := ((((hasDerivAt_const p a).div hden_d hden).log
        (div_ne_zero ha hden)).div_const (Real.log 2)).const_mul a
      convert hlogb using 1
      · ext t; simp [Real.logb, Pi.div_apply]
      · simp only [Pi.div_apply]; field_simp [ha, hden, hlog2]; ring
  convert HasDerivAt.sum hterm using 1; ext t; rw [partialMutualInfo₀_def, Finset.sum_apply]

/-- Exact derivative of `partialMutualInfo₀ W` for any `p ∈ [0, 1)`. -/
theorem hasDerivAt_partialMutualInfo₀ (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasDerivAt (partialMutualInfo₀ W)
      (∑ y : Y, (W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
        (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2)) p :=
  hasDerivAt_partialMutualInfo₀_of_denom_ne W fun _ ha ↦
    (add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hp1) (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)))
      (mul_nonneg hp0 ENNReal.toReal_nonneg)).ne'

/-- `partialMutualInfo₀ W` is differentiable on `[0, 1)`. -/
theorem differentiableOn_partialMutualInfo₀ (W : DiscreteChannel (ZMod 2) Y) :
    DifferentiableOn ℝ (partialMutualInfo₀ W) (Set.Ico 0 1) := fun _ hp ↦
  (hasDerivAt_partialMutualInfo₀ W hp.1 hp.2).differentiableAt.differentiableWithinAt

/-- `partialMutualInfo₀ W` is continuous on `[0, 1)`. -/
theorem continuousOn_partialMutualInfo₀ (W : DiscreteChannel (ZMod 2) Y) :
    ContinuousOn (partialMutualInfo₀ W) (Set.Ico 0 1) :=
  (differentiableOn_partialMutualInfo₀ W).continuousOn

private lemma partialMutualInfo₀_deriv_rewrite (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hd : ∀ y : Y, (W 0 y).toReal ≠ 0 → 0 < (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) :
    (∑ y : Y, (W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
        (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2)) * Real.log 2 =
      (∑ y ∈ Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal = 0), (W 1 y).toReal) +
        ∑ y ∈ Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal ≠ 0),
          p * ((W 0 y).toReal - (W 1 y).toReal) ^ 2 /
            ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let S₀ := Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal ≠ 0)
  let Z₀ := Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal = 0)
  rw [Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Y ↦ (W 0 y).toReal = 0),
    show Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal = 0) = Z₀ from rfl,
    Finset.sum_eq_zero fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2], zero_add,
    show Finset.univ.filter (fun y : Y ↦ ¬ (W 0 y).toReal = 0) = S₀ from rfl]
  have hne : ∑ y ∈ S₀, (W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
      (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2) * Real.log 2 =
      ∑ y ∈ S₀, (((W 0 y).toReal - (W 1 y).toReal) + p * ((W 0 y).toReal - (W 1 y).toReal) ^ 2 /
        ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)) :=
    Finset.sum_congr rfl fun y hy ↦ by
      set a := (W 0 y).toReal; set b := (W 1 y).toReal; set d := (1 - p) * a + p * b
      have hd0 : d ≠ 0 := (hd y (Finset.mem_filter.mp hy).2).ne'
      rw [show a * (a - b) / (d * Real.log 2) * Real.log 2 = a * (a - b) / d by
            rw [← div_div, div_mul_cancel₀ _ hlog2],
          div_eq_iff hd0, add_mul, div_mul_cancel₀ _ hd0]; dsimp [d]; ring
  have ha_sum : ∑ y ∈ S₀, (W 0 y).toReal = 1 := by
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Y ↦ (W 0 y).toReal ≠ 0) (fun y ↦ (W 0 y).toReal)
    rw [Finset.sum_eq_zero fun y hy ↦ not_not.mp (Finset.mem_filter.mp hy).2, add_zero] at hpart
    exact hpart.trans (W 0).sum_toReal_eq_one
  have hb_sum : (∑ y ∈ Z₀, (W 1 y).toReal) + (∑ y ∈ S₀, (W 1 y).toReal) = 1 := by
    simpa [Z₀, S₀, add_comm] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Y ↦ (W 0 y).toReal ≠ 0) (fun y ↦ (W 1 y).toReal)).trans (W 1).sum_toReal_eq_one
  rw [hne, Finset.sum_add_distrib, Finset.sum_sub_distrib]; linarith

private lemma partialMutualInfo₀_deriv_nonneg (W : DiscreteChannel (ZMod 2) Y) {p : ℝ}
    (hp0 : 0 ≤ p)
    (hd : ∀ y : Y, (W 0 y).toReal ≠ 0 → 0 < (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) :
    0 ≤ ∑ y : Y, (W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
      (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2) := by
  have hrhs : 0 ≤ (∑ y ∈ Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal = 0), (W 1 y).toReal) +
      ∑ y ∈ Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal ≠ 0),
        p * ((W 0 y).toReal - (W 1 y).toReal) ^ 2 /
          ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.sum_nonneg fun y hy ↦
      div_nonneg (mul_nonneg hp0 (sq_nonneg _)) (hd y (Finset.mem_filter.mp hy).2).le)
  rw [← partialMutualInfo₀_deriv_rewrite W hd] at hrhs
  exact nonneg_of_mul_nonneg_left hrhs (Real.log_pos (by norm_num))

private lemma partialMutualInfo₀_deriv_pos (W : DiscreteChannel (ZMod 2) Y)
    (hW : W 0 ≠ W 1) {p : ℝ} (hp0 : 0 < p)
    (hd : ∀ y : Y, (W 0 y).toReal ≠ 0 → 0 < (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) :
    0 < ∑ y : Y, (W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
      (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, W 0 y₀ ≠ W 1 y₀ := by
    by_contra hall; push Not at hall; exact hW (PMF.ext hall)
  have hy₀_r : (W 0 y₀).toReal ≠ (W 1 y₀).toReal := fun h ↦
    hy₀ ((ENNReal.toReal_eq_toReal_iff' ((W 0).apply_ne_top y₀) ((W 1).apply_ne_top y₀)).mp h)
  have hs_nn : ∀ y ∈ Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal ≠ 0),
      0 ≤ p * ((W 0 y).toReal - (W 1 y).toReal) ^ 2 /
        ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) := fun y hy ↦
    div_nonneg (mul_nonneg hp0.le (sq_nonneg _)) (hd y (Finset.mem_filter.mp hy).2).le
  have hpos : 0 <
      (∑ y ∈ Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal = 0), (W 1 y).toReal) +
        ∑ y ∈ Finset.univ.filter (fun y : Y ↦ (W 0 y).toReal ≠ 0),
          p * ((W 0 y).toReal - (W 1 y).toReal) ^ 2 /
            ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) := by
    by_cases hy₀0 : (W 0 y₀).toReal = 0
    · exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le
        (lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ hy₀_r (hy₀0.trans h))
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀0⟩))) (Finset.sum_nonneg hs_nn)
    · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (lt_of_lt_of_le (div_pos (mul_pos hp0 (sq_pos_of_ne_zero (sub_ne_zero.mpr hy₀_r)))
          (hd y₀ hy₀0)) (Finset.single_le_sum hs_nn
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀0⟩)))
  rw [← partialMutualInfo₀_deriv_rewrite W hd] at hpos
  exact pos_of_mul_pos_left hpos (Real.log_pos (by norm_num)).le

/-- `partialMutualInfo₀ W` is monotone increasing on `[0, 1)`. -/
theorem partialMutualInfo₀_monotoneOn (W : DiscreteChannel (ZMod 2) Y) :
    MonotoneOn (partialMutualInfo₀ W) (Set.Ico 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (continuousOn_partialMutualInfo₀ W)
    ((differentiableOn_partialMutualInfo₀ W).mono interior_subset) fun p hp ↦ ?_
  rw [interior_Ico] at hp; rw [(hasDerivAt_partialMutualInfo₀ W hp.1.le hp.2).deriv]
  exact partialMutualInfo₀_deriv_nonneg W hp.1.le fun _ hy ↦ add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr hp.2) (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy)))
    (mul_nonneg hp.1.le ENNReal.toReal_nonneg)

/-- When `W 0 ≠ W 1`, `partialMutualInfo₀ W` is strictly increasing on `[0, 1)`. -/
theorem partialMutualInfo₀_strictMonoOn_of_ne (W : DiscreteChannel (ZMod 2) Y) (hW : W 0 ≠ W 1) :
    StrictMonoOn (partialMutualInfo₀ W) (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (continuousOn_partialMutualInfo₀ W)
    fun p hp ↦ ?_
  rw [interior_Ico] at hp; rw [(hasDerivAt_partialMutualInfo₀ W hp.1.le hp.2).deriv]
  exact partialMutualInfo₀_deriv_pos W hW hp.1 fun _ hy ↦ add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr hp.2) (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy)))
    (mul_nonneg hp.1.le ENNReal.toReal_nonneg)

/-- When `W 0 ≠ W 1`, `0 < I_0(p)` for all `p ∈ (0, 1)`. -/
theorem partialMutualInfo₀_pos_of_mem_Ioo (W : DiscreteChannel (ZMod 2) Y) (hW : W 0 ≠ W 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : 0 < partialMutualInfo₀ W p := by
  have h0 := partialMutualInfo₀_strictMonoOn_of_ne W hW ⟨le_rfl, zero_lt_one⟩ ⟨hp.1.le, hp.2⟩ hp.1
  rwa [partialMutualInfo₀_zero] at h0

omit [Fintype Y] in
private lemma support_denom_pos (W : DiscreteChannel (ZMod 2) Y)
    (hsupp : ∀ y : Y, W 0 y ≠ 0 → W 1 y ≠ 0) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {y : Y}
    (hy : (W 0 y).toReal ≠ 0) : 0 < (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal := by
  have ha : 0 < (W 0 y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy)
  have hb : 0 < (W 1 y).toReal :=
    ENNReal.toReal_pos (hsupp y fun h0 ↦ hy (by simp [h0])) ((W 1).apply_ne_top y)
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hp1) ha) (mul_nonneg hp.1 hb.le)

/-- Support-inclusion extension: two-sided derivative on `[0, 1]`. -/
theorem hasDerivAt_partialMutualInfo₀_of_support (W : DiscreteChannel (ZMod 2) Y)
    (hsupp : ∀ y : Y, W 0 y ≠ 0 → W 1 y ≠ 0) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    HasDerivAt (partialMutualInfo₀ W)
      (∑ y : Y, (W 0 y).toReal * ((W 0 y).toReal - (W 1 y).toReal) /
        (((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal) * Real.log 2)) p :=
  hasDerivAt_partialMutualInfo₀_of_denom_ne W fun _ hy ↦ (support_denom_pos W hsupp hp hy).ne'

/-- Under `∀ y, W 0 y ≠ 0 → W 1 y ≠ 0`, `partialMutualInfo₀ W` is differentiable on `[0, 1]`. -/
theorem differentiableOn_partialMutualInfo₀_of_support (W : DiscreteChannel (ZMod 2) Y)
    (hsupp : ∀ y : Y, W 0 y ≠ 0 → W 1 y ≠ 0) :
    DifferentiableOn ℝ (partialMutualInfo₀ W) (Set.Icc 0 1) := fun _ hp ↦
  (hasDerivAt_partialMutualInfo₀_of_support W hsupp hp).differentiableAt.differentiableWithinAt

/-- Under `∀ y, W 0 y ≠ 0 → W 1 y ≠ 0`, `partialMutualInfo₀ W` is continuous on `[0, 1]`. -/
theorem continuousOn_partialMutualInfo₀_of_support (W : DiscreteChannel (ZMod 2) Y)
    (hsupp : ∀ y : Y, W 0 y ≠ 0 → W 1 y ≠ 0) :
    ContinuousOn (partialMutualInfo₀ W) (Set.Icc 0 1) :=
  (differentiableOn_partialMutualInfo₀_of_support W hsupp).continuousOn

/-- Under `∀ y, W 0 y ≠ 0 → W 1 y ≠ 0`, `partialMutualInfo₀ W` is monotone on `[0, 1]`. -/
theorem partialMutualInfo₀_monotoneOn_of_support (W : DiscreteChannel (ZMod 2) Y)
    (hsupp : ∀ y : Y, W 0 y ≠ 0 → W 1 y ≠ 0) :
    MonotoneOn (partialMutualInfo₀ W) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuousOn_partialMutualInfo₀_of_support W hsupp)
    ((differentiableOn_partialMutualInfo₀_of_support W hsupp).mono interior_subset) fun p hp ↦ ?_
  rw [interior_Icc] at hp; have hp_icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  rw [(hasDerivAt_partialMutualInfo₀_of_support W hsupp hp_icc).deriv]
  exact partialMutualInfo₀_deriv_nonneg W hp.1.le fun _ hy ↦ support_denom_pos W hsupp hp_icc hy

/-- Under `∀ y, W 0 y ≠ 0 → W 1 y ≠ 0` and `W 0 ≠ W 1`, `partialMutualInfo₀ W` is strictly
increasing on `[0, 1]`. -/
theorem partialMutualInfo₀_strictMonoOn_of_support (W : DiscreteChannel (ZMod 2) Y)
    (hsupp : ∀ y : Y, W 0 y ≠ 0 → W 1 y ≠ 0) (hW : W 0 ≠ W 1) :
    StrictMonoOn (partialMutualInfo₀ W) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuousOn_partialMutualInfo₀_of_support W hsupp) fun p hp ↦ ?_
  rw [interior_Icc] at hp; have hp_icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  rw [(hasDerivAt_partialMutualInfo₀_of_support W hsupp hp_icc).deriv]
  exact partialMutualInfo₀_deriv_pos W hW hp.1 fun _ hy ↦ support_denom_pos W hsupp hp_icc hy

/-- Totally erased channel bridge (`BEC(1)`): `H_2(U | V) = H_2(U)`. -/
theorem pmfCondEntropyBase_becZMod2_one (pU : PMF (ZMod 2)) :
    pmfCondEntropyBase 2 (channelJointPMF pU (becZMod2 1 zero_le_one le_rfl)) =
      pmfEntropyBase 2 pU := by
  have hconst : becZMod2 1 zero_le_one le_rfl = fun _ ↦ PMF.pure (none : Option (ZMod 2)) := by
    ext x o; cases o <;> simp [becZMod2_apply]
  rw [hconst, pmfCondEntropyBase_channelJointPMF_const]

end PartialMutualInfo

/-! ### Part 2: RaS & Conv-RaS Parity-Bit Distributions -/

section ParityBitDistribution

private lemma uniformFintype_pi_eq {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    [Nonempty α] :
    PMF.uniformFintype (I → α) = PMF.pi (fun _ : I ↦ PMF.uniformFintype α) := by
  ext f; simp [PMF.uniformFintype_apply, PMF.pi_apply, ENNReal.inv_pow]

private lemma uniformFintype_map_equiv {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (PMF.uniformFintype A).map e = PMF.uniformFintype B := by
  classical
  ext b; rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (by rw [h, e.symm_apply_apply])]

private lemma pi_map_fiber_equiv {I D α : Type*} [Fintype I] [Fintype D] [Finite α]
    {Fiber : I → Type*} [∀ i, Fintype (Fiber i)] {β : I → Type*}
    (e : (Σ i : I, Fiber i) ≃ D) (q : D → PMF α) (ψ : ∀ i : I, (Fiber i → α) → β i) :
    (PMF.pi q).map (fun f i ↦ ψ i (fun s ↦ f (e ⟨i, s⟩))) =
      PMF.pi (fun i ↦ (PMF.pi (fun s : Fiber i ↦ q (e ⟨i, s⟩))).map (ψ i)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext g; rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  let E : (∀ i : I, Fiber i → α) ≃ (D → α) :=
    { toFun := fun h d ↦ h (e.symm d).1 (e.symm d).2
      invFun := fun f i s ↦ f (e ⟨i, s⟩)
      left_inv := fun h ↦ funext fun i ↦ funext fun s ↦
        congrArg (fun p : Σ i, Fiber i ↦ h p.1 p.2) (e.symm_apply_apply ⟨i, s⟩)
      right_inv := fun f ↦ funext fun d ↦ congrArg f (e.apply_symm_apply d) }
  rw [← E.sum_comp]
  trans ∑ h : (∀ i : I, Fiber i → α),
      ∏ i : I, (if g i = ψ i (h i) then ∏ s : Fiber i, q (e ⟨i, s⟩) (h i s) else 0)
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hE : ∀ i, (fun s ↦ E h (e ⟨i, s⟩)) = h i := fun i ↦ congrFun (E.left_inv h) i
    simp_rw [hE]; by_cases hg : g = fun i ↦ ψ i (h i)
    · simp only [hg, ite_true, PMF.pi_apply, ← e.prod_comp, Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun s _ ↦
        congrArg (fun p : Σ i, Fiber i ↦ q (e ⟨i, s⟩) (h p.1 p.2))
          (e.symm_apply_apply ⟨i, s⟩)
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
      simp only [hg, ite_false]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  · rw [← Fintype.prod_sum (fun i hi ↦
        if g i = ψ i hi then ∏ s : Fiber i, q (e ⟨i, s⟩) (hi s) else 0)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun hi _ ↦ by
      by_cases h' : g i = ψ i hi <;> simp [h', PMF.pi_apply]

private lemma hammingNorm_fin_le {k : ℕ} (v : Fin k → ZMod 2) : hammingNorm v ≤ k := by
  simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := v)

private lemma hammingNorm_div_le_one {k : ℕ} (v : Fin k → ZMod 2) :
    (hammingNorm v : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast (hammingNorm_fin_le v).trans (Nat.le_add_right k 1))
    (by positivity)

private lemma uniform_lowWeightCols_dotProduct_map {k : ℕ} (v : Fin k → ZMod 2) :
    (PMF.uniformFintype (lowWeightCols k)).map (fun col ↦ v ⬝ᵥ col.1) =
      bernoulliPMF ((hammingNorm v : ℝ) / ((k : ℝ) + 1)) (by positivity)
        (hammingNorm_div_le_one v) := by
  classical
  apply pmf_zmod2_ext; have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [PMF.map_apply, tsum_fintype, bernoulliPMF_apply]
  simp only [PMF.uniformFintype_apply, Fintype.card_coe, card_lowWeightCols, h10, ite_false]
  rw [← (lowWeightColsEquiv k).sum_comp, Fintype.sum_option]
  simp_rw [lowWeightColsEquiv_none, dotProduct_zero, lowWeightColsEquiv_some, dotProduct_single,
    mul_one]
  simp only [h10, ite_false, zero_add]
  have hsum1 : (∑ i : Fin k, if (1 : ZMod 2) = v i then ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      (hammingNorm v : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1; exact_mod_cast congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h])
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [hsum1, Nat.cast_add, Nat.cast_one, ← ENNReal.ofReal_natCast,
    show ((k : ℝ≥0∞) + 1) = ENNReal.ofReal ((k : ℝ) + 1) by
      rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, ← ENNReal.ofReal_natCast,
        Nat.cast_add, Nat.cast_one],
    ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hk_pos]

private lemma bernoulli_xor_bounds {t : ℕ} (p : Fin t → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ (1 - ∏ i : Fin t, (1 - 2 * p i)) / 2 ∧
      (1 - ∏ i : Fin t, (1 - 2 * p i)) / 2 ≤ 1 := by
  have habs : |∏ i : Fin t, (1 - 2 * p i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      abs_le.mpr ⟨by linarith [hp1 i], by linarith [hp0 i]⟩
  rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩

private lemma parityBitProb_le_one_of_le {k t : ℕ} (w : Fin t → ℕ) (hw : ∀ i, w i ≤ k) :
    parityBitProb k w ≤ 1 := by
  rw [parityBitProb_def]
  have h := (bernoulli_xor_bounds (fun i ↦ (w i : ℝ) / ((k : ℝ) + 1)) (fun _ ↦ by positivity)
    fun i ↦ div_le_one_of_le₀ (by exact_mod_cast (hw i).trans (Nat.le_add_right k 1))
      (by positivity)).2
  convert h using 4; ring

private lemma pi_bernoulliPMF_sum_map {t : ℕ} (p : Fin t → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) :
    (PMF.pi (fun i : Fin t ↦ bernoulliPMF (p i) (hp0 i) (hp1 i))).map
        (fun f ↦ ∑ i : Fin t, f i) =
      bernoulliPMF ((1 - ∏ i : Fin t, (1 - 2 * p i)) / 2)
        (bernoulli_xor_bounds p hp0 hp1).1 (bernoulli_xor_bounds p hp0 hp1).2 := by
  classical
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  induction t with
  | zero =>
    apply pmf_zmod2_ext; rw [PMF.map_apply, tsum_fintype, bernoulliPMF_apply]; simp [h10]
  | succ t ih =>
    apply pmf_zmod2_ext; let p' : Fin t → ℝ := fun j ↦ p j.succ
    have hih := ih p' (fun j ↦ hp0 j.succ) (fun j ↦ hp1 j.succ)
    set q := (1 - ∏ j : Fin t, (1 - 2 * p' j)) / 2
    have hq0 := (bernoulli_xor_bounds p' (fun j ↦ hp0 j.succ) (fun j ↦ hp1 j.succ)).1
    have hq1 := (bernoulli_xor_bounds p' (fun j ↦ hp0 j.succ) (fun j ↦ hp1 j.succ)).2
    rw [PMF.map_apply, tsum_fintype, bernoulliPMF_apply]
    let ec := Fin.consEquiv (fun _ : Fin (t + 1) ↦ ZMod 2)
    rw [← ec.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ a : ZMod 2, (∑ g : Fin t → ZMod 2,
          if (1 : ZMod 2) = ∑ i : Fin (t + 1), ec (a, g) i then
            PMF.pi (fun i ↦ bernoulliPMF (p i) (hp0 i) (hp1 i)) (ec (a, g)) else 0) =
        bernoulliPMF (p 0) (hp0 0) (hp1 0) a * bernoulliPMF q hq0 hq1 (1 + a) := fun a ↦ by
      have hx := congrArg (fun μ : PMF (ZMod 2) ↦ μ (1 + a)) hih
      rw [PMF.map_apply, tsum_fintype] at hx
      rw [← hx, Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hpi : PMF.pi (fun i ↦ bernoulliPMF (p i) (hp0 i) (hp1 i)) (ec (a, g)) =
          bernoulliPMF (p 0) (hp0 0) (hp1 0) a *
            PMF.pi (fun j : Fin t ↦ bernoulliPMF (p' j) (hp0 j.succ) (hp1 j.succ)) g := by
        rw [PMF.pi_apply, Fin.prod_univ_succ, PMF.pi_apply]; rfl
      have hc : ((1 : ZMod 2) = ∑ i : Fin (t + 1), ec (a, g) i) ↔
          (1 + a = ∑ j : Fin t, g j) := by
        rw [Fin.sum_univ_succ (ec (a, g))]
        exact (by decide : ∀ x y : ZMod 2, ((1 : ZMod 2) = x + y) ↔ (1 + x = y)) a _
      by_cases h : 1 + a = ∑ j : Fin t, g j <;> simp [hc, h, hpi]
    trans ∑ a : ZMod 2, bernoulliPMF (p 0) (hp0 0) (hp1 0) a * bernoulliPMF q hq0 hq1 (1 + a)
    · exact Finset.sum_congr rfl fun a _ ↦ by convert hstep a
    · rw [sum_zmod2]; simp_rw [bernoulliPMF_apply]
      have hprod_succ : (1 - ∏ i : Fin (t + 1), (1 - 2 * p i)) / 2 =
          (1 - p 0) * q + p 0 * (1 - q) := by
        rw [Fin.prod_univ_succ]
        have hq : ∏ j : Fin t, (1 - 2 * p' j) = 1 - 2 * q := by dsimp [q]; ring
        change (1 - (1 - 2 * p 0) * ∏ j : Fin t, (1 - 2 * p' j)) / 2 = _; rw [hq]; ring
      simp only [ite_true, add_zero, h10, ite_false, h11]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (hp1 0)), ← ENNReal.ofReal_mul (hp0 0),
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (hp1 0)) hq0)
          (mul_nonneg (hp0 0) (sub_nonneg.mpr hq1))]
      congr 1; exact hprod_succ.symm

private lemma pi_map_eval {I A B : Type*} [Fintype I] [Finite A] [Finite B]
    (q : I → PMF A) (f : I → A → B) :
    (PMF.pi q).map (fun x i ↦ f i (x i)) = PMF.pi (fun i ↦ (q i).map (f i)) := by
  classical
  have : Fintype A := Fintype.ofFinite A; have : Fintype B := Fintype.ofFinite B
  ext g; rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  simp_rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  rw [Fintype.prod_sum (fun i a ↦ if g i = f i a then q i a else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hg : g = fun i ↦ f i (x i)
  · simp [hg]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
    simp only [hg, ite_false]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

private lemma pi_uniform_lowWeightCols_dotSum_map {t k : ℕ} (v : Fin t → Fin k → ZMod 2) :
    (PMF.pi (fun _ : Fin t ↦ PMF.uniformFintype (lowWeightCols k))).map
        (fun cols ↦ ∑ i : Fin t, v i ⬝ᵥ (cols i).1) =
      bernoulliPMF (parityBitProb k (fun i ↦ hammingNorm (v i)))
        (parityBitProb_nonneg _ fun i ↦ hammingNorm_fin_le (v i))
        (parityBitProb_le_one_of_le _ fun i ↦ hammingNorm_fin_le (v i)) := by
  have hcomp : (fun cols : Fin t → lowWeightCols k ↦ ∑ i : Fin t, v i ⬝ᵥ (cols i).1) =
      (fun f : Fin t → ZMod 2 ↦ ∑ i : Fin t, f i) ∘
        (fun cols (i : Fin t) ↦ v i ⬝ᵥ (cols i).1) := rfl
  rw [hcomp, ← PMF.map_comp, pi_map_eval (fun _ : Fin t ↦ PMF.uniformFintype (lowWeightCols k))
    (fun i c ↦ v i ⬝ᵥ c.1)]
  simp_rw [uniform_lowWeightCols_dotProduct_map]
  refine (pi_bernoulliPMF_sum_map (fun i : Fin t ↦ (hammingNorm (v i) : ℝ) / ((k : ℝ) + 1))
    (fun _ ↦ by positivity) (fun i ↦ hammingNorm_div_le_one (v i))).trans
    (bernoulliPMF_congr _ _ _ _ ?_)
  rw [parityBitProb_def]; congr 2; exact Finset.prod_congr rfl fun i _ ↦ by ring

private lemma pi_uniform_lowWeightCols_linear_map {I D : Type*} [Fintype I] [Fintype D]
    [DecidableEq D] {L : I → ℕ} {k : ℕ}
    (e : (Σ col : I, Fin (L col)) ≃ D) (v : ∀ col : I, Fin (L col) → Fin k → ZMod 2) :
    (PMF.uniformFintype (D → lowWeightCols k)).map
        (fun f col ↦ ∑ i : Fin (L col), v col i ⬝ᵥ (f (e ⟨col, i⟩)).1) =
      PMF.pi (fun col : I ↦
        bernoulliPMF (parityBitProb k (fun i ↦ hammingNorm (v col i)))
          (parityBitProb_nonneg _ fun i ↦ hammingNorm_fin_le (v col i))
          (parityBitProb_le_one_of_le _ fun i ↦ hammingNorm_fin_le (v col i))) := by
  rw [uniformFintype_pi_eq,
    pi_map_fiber_equiv e (fun _ : D ↦ PMF.uniformFintype (lowWeightCols k))
      (fun col g ↦ ∑ i : Fin (L col), v col i ⬝ᵥ (g i).1)]
  exact congrArg PMF.pi (funext fun col ↦
    (pi_uniform_lowWeightCols_dotSum_map (v col)).trans (bernoulliPMF_congr _ _ _ _ rfl))

private def rasColEquiv (k r m : ℕ) :
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) // IsRaSBlockMatrix k r m G} ≃
      ((Fin (m + 1) × Fin (m + 1) × Fin r) → lowWeightCols k) where
  toFun G := fun ⟨i, j, c⟩ ↦ ⟨fun a ↦ rasBlock G.1 i j a c, (isRaSBlockMatrix_iff.mp G.2) i j c⟩
  invFun f := ⟨fromRaSBlocks fun i j ↦ Matrix.of fun a c ↦ (f (i, j, c)).1 a,
    isRaSBlockMatrix_iff.mpr fun i j c ↦ by rw [rasBlock_fromRaSBlocks]; exact (f (i, j, c)).2⟩
  left_inv G := Subtype.ext ((congrArg fromRaSBlocks (funext fun i ↦ funext fun j ↦
    Matrix.ext fun a c ↦ rfl)).trans (fromRaSBlocks_rasBlock G.1))
  right_inv f := funext fun ⟨i, j, c⟩ ↦ Subtype.ext (funext fun a ↦ by
    change rasBlock (fromRaSBlocks fun i j ↦ Matrix.of fun a c ↦ (f (i, j, c)).1 a) i j a c = _
    rw [rasBlock_fromRaSBlocks]; rfl)

/-- Block RaS parity-bit distribution: pushing `rasEnsemblePMF k r m` forward by
`G ↦ u ᵥ* G.1` produces an i.i.d. Bernoulli sequence with parameter
`parityBitProb k (weightProfile u)`. -/
theorem vecMul_rasEnsemblePMF_map {k r m : ℕ} (hk : 0 < k)
    (u : Fin ((m + 1) * k) → ZMod 2) :
    (rasEnsemblePMF k r m).map (fun G ↦ u ᵥ* G.1) =
      PMF.pi (fun _ : Fin ((m + 1) * r) ↦
        bernoulliPMF (parityBitProb k (weightProfile u))
          (parityBitProb_nonneg _ (weightProfile_le u))
          (parityBitProb_lt_one hk _ (weightProfile_le u)).le) := by
  let e : (Σ _ : Fin ((m + 1) * r), Fin (m + 1)) ≃ Fin (m + 1) × Fin (m + 1) × Fin r :=
    { toFun := fun ⟨col, i⟩ ↦ let jc := finProdFinEquiv.symm col; (i, jc.1, jc.2)
      invFun := fun ⟨i, j, c⟩ ↦ ⟨finProdFinEquiv (j, c), i⟩
      left_inv := fun ⟨col, i⟩ ↦ Sigma.ext (finProdFinEquiv.apply_symm_apply col) HEq.rfl
      right_inv := fun ⟨i, j, c⟩ ↦ by simp }
  have hcomp : (fun G : {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
        IsRaSBlockMatrix k r m G} ↦ u ᵥ* G.1) =
      (fun f col ↦ ∑ i : Fin (m + 1), subblockSplit u i ⬝ᵥ (f (e ⟨col, i⟩)).1) ∘
        (rasColEquiv k r m) := by
    funext G col
    have hsplit : (u ᵥ* G.1) col =
        subblockSplit (u ᵥ* G.1) (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2 := by
      rw [subblockSplit_apply, finProdFinEquiv.apply_symm_apply]
    rw [hsplit, subblockSplit_vecMul, Finset.sum_apply]; rfl
  rw [hcomp, ← PMF.map_comp, rasEnsemblePMF_def, uniformFintype_map_equiv (rasColEquiv k r m)]
  refine (pi_uniform_lowWeightCols_linear_map e (fun _ ↦ subblockSplit u)).trans
    (congrArg PMF.pi (funext fun _ ↦ bernoulliPMF_congr _ _ _ _ ?_))
  congr 1; funext i; exact (weightProfile_apply u i).symm

private lemma abs_one_sub_two_mul_div_le {k w : ℕ} (hk : 0 < k) (hw0 : w ≠ 0) (hwk : w ≤ k) :
    |1 - 2 * (w : ℝ) / ((k : ℝ) + 1)| ≤ ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw0
  have hw_le : (w : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hwk
  rw [abs_le]
  have h1 : -(((k : ℝ) - 1) / ((k : ℝ) + 1)) = 1 - 2 * (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp; ring
  have h2 : ((k : ℝ) - 1) / ((k : ℝ) + 1) = 1 - 2 / ((k : ℝ) + 1) := by field_simp; ring
  have hlo : 1 - 2 * (k : ℝ) / ((k : ℝ) + 1) ≤ 1 - 2 * (w : ℝ) / ((k : ℝ) + 1) := by gcongr
  have hhi : 1 - 2 * (w : ℝ) / ((k : ℝ) + 1) ≤ 1 - 2 / ((k : ℝ) + 1) := by
    have : 2 / ((k : ℝ) + 1) ≤ 2 * (w : ℝ) / ((k : ℝ) + 1) := by gcongr; linarith
    linarith
  exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩

/-- General bias bound `|parityBitProb k w - 1 / 2| ≤ (1 / 2) * ((k - 1)/(k + 1)) ^ T`. -/
theorem abs_parityBitProb_sub_half_le_of_le {k t T : ℕ} (hk : 0 < k) {w : Fin t → ℕ}
    (hw : ∀ i, w i ≤ k) (hT : T ≤ weightProfileHammingWeight w) :
    |parityBitProb k w - 1 / 2| ≤ (1 / 2) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let S := Finset.univ.filter fun i : Fin t ↦ w i ≠ 0
  have hS_card : T ≤ S.card := by rwa [weightProfileHammingWeight_def] at hT
  have hprod_split : ∏ i : Fin t, |1 - 2 * (w i : ℝ) / ((k : ℝ) + 1)| =
      ∏ i ∈ S, |1 - 2 * (w i : ℝ) / ((k : ℝ) + 1)| := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin t ↦ w i ≠ 0)]
    have hones : ∏ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ w i ≠ 0),
        |1 - 2 * (w i : ℝ) / ((k : ℝ) + 1)| = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
    rw [hones, mul_one]
  have hprod_le : |∏ i : Fin t, (1 - 2 * (w i : ℝ) / ((k : ℝ) + 1))| ≤
      (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T := by
    rw [Finset.abs_prod, hprod_split]
    calc ∏ i ∈ S, |1 - 2 * (w i : ℝ) / ((k : ℝ) + 1)|
        ≤ ∏ _ ∈ S, (((k : ℝ) - 1) / ((k : ℝ) + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦
            abs_one_sub_two_mul_div_le hk (Finset.mem_filter.mp hi).2 (hw i)
      _ = (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ S.card := Finset.prod_const _
      _ ≤ (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T :=
          pow_le_pow_of_le_one (div_nonneg (by linarith) hk1.le)
            ((div_le_one hk1).mpr (by linarith)) hS_card
  have hdiff : parityBitProb k w - 1 / 2 =
      -(∏ i : Fin t, (1 - 2 * (w i : ℝ) / ((k : ℝ) + 1))) / 2 := by rw [parityBitProb_def]; ring
  rw [hdiff, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, div_eq_inv_mul,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_left hprod_le (by norm_num)

/-- Bias bound on `|parityBitProb k (weightProfile u) - 1 / 2|` from nonzero subblock count. -/
theorem abs_parityBitProb_sub_half_le {k m T : ℕ} (hk : 0 < k)
    {u : Fin ((m + 1) * k) → ZMod 2} (hT : T ≤ weightProfileHammingWeight (weightProfile u)) :
    |parityBitProb k (weightProfile u) - 1 / 2| ≤
      (1 / 2) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T :=
  abs_parityBitProb_sub_half_le_of_le hk (weightProfile_le u) hT

/-- General lower bound on `parityBitProb k w` when `0 < k` and `w ≠ 0`:
`1 / (k + 1) ≤ parityBitProb k w`. -/
theorem parityBitProb_ge_of_weight_ne_zero {k t : ℕ} (hk : 0 < k) {w : Fin t → ℕ}
    (hw : ∀ i, w i ≤ k) (hw0 : w ≠ 0) :
    1 / ((k : ℝ) + 1) ≤ parityBitProb k w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  have h1 : 1 ≤ weightProfileHammingWeight w := by
    rw [weightProfileHammingWeight_def]
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hbias := (abs_le.mp (abs_parityBitProb_sub_half_le_of_le hk hw h1)).1
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hid : 1 / ((k : ℝ) + 1) = 1 / 2 - (1 / 2) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ 1 := by
    field_simp [hk1]; ring
  linarith

/-- For any nonzero `u` and `0 < k`, `1 / (k + 1) ≤ parityBitProb k (weightProfile u)`. -/
theorem parityBitProb_ge_of_ne_zero {k m : ℕ} (hk : 0 < k) {u : Fin ((m + 1) * k) → ZMod 2}
    (hu : u ≠ 0) : 1 / ((k : ℝ) + 1) ≤ parityBitProb k (weightProfile u) :=
  parityBitProb_ge_of_weight_ne_zero hk (weightProfile_le u)
    (mt weightProfile_eq_zero_iff.mp hu)

/-- Positivity of `I_0(ρ(w))` for nonzero `u` over a nondegenerate channel (`W 0 ≠ W 1`). -/
theorem partialMutualInfo₀_parityBitProb_pos {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} (hW : W 0 ≠ W 1) {k m : ℕ} (hk : 0 < k)
    {u : Fin ((m + 1) * k) → ZMod 2} (hu : u ≠ 0) :
    0 < partialMutualInfo₀ W (parityBitProb k (weightProfile u)) :=
  partialMutualInfo₀_pos_of_mem_Ioo W hW
    ⟨lt_of_lt_of_le (by positivity) (parityBitProb_ge_of_ne_zero hk hu),
     parityBitProb_lt_one hk _ (weightProfile_le u)⟩

private lemma pi_bernoulli_prob_le {I : Type*} [Fintype I] {p : I → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {B : ℝ}
    (hB : ∀ i, |p i - 1 / 2| ≤ B) (x : I → ZMod 2) :
    (PMF.pi (fun i ↦ bernoulliPMF (p i) (hp0 i) (hp1 i)) x).toReal ≤
      (1 / 2 + B) ^ Fintype.card I := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  calc ∏ i : I, (bernoulliPMF (p i) (hp0 i) (hp1 i) (x i)).toReal
      ≤ ∏ _ : I, (1 / 2 + B) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ by
          have hle : (bernoulliPMF (p i) (hp0 i) (hp1 i) (x i)).toReal ≤
              1 / 2 + |p i - 1 / 2| := by
            rw [toReal_bernoulliPMF_apply]
            rcases abs_cases (p i - 1 / 2) with ⟨_, h⟩ | ⟨_, h⟩ <;> split_ifs <;> linarith
          linarith [hB i]
    _ = (1 / 2 + B) ^ Fintype.card I := by rw [Finset.prod_const, Finset.card_univ]

/-- Parity probability upper bound for block RaS codes from nonzero subblock weight count. -/
theorem rasEnsemble_parityProb_le {k r m T : ℕ} (hk : 0 < k)
    {u : Fin ((m + 1) * k) → ZMod 2} (hT : T ≤ weightProfileHammingWeight (weightProfile u))
    (x : Fin ((m + 1) * r) → ZMod 2) :
    ((rasEnsemblePMF k r m).map (fun G ↦ u ᵥ* G.1) x).toReal ≤
      (1 / 2 + (1 / 2) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T) ^ ((m + 1) * r) := by
  rw [vecMul_rasEnsemblePMF_map hk u]
  exact (pi_bernoulli_prob_le (fun _ ↦ parityBitProb_nonneg _ (weightProfile_le u))
    (fun _ ↦ (parityBitProb_lt_one hk _ (weightProfile_le u)).le)
    (fun _ ↦ abs_parityBitProb_sub_half_le hk hT) x).trans_eq (by rw [Fintype.card_fin])

private def truncConvColEquiv (k r m : ℕ) :
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
        IsTruncConvRaSMatrix k r m G} ≃
      ({ij : Fin (m + 1) × Fin (m + 1) // ij.1 ≤ ij.2} × Fin r → lowWeightCols k) where
  toFun G := fun ⟨⟨⟨i, j⟩, hij⟩, c⟩ ↦
    ⟨fun a ↦ rasBlock G.1 i j a c, (isTruncConvRaSMatrix_iff.mp G.2).2 i j c hij⟩
  invFun f := ⟨fromRaSBlocks fun i j ↦
    if hij : i ≤ j then Matrix.of fun a c ↦ (f (⟨(i, j), hij⟩, c)).1 a else 0, by
    rw [isTruncConvRaSMatrix_iff]
    refine ⟨fun i j hlt ↦ ?_, fun i j c hij ↦ ?_⟩
    · rw [rasBlock_fromRaSBlocks]; simp [not_le.mpr hlt]
    · rw [rasBlock_fromRaSBlocks]; simp only [hij, ↓reduceDIte, Matrix.of_apply]
      exact (f (⟨(i, j), hij⟩, c)).2⟩
  left_inv G := Subtype.ext ((congrArg fromRaSBlocks (funext fun i ↦ funext fun j ↦
    Matrix.ext fun a c ↦ by
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceDIte, Matrix.of_apply]
      · simp only [hij, ↓reduceDIte, Matrix.zero_apply]
        exact (congrFun (congrFun
          ((isTruncConvRaSMatrix_iff.mp G.2).1 i j (not_le.mp hij)) a) c).symm)).trans
    (fromRaSBlocks_rasBlock G.1))
  right_inv f := funext fun ⟨⟨⟨i, j⟩, hij⟩, c⟩ ↦ Subtype.ext (funext fun a ↦ by
    change rasBlock (fromRaSBlocks fun i j ↦
      if hij : i ≤ j then Matrix.of fun a c ↦ (f (⟨(i, j), hij⟩, c)).1 a else 0) i j a c = _
    rw [rasBlock_fromRaSBlocks]; simp [hij])

private lemma truncConv_vecMul_filter_sum {k r m : ℕ}
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)}
    (hG : IsTruncConvRaSMatrix k r m G) (u : Fin ((m + 1) * k) → ZMod 2)
    (j : Fin (m + 1)) (c : Fin r) :
    (∑ i : Fin (m + 1), (subblockSplit u i ᵥ* rasBlock G i j) c) =
      ∑ i : Fin (j.1 + 1), ∑ a : Fin k,
        subblockSplit u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩ a *
          rasBlock G ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩ j a c := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 1) ↦ i.1 ≤ j.1)]
  have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ i.1 ≤ j.1),
      (subblockSplit u i ᵥ* rasBlock G i j) c) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [(isTruncConvRaSMatrix_iff.mp hG).1 i j (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2),
        Matrix.vecMul_zero, Pi.zero_apply]
  rw [hz, add_zero]
  exact Finset.sum_bij (fun i hi ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp i.isLt⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Conv-RaS segment distribution: pushing `truncConvRaSEnsemblePMF k r m` forward by
`G ↦ u ᵥ* G.1` produces independent Bernoulli bits on each coordinate. -/
theorem vecMul_truncConvRaSEnsemblePMF_map {k r m : ℕ} (hk : 0 < k)
    (u : Fin ((m + 1) * k) → ZMod 2) :
    (truncConvRaSEnsemblePMF k r m).map (fun G ↦ u ᵥ* G.1) =
      PMF.pi (fun col : Fin ((m + 1) * r) ↦
        let j := (finProdFinEquiv.symm col).1
        let w : Fin (j.1 + 1) → ℕ :=
          fun i ↦ weightProfile u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩
        bernoulliPMF (parityBitProb k w)
          (parityBitProb_nonneg w fun _ ↦ weightProfile_le u _)
          (parityBitProb_lt_one hk w fun _ ↦ weightProfile_le u _).le) := by
  let Fiber : Fin ((m + 1) * r) → Type := fun col ↦ Fin ((finProdFinEquiv.symm col).1.1 + 1)
  let e : (Σ col : Fin ((m + 1) * r), Fiber col) ≃
      {ij : Fin (m + 1) × Fin (m + 1) // ij.1 ≤ ij.2} × Fin r :=
    { toFun := fun ⟨col, i⟩ ↦
        let jc := finProdFinEquiv.symm col
        (⟨(⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt jc.1.2)⟩, jc.1),
          Nat.lt_succ_iff.mp i.isLt⟩, jc.2)
      invFun := fun ⟨⟨⟨i, j⟩, hij⟩, c⟩ ↦ ⟨finProdFinEquiv (j, c),
        ⟨i.1, by simp only [Equiv.symm_apply_apply]; exact Nat.lt_succ_of_le hij⟩⟩
      left_inv := fun ⟨col, i⟩ ↦ by
        have h1 := finProdFinEquiv.apply_symm_apply col
        exact Sigma.ext h1 ((Fin.heq_ext_iff (by dsimp; rw [h1])).mpr rfl)
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by simp }
  have hcomp : (fun G : {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
        IsTruncConvRaSMatrix k r m G} ↦ u ᵥ* G.1) =
      (fun f col ↦ ∑ i : Fiber col,
        (subblockSplit u ⟨i.1, Nat.lt_of_lt_of_le i.isLt
          (Nat.succ_le_of_lt (finProdFinEquiv.symm col).1.2)⟩) ⬝ᵥ (f (e ⟨col, i⟩)).1) ∘
        (truncConvColEquiv k r m) := by
    funext G col
    have hsplit : (u ᵥ* G.1) col =
        subblockSplit (u ᵥ* G.1) (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2 := by
      rw [subblockSplit_apply, finProdFinEquiv.apply_symm_apply]
    rw [hsplit, subblockSplit_vecMul, Finset.sum_apply]
    exact truncConv_vecMul_filter_sum G.2 u _ _
  rw [hcomp, ← PMF.map_comp, truncConvRaSEnsemblePMF_def,
    uniformFintype_map_equiv (truncConvColEquiv k r m)]
  refine (pi_uniform_lowWeightCols_linear_map e (fun col (i : Fiber col) ↦
    subblockSplit u ⟨i.1, Nat.lt_of_lt_of_le i.isLt
      (Nat.succ_le_of_lt (finProdFinEquiv.symm col).1.2)⟩)).trans
    (congrArg PMF.pi (funext fun col ↦ bernoulliPMF_congr _ _ _ _ ?_))
  congr 1; funext i; exact (weightProfile_apply u _).symm

/-- Prefix lower bound for Conv-RaS segment probabilities when `subblockSplit u 0 ≠ 0`. -/
theorem parityBitProb_prefix_ge {k m : ℕ} (hk : 0 < k) {u : Fin ((m + 1) * k) → ZMod 2}
    (hu0 : subblockSplit u 0 ≠ 0) (j : Fin (m + 1)) :
    1 / ((k : ℝ) + 1) ≤ parityBitProb k (fun i : Fin (j.1 + 1) ↦
      weightProfile u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩) := by
  refine parityBitProb_ge_of_weight_ne_zero hk (fun _ ↦ weightProfile_le u _) fun hw0 ↦ ?_
  have h0 := congrFun hw0 0
  simp only [Pi.zero_apply, weightProfile_apply, Fin.val_zero, Fin.zero_eta,
    hammingNorm_eq_zero] at h0
  exact hu0 h0

/-- Prefix bias upper bound for Conv-RaS segments. -/
theorem abs_parityBitProb_prefix_sub_half_le {k m T : ℕ} (hk : 0 < k) {w : Fin (m + 1) → ℕ}
    (hw : ∀ i, w i ≤ k) (j : Fin (m + 1))
    (hT : T ≤ weightProfileHammingWeight (fun i : Fin (j.1 + 1) ↦
      w ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩)) :
    |parityBitProb k (fun i : Fin (j.1 + 1) ↦
        w ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩) - 1 / 2| ≤
      (1 / 2) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T :=
  abs_parityBitProb_sub_half_le_of_le hk (fun _ ↦ hw _) hT

/-- Extract the first `τ + 1` sub-blocks (`0..τ`) of a block-structured vector. -/
def subblockPrefix {R : Type*} {m k : ℕ} (u : Fin ((m + 1) * k) → R) (τ : Fin (m + 1)) :
    Fin ((τ.1 + 1) * k) → R := fun idx ↦
  let p := finProdFinEquiv.symm idx
  subblockSplit u ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt (Nat.succ_le_of_lt τ.isLt)⟩ p.2

/-- Definitional unfolding of `subblockPrefix`. -/
lemma subblockPrefix_def {R : Type*} {m k : ℕ} (u : Fin ((m + 1) * k) → R) (τ : Fin (m + 1)) :
    subblockPrefix u τ = fun idx ↦
      let p := finProdFinEquiv.symm idx
      subblockSplit u ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt (Nat.succ_le_of_lt τ.isLt)⟩ p.2 := by rfl

/-- Pointwise evaluation of `subblockPrefix u τ` at `finProdFinEquiv (i, a)`. -/
@[grind =] theorem subblockPrefix_apply_finProd {R : Type*} {m k : ℕ}
    (u : Fin ((m + 1) * k) → R) (τ : Fin (m + 1)) (i : Fin (τ.1 + 1)) (a : Fin k) :
    subblockPrefix u τ (finProdFinEquiv (i, a)) =
      subblockSplit u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt τ.isLt)⟩ a := by
  rw [subblockPrefix_def]; simp only [Equiv.symm_apply_apply]

/-- Extract the strict suffix sub-blocks (`τ + 1 .. m`) of a block-structured vector. -/
def subblockTail {R : Type*} {m k : ℕ} (u : Fin ((m + 1) * k) → R) (τ : Fin (m + 1)) :
    Fin ((m - τ.1) * k) → R := fun idx ↦
  let p := finProdFinEquiv.symm idx; subblockSplit u ⟨τ.1 + 1 + p.1.1, by omega⟩ p.2

/-- Definitional unfolding of `subblockTail`. -/
lemma subblockTail_def {R : Type*} {m k : ℕ} (u : Fin ((m + 1) * k) → R) (τ : Fin (m + 1)) :
    subblockTail u τ = fun idx ↦
      let p := finProdFinEquiv.symm idx; subblockSplit u ⟨τ.1 + 1 + p.1.1, by omega⟩ p.2 := by rfl

/-- Pointwise evaluation of `subblockTail u τ` at `finProdFinEquiv (j, a)`. -/
@[grind =] theorem subblockTail_apply_finProd {R : Type*} {m k : ℕ}
    (u : Fin ((m + 1) * k) → R) (τ : Fin (m + 1)) (j : Fin (m - τ.1)) (a : Fin k) :
    subblockTail u τ (finProdFinEquiv (j, a)) =
      subblockSplit u ⟨τ.1 + 1 + j.1, by omega⟩ a := by
  rw [subblockTail_def]; simp only [Equiv.symm_apply_apply]

/-- Prefix parity blocks `0..τ` of `u ᵥ* G` depend only on prefix blocks `0..τ` of `u`. -/
theorem subblockPrefix_vecMul_eq_of_prefix_eq {k r m : ℕ}
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)}
    (hG : IsTruncConvRaSMatrix k r m G) (τ : Fin (m + 1))
    {u₁ u₂ : Fin ((m + 1) * k) → ZMod 2}
    (hpre : subblockPrefix u₁ τ = subblockPrefix u₂ τ) :
    subblockPrefix (u₁ ᵥ* G) τ = subblockPrefix (u₂ ᵥ* G) τ := by
  ext idx; rcases hidx : finProdFinEquiv.symm idx with ⟨j, c⟩
  rw [show idx = finProdFinEquiv (j, c) from by rw [← hidx, finProdFinEquiv.apply_symm_apply],
    subblockPrefix_apply_finProd, subblockPrefix_apply_finProd, subblockSplit_vecMul,
    subblockSplit_vecMul, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i.1 ≤ j.1
  · have hsplit : subblockSplit u₁ i = subblockSplit u₂ i := by
      ext a; simpa [subblockPrefix_apply_finProd] using congrFun hpre
        (finProdFinEquiv (⟨i.1, Nat.lt_of_le_of_lt hij j.isLt⟩, a))
    rw [hsplit]
  · rw [(isTruncConvRaSMatrix_iff.mp hG).1 i ⟨j.1, by omega⟩ (Nat.lt_of_not_ge hij),
      Matrix.vecMul_zero, Matrix.vecMul_zero]

/-- Type of upper-triangular low-weight column entries in prefix segments `j ≤ τ`. -/
abbrev ConvRaSPrefixCols (k r m : ℕ) (τ : Fin (m + 1)) : Type :=
  ({ij : Fin (m + 1) × Fin (m + 1) // ij.1 ≤ ij.2 ∧ ij.2 ≤ τ} × Fin r) → lowWeightCols k

/-- Type of upper-triangular low-weight column entries in suffix segments `τ < j`. -/
abbrev ConvRaSSuffixCols (k r m : ℕ) (τ : Fin (m + 1)) : Type :=
  ({ij : Fin (m + 1) × Fin (m + 1) // ij.1 ≤ ij.2 ∧ τ < ij.2} × Fin r) → lowWeightCols k

/-- Decomposition of truncated Conv-RaS matrices into prefix (`j ≤ τ`) and suffix (`τ < j`). -/
def truncConvRaSSplitEquiv (k r m : ℕ) (τ : Fin (m + 1)) :
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
        IsTruncConvRaSMatrix k r m G} ≃
      ConvRaSPrefixCols k r m τ × ConvRaSSuffixCols k r m τ where
  toFun G :=
    (fun ⟨⟨⟨i, j⟩, hij, _⟩, c⟩ ↦
        ⟨fun a ↦ rasBlock G.1 i j a c, (isTruncConvRaSMatrix_iff.mp G.2).2 i j c hij⟩,
     fun ⟨⟨⟨i, j⟩, hij, _⟩, c⟩ ↦
        ⟨fun a ↦ rasBlock G.1 i j a c, (isTruncConvRaSMatrix_iff.mp G.2).2 i j c hij⟩)
  invFun p := ⟨fromRaSBlocks fun i j ↦
    if hij : i ≤ j then
      Matrix.of fun a c ↦
        if hτ : j ≤ τ then (p.1 (⟨(i, j), hij, hτ⟩, c)).1 a
        else (p.2 (⟨(i, j), hij, lt_of_not_ge hτ⟩, c)).1 a
    else 0, by
    rw [isTruncConvRaSMatrix_iff]
    refine ⟨fun i j hlt ↦ ?_, fun i j c hij ↦ ?_⟩
    · rw [rasBlock_fromRaSBlocks]; simp [not_le.mpr hlt]
    · rw [rasBlock_fromRaSBlocks]; split_ifs with hτ
      · exact (p.1 (⟨(i, j), hij, hτ⟩, c)).2
      · exact (p.2 (⟨(i, j), hij, lt_of_not_ge hτ⟩, c)).2⟩
  left_inv G := Subtype.ext ((congrArg fromRaSBlocks (funext fun i ↦ funext fun j ↦
    Matrix.ext fun a c ↦ by
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceDIte, Matrix.of_apply]; split_ifs <;> rfl
      · simp only [hij, ↓reduceDIte, Matrix.zero_apply]
        exact (congrFun (congrFun
          ((isTruncConvRaSMatrix_iff.mp G.2).1 i j (not_le.mp hij)) a) c).symm)).trans
    (fromRaSBlocks_rasBlock G.1))
  right_inv p := by
    ext1 <;> ext ⟨⟨⟨i, j⟩, hij, hτ⟩, c⟩ a <;>
      [change rasBlock (fromRaSBlocks fun i j ↦ _) i j a c = _;
       change rasBlock (fromRaSBlocks fun i j ↦ _) i j a c = _] <;>
      rw [rasBlock_fromRaSBlocks] <;> simp [hij, hτ, not_le.mpr]

private lemma rasBlock_truncConvRaSSplitEquiv_symm_fst {k r m : ℕ} (τ : Fin (m + 1))
    (G_pref : ConvRaSPrefixCols k r m τ) (G_suff : ConvRaSSuffixCols k r m τ)
    {i j : Fin (m + 1)} (hij : i ≤ j) (hτ : j ≤ τ) (a : Fin k) (c : Fin r) :
    rasBlock ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff)).1 i j a c =
      (G_pref (⟨(i, j), hij, hτ⟩, c)).1 a := by
  change rasBlock (fromRaSBlocks _) i j a c = _; rw [rasBlock_fromRaSBlocks]; simp [hij, hτ]

private lemma rasBlock_truncConvRaSSplitEquiv_symm_snd {k r m : ℕ} (τ : Fin (m + 1))
    (G_pref : ConvRaSPrefixCols k r m τ) (G_suff : ConvRaSSuffixCols k r m τ)
    {i j : Fin (m + 1)} (hij : i ≤ j) (hτ : τ < j) (a : Fin k) (c : Fin r) :
    rasBlock ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff)).1 i j a c =
      (G_suff (⟨(i, j), hij, hτ⟩, c)).1 a := by
  change rasBlock (fromRaSBlocks _) i j a c = _
  rw [rasBlock_fromRaSBlocks]; simp [hij, not_le.mpr hτ]

/-- Under `truncConvRaSEnsemblePMF`, prefix and suffix column ensembles are independent. -/
theorem truncConvRaSEnsemblePMF_map_split (k r m : ℕ) (τ : Fin (m + 1)) :
    (truncConvRaSEnsemblePMF k r m).map (truncConvRaSSplitEquiv k r m τ) =
      (PMF.uniformFintype (ConvRaSPrefixCols k r m τ)).prod
        (PMF.uniformFintype (ConvRaSSuffixCols k r m τ)) := by
  classical
  ext ⟨f₁, f₂⟩
  rw [truncConvRaSEnsemblePMF_def, uniformFintype_map_equiv (truncConvRaSSplitEquiv k r m τ),
    PMF.uniformFintype_apply, PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv
      (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]

/-- Prefix parity blocks `subblockPrefix (u ᵥ* G.1) τ` depend only on `G_pref`. -/
theorem subblockPrefix_vecMul_truncConvRaS_indep_suffix {k r m : ℕ} (τ : Fin (m + 1))
    (u : Fin ((m + 1) * k) → ZMod 2) (G_pref : ConvRaSPrefixCols k r m τ)
    (G_suff₁ G_suff₂ : ConvRaSSuffixCols k r m τ) :
    subblockPrefix (u ᵥ* ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff₁)).1) τ =
      subblockPrefix (u ᵥ* ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff₂)).1) τ := by
  ext idx; rcases hidx : finProdFinEquiv.symm idx with ⟨j, c⟩
  rw [show idx = finProdFinEquiv (j, c) from by rw [← hidx, finProdFinEquiv.apply_symm_apply],
    subblockPrefix_apply_finProd, subblockPrefix_apply_finProd, subblockSplit_vecMul,
    subblockSplit_vecMul, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let j' : Fin (m + 1) := ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt τ.isLt)⟩
  by_cases hij : i.1 ≤ j.1
  · have hj'τ : j' ≤ τ := Nat.lt_succ_iff.mp j.isLt
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (subblockSplit u i a * ·)
      ((rasBlock_truncConvRaSSplitEquiv_symm_fst τ G_pref G_suff₁ hij hj'τ a c).trans
        (rasBlock_truncConvRaSSplitEquiv_symm_fst τ G_pref G_suff₂ hij hj'τ a c).symm)
  · rw [(isTruncConvRaSMatrix_iff.mp
        ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff₁)).2).1
        i j' (Nat.lt_of_not_ge hij),
      (isTruncConvRaSMatrix_iff.mp
        ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff₂)).2).1
        i j' (Nat.lt_of_not_ge hij), Matrix.vecMul_zero]

/-- Conditional on `G_pref`, suffix parity blocks `τ + 1 .. m` are jointly independent Bernoulli
bits with parameter `parityBitProb k (w_{0..(τ+1+j)})`. -/
theorem subblockTail_truncConvRaSSuffix_map {k r m : ℕ} (hk : 0 < k) (τ : Fin (m + 1))
    (u : Fin ((m + 1) * k) → ZMod 2) (G_pref : ConvRaSPrefixCols k r m τ) :
    (PMF.uniformFintype (ConvRaSSuffixCols k r m τ)).map
        (fun G_suff ↦
          subblockTail (u ᵥ* ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff)).1) τ) =
      PMF.pi (fun col : Fin ((m - τ.1) * r) ↦
        let j := (finProdFinEquiv.symm col).1
        let w : Fin (τ.1 + 1 + j.1 + 1) → ℕ := fun i ↦ weightProfile u ⟨i.1, by omega⟩
        bernoulliPMF (parityBitProb k w)
          (parityBitProb_nonneg w fun _ ↦ weightProfile_le u _)
          (parityBitProb_lt_one hk w fun _ ↦ weightProfile_le u _).le) := by
  let Fiber : Fin ((m - τ.1) * r) → Type :=
    fun col ↦ Fin (τ.1 + 1 + (finProdFinEquiv.symm col).1.1 + 1)
  let e : (Σ col : Fin ((m - τ.1) * r), Fiber col) ≃
      {ij : Fin (m + 1) × Fin (m + 1) // ij.1 ≤ ij.2 ∧ τ < ij.2} × Fin r :=
    { toFun := fun ⟨col, i⟩ ↦
        let jc := finProdFinEquiv.symm col
        (⟨(⟨i.1, by omega⟩, ⟨τ.1 + 1 + jc.1.1, by omega⟩),
          Nat.lt_succ_iff.mp i.isLt, by change τ.1 < τ.1 + 1 + jc.1.1; omega⟩, jc.2)
      invFun := fun ⟨⟨⟨i, j⟩, hij, hgt⟩, c⟩ ↦
        ⟨finProdFinEquiv (⟨j.1 - (τ.1 + 1), by omega⟩, c), ⟨i.1, by
          simp only [Equiv.symm_apply_apply]
          have h1 : i.1 ≤ j.1 := hij; have h2 : τ.1 < j.1 := hgt; omega⟩⟩
      left_inv := fun ⟨col, i⟩ ↦ by
        have h1 : finProdFinEquiv (⟨τ.1 + 1 + (finProdFinEquiv.symm col).1.1 - (τ.1 + 1),
            by omega⟩, (finProdFinEquiv.symm col).2) = col := by
          rw [show (⟨τ.1 + 1 + (finProdFinEquiv.symm col).1.1 - (τ.1 + 1), by omega⟩ :
              Fin (m - τ.1)) = (finProdFinEquiv.symm col).1 from Fin.ext (by dsimp; omega),
            finProdFinEquiv.apply_symm_apply]
        exact Sigma.ext h1 ((Fin.heq_ext_iff (by dsimp; rw [h1])).mpr rfl)
      right_inv := fun ⟨⟨⟨_, j⟩, _, hgt⟩, _⟩ ↦ by
        have h2 : τ.1 < j.1 := hgt
        exact Prod.ext (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by simp; omega))))
          (by simp) }
  have hcomp : (fun G_suff : ConvRaSSuffixCols k r m τ ↦
      subblockTail (u ᵥ* ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff)).1) τ) =
      fun G_suff col ↦ ∑ i : Fiber col,
        (subblockSplit u ⟨i.1, by omega⟩) ⬝ᵥ (G_suff (e ⟨col, i⟩)).1 := by
    funext G_suff col
    let j := (finProdFinEquiv.symm col).1; let c := (finProdFinEquiv.symm col).2
    let G := (truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff)
    let j' : Fin (m + 1) := ⟨τ.1 + 1 + j.1, by omega⟩
    conv_lhs =>
      rw [show col = finProdFinEquiv (j, c) from (finProdFinEquiv.apply_symm_apply col).symm,
        subblockTail_apply_finProd, subblockSplit_vecMul, Finset.sum_apply,
        truncConv_vecMul_filter_sum G.2 u j' c]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·)
      (rasBlock_truncConvRaSSplitEquiv_symm_snd τ G_pref G_suff (Nat.lt_succ_iff.mp i.isLt)
        (by change τ.1 < τ.1 + 1 + j.1; omega) a c)
  rw [hcomp]
  refine (pi_uniform_lowWeightCols_linear_map e
    (fun col (i : Fiber col) ↦ subblockSplit u ⟨i.1, by omega⟩)).trans
    (congrArg PMF.pi (funext fun col ↦ bernoulliPMF_congr _ _ _ _ ?_))
  congr 1; funext i; exact (weightProfile_apply u _).symm

/-- Suffix probability upper bound for Conv-RaS conditioned on `G_pref`. -/
theorem subblockTail_truncConvRaSSuffix_prob_le {k r m T : ℕ} (hk : 0 < k) (τ : Fin (m + 1))
    {u : Fin ((m + 1) * k) → ZMod 2}
    (hT : T ≤ weightProfileHammingWeight (fun i : Fin (τ.1 + 1) ↦
      weightProfile u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt τ.isLt)⟩))
    (G_pref : ConvRaSPrefixCols k r m τ) (x : Fin ((m - τ.1) * r) → ZMod 2) :
    ((PMF.uniformFintype (ConvRaSSuffixCols k r m τ)).map
        (fun G_suff ↦
          subblockTail (u ᵥ* ((truncConvRaSSplitEquiv k r m τ).symm (G_pref, G_suff)).1) τ)
        x).toReal ≤
      (1 / 2 + (1 / 2) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T) ^ ((m - τ.1) * r) := by
  rw [subblockTail_truncConvRaSSuffix_map hk τ u G_pref]
  refine (pi_bernoulli_prob_le
    (fun _ ↦ parityBitProb_nonneg _ fun _ ↦ weightProfile_le u _)
    (fun _ ↦ (parityBitProb_lt_one hk _ fun _ ↦ weightProfile_le u _).le) (fun col ↦ ?_)
    x).trans_eq (by rw [Fintype.card_fin])
  let j := (finProdFinEquiv.symm col).1
  refine abs_parityBitProb_sub_half_le_of_le hk (fun _ ↦ weightProfile_le u _) ?_
  rw [weightProfileHammingWeight_def] at hT ⊢
  refine hT.trans (Finset.card_le_card_of_injOn (fun i : Fin (τ.1 + 1) ↦ ⟨i.1, by omega⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab)))
  rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩

end ParityBitDistribution

/-! ### Part 3: Typicality and Suffix Typicality for Conv-RaS -/

section TypicalityAndSuffixList

/-- Specialization of `card_condTypicalSlice_le` to `ZMod 2 × V`. -/
theorem condTypicalSlice_card_le {V : Type*} [Fintype V] (K : ℕ) (pU : PMF (ZMod 2))
    (W : DiscreteChannel (ZMod 2) V) (δ : ℝ) (v : Fin K → V) :
    (Nat.card (condTypicalSlice K (channelJointPMF pU W) δ v) : ℝ) ≤
      (2 : ℝ) ^ ((K : ℝ) * (pmfCondEntropyBase 2 (channelJointPMF pU W) + 2 * δ)) :=
  card_condTypicalSlice_le K (channelJointPMF pU W) δ v

/-- Specialization of `tendsto_jointTypicalSet_compl_prob_zero` to `ZMod 2 × V`. -/
theorem jointTypical_compl_tendsto_zero {V : Type*} [Fintype V] (pU : PMF (ZMod 2))
    (W : DiscreteChannel (ZMod 2) V) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun K : ℕ ↦ ∑ z : (Fin K → ZMod 2) × (Fin K → V),
        (jointTypicalSet K (channelJointPMF pU W) δ)ᶜ.indicator
          (fun z ↦ (PMF.pi (fun _ : Fin K ↦ channelJointPMF pU W)
            (fun i ↦ (z.1 i, z.2 i))).toReal) z)
      Filter.atTop (nhds 0) :=
  tendsto_jointTypicalSet_compl_prob_zero (channelJointPMF pU W) hδ

private lemma prod_ite_zero_zmod2 {K : ℕ} (u : Fin K → ZMod 2) (a b : ℝ) :
    (∏ i : Fin K, if u i = 0 then a else b) = a ^ (K - hammingNorm u) * b ^ hammingNorm u := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
    (fun i ↦ u i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hne : (Finset.univ.filter fun i : Fin K ↦ ¬ u i = 0).card = hammingNorm u := rfl
  rw [show (Finset.univ.filter fun i : Fin K ↦ u i = 0).card = K - hammingNorm u by omega, hne]

/-- Binary empirical entropy bound for weakly `δ`-typical sequences. -/
theorem binaryEmpiricalEntropy_le_of_mem_weakTypicalSet {K : ℕ} (hK : 0 < K)
    {pU : PMF (ZMod 2)} {δ : ℝ} {u : Fin K → ZMod 2} (hu : u ∈ weakTypicalSet K pU δ) :
    Real.qaryEntropyBase 2 ((hammingNorm u : ℝ) / K) ≤ pmfEntropyBase 2 pU + δ := by
  have hu_up := weakTypicalSet_subset_upperTypicalSet K pU δ hu
  have hprob_ge := mem_upperTypicalSet_iff.mp hu_up
  have hcoord := apply_ne_zero_of_mem_upperTypicalSet hu_up
  have hpi_val : (PMF.pi (fun _ : Fin K ↦ pU) u).toReal =
      (pU 0).toReal ^ (K - hammingNorm u) * (pU 1).toReal ^ hammingNorm u := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [fun i ↦ show (pU (u i)).toReal = if u i = 0 then (pU 0).toReal else (pU 1).toReal by
      rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h]]
    exact prod_ite_zero_zmod2 u (pU 0).toReal (pU 1).toReal
  have hw_le : hammingNorm u ≤ K := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := u)
  have hpi_pos := toReal_pi_pos_of_mem_upperTypicalSet hu_up
  rw [hpi_val] at hprob_ge hpi_pos
  have ha_ne0 : (pU 0).toReal ^ (K - hammingNorm u) ≠ 0 := fun h ↦ by simp [h] at hpi_pos
  have hb_ne0 : (pU 1).toReal ^ hammingNorm u ≠ 0 := fun h ↦ by simp [h] at hpi_pos
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hprob_ge
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_mul ha_ne0 hb_ne0,
    Real.log_pow, Real.log_pow] at hlog
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α : ℝ := (hammingNorm u : ℝ) / K
  have h1mα : ((K - hammingNorm u : ℕ) : ℝ) / K = 1 - α := by
    rw [Nat.cast_sub hw_le]; dsimp [α]; field_simp [hK_pos.ne']
  have hbound : -((1 - α) * Real.log (pU 0).toReal + α * Real.log (pU 1).toReal) / Real.log 2 ≤
      pmfEntropyBase 2 pU + δ := by
    rw [div_le_iff₀ hlog2]
    have hdivK := div_le_div_of_nonneg_right hlog hK_pos.le
    rw [show (-(K : ℝ) * (pmfEntropyBase 2 pU + δ) * Real.log 2) / K =
        -((pmfEntropyBase 2 pU + δ) * Real.log 2) by field_simp [hK_pos.ne'],
      add_div, mul_div_right_comm, mul_div_right_comm, h1mα] at hdivK; linarith
  have hq0_of : 1 - α ≠ 0 → (pU 0).toReal ≠ 0 := fun h1m0 hq0 ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin K, u i = 0 := by
      by_contra hno; push Not at hno
      have hfull : hammingNorm u = K := by
        rw [hammingNorm, Finset.filter_true_of_mem fun i _ ↦ hno i, Finset.card_univ,
          Fintype.card_fin]
      exact h1m0 (by dsimp [α]; rw [hfull, div_self hK_pos.ne', sub_self])
    exact (hi ▸ hcoord i)
      (((ENNReal.toReal_eq_zero_iff (pU 0)).mp hq0).resolve_right (pU.apply_ne_top 0))
  have hq1_of : α ≠ 0 → (pU 1).toReal ≠ 0 := fun hα_ne hq1 ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin K, u i ≠ 0 := by
      by_contra hno; push Not at hno
      have hz : hammingNorm u = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun i _ ↦ not_not.mpr (hno i))
      exact hα_ne (by dsimp [α]; rw [hz]; simp)
    exact (((zmod2_eq_zero_or_one (u i)).resolve_left hi) ▸ hcoord i)
      (((ENNReal.toReal_eq_zero_iff (pU 1)).mp hq1).resolve_right (pU.apply_ne_top 1))
  let p_emp : ZMod 2 → ℝ := fun x ↦ if x = 0 then 1 - α else α
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hw_le) hK_pos.le
  have hKL : 0 ≤ discreteKLDiv p_emp (fun x ↦ (pU x).toReal) :=
    discreteKLDiv_nonneg (fun x ↦ by dsimp [p_emp]; split_ifs <;> linarith)
      (fun _ ↦ ENNReal.toReal_nonneg) (by rw [sum_zmod2]; simp [p_emp, h10])
      pU.sum_toReal_eq_one fun x hqx ↦ by
        rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
          [exact by_contra (fun h ↦ hq0_of h hqx); exact by_contra (fun h ↦ hq1_of h hqx)]
  rw [discreteKLDiv_eq_sum, sum_zmod2] at hKL
  have h0_term : p_emp 0 * Real.log (p_emp 0 / (pU 0).toReal) =
      -(1 - α) * Real.log (pU 0).toReal - Real.negMulLog (1 - α) := by
    dsimp [p_emp]; by_cases h1m0 : 1 - α = 0 <;>
      [simp [h1m0]; (rw [Real.log_div h1m0 (hq0_of h1m0), Real.negMulLog_def]; ring)]
  have h1_term : p_emp 1 * Real.log (p_emp 1 / (pU 1).toReal) =
      -α * Real.log (pU 1).toReal - Real.negMulLog α := by
    dsimp [p_emp]; by_cases hα0' : α = 0 <;>
      [simp [hα0']; (rw [Real.log_div hα0' (hq1_of hα0'), Real.negMulLog_def]; ring)]
  rw [h0_term, h1_term, show -(1 - α) * Real.log (pU 0).toReal - Real.negMulLog (1 - α) +
      (-α * Real.log (pU 1).toReal - Real.negMulLog α) =
      -((1 - α) * Real.log (pU 0).toReal + α * Real.log (pU 1).toReal) - Real.binEntropy α by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; ring] at hKL
  rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
  exact (div_le_div_of_nonneg_right (by linarith) hlog2.le).trans hbound

/-- Type-based binary empirical entropy cardinality upper bound via Hamming sphere volumes. -/
theorem card_binaryEmpiricalEntropy_le {K : ℕ} (hK : 0 < K) (R : ℝ) :
    (Nat.card {u : Fin K → ZMod 2 | Real.qaryEntropyBase 2 ((hammingNorm u : ℝ) / K) ≤ R} : ℝ) ≤
      ((K : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) * R) := by
  classical
  let S : Set (Fin K → ZMod 2) :=
    {u : Fin K → ZMod 2 | Real.qaryEntropyBase 2 ((hammingNorm u : ℝ) / K) ≤ R}
  let F : Finset (Fin K → ZMod 2) := Finset.univ.filter (· ∈ S)
  have hcard : Nat.card S = F.card := by
    rw [← show (F : Set (Fin K → ZMod 2)) = S from by ext u; simp [F],
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let W_good : Finset ℕ :=
    (Finset.range (K + 1)).filter fun w ↦ Real.qaryEntropyBase 2 ((w : ℝ) / K) ≤ R
  have hF_sub : F ⊆ W_good.biUnion (TauCeti.hammingSphere (0 : Fin K → ZMod 2)) := fun u hu ↦
    Finset.mem_biUnion.mpr ⟨hammingNorm u, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingNorm_fin_le u)),
        (Finset.mem_filter.mp hu).2⟩,
      TauCeti.mem_hammingSphere.mpr (by rw [hammingDist_zero_left])⟩
  have hterm : ∀ w ∈ W_good,
      ((TauCeti.hammingSphere (0 : Fin K → ZMod 2) w).card : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * R) :=
    fun w hw ↦ by
      have hw_le : w ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)
      rw [TauCeti.card_hammingSphere, ZMod.card 2, Fintype.card_fin]
      exact (TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (by decide) hK hw_le).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 (Nat.cast_nonneg K)))
  rw [hcard]
  calc (F.card : ℝ)
      ≤ ∑ w ∈ W_good, ((TauCeti.hammingSphere (0 : Fin K → ZMod 2) w).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hF_sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ W_good, (2 : ℝ) ^ ((K : ℝ) * R) := Finset.sum_le_sum hterm
    _ = (W_good.card : ℝ) * (2 : ℝ) ^ ((K : ℝ) * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ ((K : ℝ) * R) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
        (Real.rpow_pos_of_pos (by norm_num) _).le

/-- Extract the suffix sub-blocks `s..m` of `u : Fin ((m + 1) * k) → R`. -/
def subblockSuffix {R : Type*} {m k : ℕ} (u : Fin ((m + 1) * k) → R) (s : Fin (m + 1)) :
    Fin ((m + 1 - s.1) * k) → R := fun idx ↦
  let p := finProdFinEquiv.symm idx; u (finProdFinEquiv (⟨s.1 + p.1.1, by omega⟩, p.2))

/-- Definitional unfolding of `subblockSuffix`. -/
lemma subblockSuffix_def {R : Type*} {m k : ℕ} (u : Fin ((m + 1) * k) → R) (s : Fin (m + 1)) :
    subblockSuffix u s = fun idx ↦ let p := finProdFinEquiv.symm idx
      u (finProdFinEquiv (⟨s.1 + p.1.1, by omega⟩, p.2)) := by rfl

/-- Pointwise evaluation of `subblockSuffix u s` at `finProdFinEquiv (i, a)`. -/
@[simp, grind =] theorem subblockSuffix_apply_finProd {R : Type*} {m k : ℕ}
    (u : Fin ((m + 1) * k) → R) (s : Fin (m + 1)) (i : Fin (m + 1 - s.1)) (a : Fin k) :
    subblockSuffix u s (finProdFinEquiv (i, a)) =
      u (finProdFinEquiv (⟨s.1 + i.1, by omega⟩, a)) := by
  rw [subblockSuffix_def]; simp only [Equiv.symm_apply_apply]

/-- List of message sequences `u` whose suffixes starting at `s` of length `≥ T` are typical. -/
def suffixTypicalList (m k : ℕ) (pU : PMF (ZMod 2)) (δ : ℝ) (T : ℕ) :
    Set (Fin ((m + 1) * k) → ZMod 2) :=
  {u | ∀ s : Fin (m + 1), T ≤ m + 1 - s.1 →
    subblockSuffix u s ∈ weakTypicalSet ((m + 1 - s.1) * k) pU δ}

/-- Definitional unfolding of `suffixTypicalList`. -/
lemma suffixTypicalList_def (m k : ℕ) (pU : PMF (ZMod 2)) (δ : ℝ) (T : ℕ) :
    suffixTypicalList m k pU δ T = {u | ∀ s : Fin (m + 1), T ≤ m + 1 - s.1 →
      subblockSuffix u s ∈ weakTypicalSet ((m + 1 - s.1) * k) pU δ} := by rfl

/-- Membership characterization for `suffixTypicalList`. -/
@[simp, grind =] theorem mem_suffixTypicalList_iff {m k : ℕ} {pU : PMF (ZMod 2)} {δ : ℝ}
    {T : ℕ} {u : Fin ((m + 1) * k) → ZMod 2} :
    u ∈ suffixTypicalList m k pU δ T ↔
      ∀ s : Fin (m + 1), T ≤ m + 1 - s.1 →
        subblockSuffix u s ∈ weakTypicalSet ((m + 1 - s.1) * k) pU δ := by
  rw [suffixTypicalList_def]; rfl

private lemma pmf_pi_comp_injective_map {A B X : Type*} [Fintype A] [Fintype B] [Finite X]
    (p : PMF X) (ι : A → B) (hι : Function.Injective ι) :
    (PMF.pi (fun _ : B ↦ p)).map (fun u ↦ u ∘ ι) = PMF.pi (fun _ : A ↦ p) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let R := {b : B // b ∉ Set.range ι}
  let e : A ⊕ R ≃ B :=
    { toFun := Sum.elim ι Subtype.val
      invFun := fun b ↦ if hb : b ∈ Set.range ι then Sum.inl hb.choose else Sum.inr ⟨b, hb⟩
      left_inv := fun z ↦ by
        rcases z with a | r <;> dsimp <;> split_ifs with h
        · exact congrArg Sum.inl (hι h.choose_spec)
        · exact absurd ⟨a, rfl⟩ h
        · exact absurd h r.2
        · rfl
      right_inv := fun b ↦ by dsimp; split_ifs with h <;> [exact h.choose_spec; rfl] }
  have he_inl (a : A) : e.symm (ι a) = Sum.inl a := e.symm_apply_eq.mpr rfl
  have he_inr (r : R) : e.symm r.1 = Sum.inr r := e.symm_apply_eq.mpr rfl
  let E : ((A → X) × (R → X)) ≃ (B → X) :=
    { toFun := fun ⟨f, g⟩ b ↦ Sum.elim f g (e.symm b)
      invFun := fun u ↦ (u ∘ ι, fun r ↦ u r.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun a ↦ by simp [he_inl])
        (funext fun r ↦ by simp [he_inr])
      right_inv := fun u ↦ funext fun b ↦ by
        rcases h : e.symm b with a | r
        · have hb : b = ι a := e.symm_apply_eq.mp h; simp [hb, he_inl]
        · have hb : b = r.1 := e.symm_apply_eq.mp h; simp [hb, he_inr] }
  ext v; rw [PMF.map_apply, tsum_fintype, ← E.sum_comp, Fintype.sum_prod_type]
  have hterm (f : A → X) : (∑ g : R → X, if v = (E (f, g)) ∘ ι then
      PMF.pi (fun _ : B ↦ p) (E (f, g)) else 0) =
      if v = f then PMF.pi (fun _ : A ↦ p) f else 0 := by
    simp_rw [show ∀ g : R → X, (E (f, g)) ∘ ι = f from fun g ↦ funext fun a ↦ by simp [E, he_inl]]
    by_cases hvf : v = f
    · simp only [hvf, ite_true]
      calc ∑ g : R → X, PMF.pi (fun _ : B ↦ p) (E (f, g))
          = ∑ g : R → X, PMF.pi (fun _ : A ↦ p) f * PMF.pi (fun _ : R ↦ p) g :=
            Finset.sum_congr rfl fun g _ ↦ by
              rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply, ← e.prod_comp, Fintype.prod_sum_type]
              congr 1 <;> refine Finset.prod_congr rfl fun x _ ↦ ?_ <;> simp [E]
        _ = PMF.pi (fun _ : A ↦ p) f := by
            rw [← Finset.mul_sum, show ∑ g : R → X, PMF.pi (fun _ : R ↦ p) g = 1 from by
              simpa [tsum_fintype] using (PMF.pi (fun _ : R ↦ p)).tsum_coe, mul_one]
    · simp [hvf]
  trans ∑ f : A → X, if v = f then PMF.pi (fun _ : A ↦ p) f else 0
  · exact Finset.sum_congr rfl fun f _ ↦ by convert hterm f
  · rw [Finset.sum_eq_single v (fun f _ hfv ↦ by simp [hfv.symm]) (by simp)]; simp

private lemma sum_indicator_subblockSuffix {m k : ℕ} (pU : PMF (ZMod 2)) (s : Fin (m + 1))
    (E : Set (Fin ((m + 1 - s.1) * k) → ZMod 2)) :
    (∑ u : Fin ((m + 1) * k) → ZMod 2,
        ((fun u ↦ subblockSuffix u s) ⁻¹' E).indicator
          (fun u ↦ (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal) u) =
      ∑ v : Fin ((m + 1 - s.1) * k) → ZMod 2,
        E.indicator (fun v ↦ (PMF.pi (fun _ : Fin ((m + 1 - s.1) * k) ↦ pU) v).toReal) v := by
  classical
  let ι : Fin ((m + 1 - s.1) * k) → Fin ((m + 1) * k) := fun idx ↦
    let p := finProdFinEquiv.symm idx; finProdFinEquiv (⟨s.1 + p.1.1, by omega⟩, p.2)
  have hι : Function.Injective ι := fun _ _ h ↦ by
    have hpair := Prod.ext_iff.mp (finProdFinEquiv.injective h)
    exact finProdFinEquiv.symm.injective
      (Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Fin.val hpair.1))) hpair.2)
  have hmap := pmf_pi_comp_injective_map pU ι hι
  rw [show (fun u : Fin ((m + 1) * k) → ZMod 2 ↦ subblockSuffix u s) = (· ∘ ι) from rfl,
    ← Finset.sum_fiberwise_of_maps_to (g := (· ∘ ι)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ E
  · have hfib : (∑ u ∈ Finset.univ.filter (fun u ↦ u ∘ ι = v),
        (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal) =
        (PMF.pi (fun _ : Fin ((m + 1 - s.1) * k) ↦ pU) v).toReal := by
      rw [← ENNReal.toReal_sum fun _ _ ↦ (PMF.pi _).apply_ne_top _]; congr 1
      have hv' := congrArg (fun μ : PMF (Fin ((m + 1 - s.1) * k) → ZMod 2) ↦ μ v) hmap
      rw [PMF.map_apply, tsum_fintype] at hv'; simp_rw [eq_comm (a := v)] at hv'
      rwa [← Finset.sum_filter] at hv'
    rw [Set.indicator_of_mem hv, ← hfib]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [Set.indicator_of_mem]; change u ∘ ι ∈ E; rwa [(Finset.mem_filter.mp hu).2]
  · rw [Set.indicator_of_notMem hv]
    exact Finset.sum_eq_zero fun u hu ↦ by
      rw [Set.indicator_of_notMem]; change u ∘ ι ∉ E; rwa [(Finset.mem_filter.mp hu).2]

/-- Exponential vanishing of the complement of `suffixTypicalList` as `m → ∞`. -/
theorem tendsto_suffixTypicalList_compl_zero {k : ℕ} (hk : 0 < k) (pU : PMF (ZMod 2))
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun m : ℕ ↦ ∑ u : Fin ((m + 1) * k) → ZMod 2,
        (suffixTypicalList m k pU δ ⌊Real.sqrt (m + 1)⌋₊)ᶜ.indicator
          (fun u ↦ (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal) u)
      Filter.atTop (nhds 0) := by
  classical
  obtain ⟨c, hc, hbound⟩ := exists_exp_bound_weakTypicalSet_compl pU hδ
  have hupper (m : ℕ) : (∑ u : Fin ((m + 1) * k) → ZMod 2,
        (suffixTypicalList m k pU δ ⌊Real.sqrt (m + 1)⌋₊)ᶜ.indicator
          (fun u ↦ (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal) u) ≤
      2 * Real.exp c * ((m : ℝ) + 1) * Real.exp (-c * Real.sqrt ((m : ℝ) + 1)) := by
    let T := ⌊Real.sqrt (m + 1)⌋₊
    let w : (Fin ((m + 1) * k) → ZMod 2) → ℝ :=
      fun u ↦ (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal
    let S_bad : Finset (Fin (m + 1)) := Finset.univ.filter fun s ↦ T ≤ m + 1 - s.1
    have hpt (u) : (suffixTypicalList m k pU δ T)ᶜ.indicator w u ≤ ∑ s ∈ S_bad, ((fun u ↦
        subblockSuffix u s) ⁻¹' (weakTypicalSet ((m + 1 - s.1) * k) pU δ)ᶜ).indicator w u := by
      by_cases hu : u ∈ suffixTypicalList m k pU δ T
      · rw [Set.indicator_of_notMem (not_not.mpr hu)]
        exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
      · rw [Set.indicator_of_mem hu]; rw [mem_suffixTypicalList_iff] at hu; push Not at hu
        obtain ⟨s, hsT, hns⟩ := hu
        exact (Set.indicator_of_mem hns (f := w)).symm.trans_le (Finset.single_le_sum
          (f := fun s : Fin (m + 1) ↦ ((fun u ↦ subblockSuffix u s) ⁻¹'
            (weakTypicalSet ((m + 1 - s.1) * k) pU δ)ᶜ).indicator w u)
          (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsT⟩))
    have hexp_le : Real.exp (-c * (T : ℝ)) ≤
        Real.exp c * Real.exp (-c * Real.sqrt ((m : ℝ) + 1)) := by
      have hT_gt : Real.sqrt ((m : ℝ) + 1) - 1 < (T : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt ((m : ℝ) + 1)); dsimp [T] at this ⊢; linarith
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hS_le : (S_bad.card : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
    calc (∑ u, (suffixTypicalList m k pU δ T)ᶜ.indicator w u)
        ≤ ∑ u, ∑ s ∈ S_bad, ((fun u ↦ subblockSuffix u s) ⁻¹'
            (weakTypicalSet ((m + 1 - s.1) * k) pU δ)ᶜ).indicator w u :=
          Finset.sum_le_sum fun u _ ↦ hpt u
      _ = ∑ s ∈ S_bad, ∑ v, (weakTypicalSet ((m + 1 - s.1) * k) pU δ)ᶜ.indicator
            (fun v ↦ (PMF.pi (fun _ : Fin ((m + 1 - s.1) * k) ↦ pU) v).toReal) v := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ sum_indicator_subblockSuffix pU s _
      _ ≤ ∑ s ∈ S_bad, 2 * Real.exp (-c * (T : ℝ)) :=
          Finset.sum_le_sum fun s hs ↦ by
            have hb := hbound ((m + 1 - s.1) * k); rw [Nat.cast_mul] at hb
            refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
            have hTk : (T : ℝ) ≤ (((m + 1 - s.1) * k : ℕ) : ℝ) := Nat.cast_le.mpr
              ((Finset.mem_filter.mp hs).2.trans (Nat.le_mul_of_pos_right _ hk))
            rw [Nat.cast_mul] at hTk
            linarith [mul_le_mul_of_nonneg_left hTk hc.le]
      _ = (S_bad.card : ℝ) * (2 * Real.exp (-c * (T : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) + 1) * (2 * (Real.exp c * Real.exp (-c * Real.sqrt ((m : ℝ) + 1)))) :=
          mul_le_mul hS_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity)
            (by positivity)
      _ = 2 * Real.exp c * ((m : ℝ) + 1) * Real.exp (-c * Real.sqrt ((m : ℝ) + 1)) := by ring
  have hsqrt_top : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) + 1))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _) hupper
    (squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) (by
      simpa using ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop
        (hsqrt_top.const_mul_atTop (pow_pos hc 3))).const_mul (2 * Real.exp c)))
  set s := Real.sqrt ((m : ℝ) + 1)
  have hexp : (c * s) ^ 3 / 6 ≤ Real.exp (c * s) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c * s)
      (mul_nonneg hc.le (Real.sqrt_nonneg _)) 3
  have hpoly : ((m : ℝ) + 1) * Real.exp (-c * s) ≤ 6 / (c ^ 3 * s) := by
    rw [show -c * s = -(c * s) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀
      (Real.exp_pos _) (mul_pos (pow_pos hc 3) (Real.sqrt_pos.mpr (by positivity)))]
    calc ((m : ℝ) + 1) * (c ^ 3 * s) = s ^ 2 * (c ^ 3 * s) := by
          rw [Real.sq_sqrt (by positivity)]
      _ = 6 * ((c * s) ^ 3 / 6) := by ring
      _ ≤ 6 * Real.exp (c * s) := mul_le_mul_of_nonneg_left hexp (by norm_num)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoly (by positivity)

private lemma subblockJoin_eq_of_suffix_eq {m k : ℕ} {s : Fin (m + 1)}
    {u₁ u₂ : Fin ((m + 1) * k) → ZMod 2}
    (hpre : ∀ i : Fin (m + 1), i.1 < s.1 → subblockSplit u₁ i = subblockSplit u₂ i)
    (hsuf : subblockSuffix u₁ s = subblockSuffix u₂ s) : u₁ = u₂ := by
  rw [← subblockJoin_subblockSplit u₁, ← subblockJoin_subblockSplit u₂]
  congr 1; funext i; by_cases hi : i.1 < s.1
  · exact hpre i hi
  · ext a
    have hpt := congrFun hsuf (finProdFinEquiv (⟨i.1 - s.1, by omega⟩, a))
    rw [subblockSuffix_apply_finProd, subblockSuffix_apply_finProd] at hpt
    have hid : (⟨s.1 + (i.1 - s.1), by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
    simpa [subblockSplit_apply, hid] using hpt

/-- Prefix-fiber cardinality bound for `suffixTypicalList`. -/
theorem card_suffixTypicalList_prefix_fiber_le {m k : ℕ} (pU : PMF (ZMod 2)) (δ : ℝ) (T : ℕ)
    (τ : Fin (m + 1)) (hT : T ≤ m - τ.1) (h : Fin (τ.1 + 1) → Fin k → ZMod 2) :
    (Nat.card {u ∈ suffixTypicalList m k pU δ T | ∀ i : Fin (τ.1 + 1),
        subblockSplit u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt τ.isLt)⟩ = h i} :
        ℝ) ≤ (2 : ℝ) ^ (((m - τ.1) * k : ℝ) * (pmfEntropyBase 2 pU + δ)) := by
  let S := {u ∈ suffixTypicalList m k pU δ T | ∀ i : Fin (τ.1 + 1),
    subblockSplit u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt τ.isLt)⟩ = h i}
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp τ.isLt) with hτm | hτm
  · have hsub : S.Subsingleton := fun u₁ hu₁ u₂ hu₂ ↦ by
      rw [← subblockJoin_subblockSplit u₁, ← subblockJoin_subblockSplit u₂]
      exact congrArg subblockJoin (funext fun i ↦
        (hu₁.2 ⟨i.1, by omega⟩).trans (hu₂.2 ⟨i.1, by omega⟩).symm)
    rw [show (2 : ℝ) ^ (((m - τ.1) * k : ℝ) * (pmfEntropyBase 2 pU + δ)) = 1 by simp [hτm]]
    exact_mod_cast (Nat.card_le_card_of_injective (fun _ : S ↦ ())
      fun a b _ ↦ Subtype.ext (hsub a.2 b.2)).trans (by simp)
  · let s : Fin (m + 1) := ⟨τ.1 + 1, by omega⟩
    have hm_eq : m + 1 - s.1 = m - τ.1 := by dsimp [s]; omega
    let f : S → weakTypicalSet ((m + 1 - s.1) * k) pU δ :=
      fun ⟨u, hu⟩ ↦ ⟨subblockSuffix u s, (mem_suffixTypicalList_iff.mp hu.1) s (hm_eq ▸ hT)⟩
    have hf_inj : Function.Injective f := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hfeq ↦ Subtype.ext
      (subblockJoin_eq_of_suffix_eq (fun i hi ↦ (hu₁.2 ⟨i.1, hi⟩).trans (hu₂.2 ⟨i.1, hi⟩).symm)
        (congrArg Subtype.val hfeq))
    calc (Nat.card S : ℝ)
        ≤ (Nat.card (weakTypicalSet ((m + 1 - s.1) * k) pU δ) : ℝ) := by
          exact_mod_cast Nat.card_le_card_of_injective f hf_inj
      _ ≤ (2 : ℝ) ^ ((((m + 1 - s.1) * k : ℕ) : ℝ) * (pmfEntropyBase 2 pU + δ)) :=
          card_weakTypicalSet_le ((m + 1 - s.1) * k) pU δ
      _ = (2 : ℝ) ^ (((m - τ.1) * k : ℝ) * (pmfEntropyBase 2 pU + δ)) := by
          rw [hm_eq, Nat.cast_mul, Nat.cast_sub (Nat.lt_succ_iff.mp τ.isLt)]

/-- Total cardinality upper bound on `suffixTypicalList` when `T ≤ m + 1`. -/
theorem card_suffixTypicalList_le {m k : ℕ} (pU : PMF (ZMod 2)) (δ : ℝ) {T : ℕ}
    (hT : T ≤ m + 1) :
    (Nat.card (suffixTypicalList m k pU δ T) : ℝ) ≤
      (2 : ℝ) ^ (((m + 1) * k : ℝ) * (pmfEntropyBase 2 pU + δ)) := by
  let s₀ : Fin (m + 1) := 0
  have hs₀ : m + 1 - s₀.1 = m + 1 := by simp [s₀]
  let f : suffixTypicalList m k pU δ T → weakTypicalSet ((m + 1 - s₀.1) * k) pU δ :=
    fun ⟨u, hu⟩ ↦
      ⟨subblockSuffix u s₀, (mem_suffixTypicalList_iff.mp hu) s₀ (by rw [hs₀]; exact hT)⟩
  have hf_inj : Function.Injective f := fun ⟨u₁, _⟩ ⟨u₂, _⟩ hfeq ↦ Subtype.ext
    (subblockJoin_eq_of_suffix_eq (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (congrArg Subtype.val hfeq))
  calc (Nat.card (suffixTypicalList m k pU δ T) : ℝ)
      ≤ (Nat.card (weakTypicalSet ((m + 1 - s₀.1) * k) pU δ) : ℝ) := by
        exact_mod_cast Nat.card_le_card_of_injective f hf_inj
    _ ≤ (2 : ℝ) ^ ((((m + 1 - s₀.1) * k : ℕ) : ℝ) * (pmfEntropyBase 2 pU + δ)) :=
        card_weakTypicalSet_le ((m + 1 - s₀.1) * k) pU δ
    _ = (2 : ℝ) ^ (((m + 1) * k : ℝ) * (pmfEntropyBase 2 pU + δ)) := by
        rw [hs₀, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

end TypicalityAndSuffixList

end Papers.arxiv_2402_13603

end

