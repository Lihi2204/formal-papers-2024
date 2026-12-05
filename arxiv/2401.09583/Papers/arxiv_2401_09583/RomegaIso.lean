module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.DistributionalIso.OrthogonalFactor
public import Papers.arxiv_2401_09583.BrsSpaces
public import Papers.arxiv_2401_09583.RomegaDefs

import Mathlib.Probability.Independence.Integration

/-!
# Distributional Identifications of `R_n^p`, `R_ω^p`, and `R_ω^{p,0}`

This module formalizes the distributional identifications of the Bourgain–Rosenthal–Schechtman
spaces `R_n^p`, `R_ω^p`, and `R_ω^{p,0}` (Remarks 4.5 and 4.7 of `arXiv:2401.09583`) under standard
Lean axioms, together with the level-slice summation helpers `DOmegaIdx.levelFinset`:
- `brsSubmodule_nat_distributionalIso`: distributional isomorphism `R_n^p ≃ L_p^n`,
- `brsSubmodule_omega0_distributionalIso`: distributional isomorphism `R_ω^p ≃ romegaSubspace p`,
- `romegaSubspace_inf_lpMeanZero`: `romegaSubspace p ⊓ lpMeanZero p volume = romegaZeroSubspace p`,
- `romegaZeroSubspace_distributionalIso_indepSum`: distributional isomorphism
  `R_ω^{p,0} ≃ (∑_{n ≥ 1} L_p^{n,0})_{Ind,p}`,
- `DOmegaIdx.levelFinset` and `DOmegaIdx.hasSum_levelFinset_of_unconditional`.

## Source correspondence

Formalizes Remark 4.5 and Remark 4.7 of `arXiv:2401.09583`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal Ordinal Cardinal

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Distributional Identifications of `R_n^p` and `R_ω^p` (Remark 4.5) -/

section Remark45

private def splitUnitInterval (z : unitInterval × Bool) : unitInterval :=
  if z.2 then
    ⟨((z.1 : ℝ) + 1) / 2, by
      have h0 : (0 : ℝ) ≤ z.1 := z.1.2.1
      have h1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
      constructor <;> linarith⟩
  else
    ⟨(z.1 : ℝ) / 2, by
      have h0 : (0 : ℝ) ≤ z.1 := z.1.2.1
      have h1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
      constructor <;> linarith⟩

private lemma splitUnitInterval_false (t : unitInterval) :
    (splitUnitInterval (t, false) : ℝ) = (t : ℝ) / 2 := rfl

private lemma splitUnitInterval_true (t : unitInterval) :
    (splitUnitInterval (t, true) : ℝ) = ((t : ℝ) + 1) / 2 := rfl

private lemma measurable_splitUnitInterval : Measurable splitUnitInterval := by
  have h1 : Measurable (fun z : unitInterval × Bool ↦
      (⟨((z.1 : ℝ) + 1) / 2, by
        have h0 : (0 : ℝ) ≤ z.1 := z.1.2.1
        have h1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
        constructor <;> linarith⟩ : unitInterval)) :=
    ((measurable_subtype_coe.comp measurable_fst).add measurable_const).div_const 2 |>.subtype_mk
  have h0 : Measurable (fun z : unitInterval × Bool ↦
      (⟨(z.1 : ℝ) / 2, by
        have h0 : (0 : ℝ) ≤ z.1 := z.1.2.1
        have h1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
        constructor <;> linarith⟩ : unitInterval)) :=
    ((measurable_subtype_coe.comp measurable_fst).div_const 2).subtype_mk
  exact Measurable.ite (measurable_snd (measurableSet_singleton true)) h1 h0

private lemma measurePreserving_splitUnitInterval :
    MeasurePreserving splitUnitInterval
      ((volume : Measure unitInterval).prod fairBoolMeasure)
      (volume : Measure unitInterval) := by
  refine ⟨measurable_splitUnitInterval, ?_⟩
  refine Measure.ext_of_Iic (μ := Measure.map splitUnitInterval
      ((volume : Measure unitInterval).prod fairBoolMeasure))
    (ν := (volume : Measure unitInterval)) fun a ↦ ?_
  have hs : MeasurableSet (splitUnitInterval ⁻¹' Set.Iic a) :=
    measurable_splitUnitInterval measurableSet_Iic
  rw [Measure.map_apply measurable_splitUnitInterval measurableSet_Iic,
    prod_fairBoolMeasure_eq]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
  have hm0 : Measurable fun t : unitInterval ↦ (t, false) := measurable_id.prodMk measurable_const
  have hm1 : Measurable fun t : unitInterval ↦ (t, true) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm0 hs, Measure.map_apply hm1 hs]
  have hvol_Iic : ∀ x : unitInterval, (volume : Measure unitInterval) (Set.Iic x) =
      ENNReal.ofReal (x : ℝ) := fun x ↦ unitInterval.volume_Iic x
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  rw [hvol_Iic a]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  by_cases ha : (a : ℝ) ≤ 1 / 2
  · have hpre0 : (fun t : unitInterval ↦ (t, false)) ⁻¹' (splitUnitInterval ⁻¹' Set.Iic a) =
        Set.Iic ⟨2 * (a : ℝ), by constructor <;> linarith⟩ := by
      ext t; simp only [Set.mem_preimage, Set.mem_Iic]
      change (splitUnitInterval (t, false) : ℝ) ≤ (a : ℝ) ↔ (t : ℝ) ≤ 2 * (a : ℝ)
      rw [splitUnitInterval_false]; constructor <;> intro h <;> linarith
    have hpre1 : (fun t : unitInterval ↦ (t, true)) ⁻¹' (splitUnitInterval ⁻¹' Set.Iic a) ⊆
        ({(0 : unitInterval)} : Set unitInterval) := by
      intro t ht
      change (splitUnitInterval (t, true) : ℝ) ≤ (a : ℝ) at ht
      rw [splitUnitInterval_true] at ht
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have : (t : ℝ) = 0 := by linarith
      exact Set.mem_singleton_iff.mpr (Subtype.ext this)
    have hvol1 : (volume : Measure unitInterval)
        ((fun t : unitInterval ↦ (t, true)) ⁻¹' (splitUnitInterval ⁻¹' Set.Iic a)) = 0 :=
      measure_mono_null hpre1 (by simp)
    rw [hpre0, hvol_Iic, hvol1, mul_zero, add_zero]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  · push Not at ha
    have hpre0 : (fun t : unitInterval ↦ (t, false)) ⁻¹' (splitUnitInterval ⁻¹' Set.Iic a) =
        Set.univ := by
      ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      change (splitUnitInterval (t, false) : ℝ) ≤ (a : ℝ)
      rw [splitUnitInterval_false]; have := t.2.2; linarith
    have hpre1 : (fun t : unitInterval ↦ (t, true)) ⁻¹' (splitUnitInterval ⁻¹' Set.Iic a) =
        Set.Iic ⟨2 * (a : ℝ) - 1, by constructor <;> linarith⟩ := by
      ext t; simp only [Set.mem_preimage, Set.mem_Iic]
      change (splitUnitInterval (t, true) : ℝ) ≤ (a : ℝ) ↔ (t : ℝ) ≤ 2 * (a : ℝ) - 1
      rw [splitUnitInterval_true]; constructor <;> intro h <;> linarith
    rw [hpre0, hpre1, measure_univ, mul_one, hvol_Iic]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by linarith)]
    congr 1; ring

private lemma cellIdx_splitUnitInterval_false {k : ℕ} {t : unitInterval} (ht : (t : ℝ) < 1) :
    cellIdx (2 ^ (k + 1)) (splitUnitInterval (t, false)) = cellIdx (2 ^ k) t := by
  set i := cellIdx (2 ^ k) t
  have hi : i < 2 ^ k := cellIdx_lt (Nat.two_pow_pos k) t
  have hlo : (i : ℝ) / (2 ^ k : ℕ) ≤ (t : ℝ) := cellIdx_div_le (2 ^ k) t
  have hhi : (t : ℝ) < ((i : ℝ) + 1) / (2 ^ k : ℕ) := by
    by_cases hlast : i + 1 < 2 ^ k
    · exact ((cellIdx_eq_iff_of_succ_lt hlast t).mp rfl).2
    · have hi_eq : i + 1 = 2 ^ k := by omega
      have : ((i : ℝ) + 1) / (2 ^ k : ℕ) = 1 := by
        rw [← Nat.cast_add_one, hi_eq, div_self (by positivity)]
      linarith
  have hsucc : i + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [cellIdx_eq_iff_of_succ_lt hsucc, splitUnitInterval_false]
  have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * 2 := by
    rw [pow_succ, Nat.cast_mul]; ring
  rw [hpow]
  constructor
  · rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right hlo (by norm_num)
  · rw [div_mul_eq_div_div]; exact div_lt_div_of_pos_right hhi (by norm_num)

private lemma cellIdx_splitUnitInterval_true (k : ℕ) (t : unitInterval) :
    cellIdx (2 ^ (k + 1)) (splitUnitInterval (t, true)) = 2 ^ k + cellIdx (2 ^ k) t := by
  set i := cellIdx (2 ^ k) t
  have hi : i < 2 ^ k := cellIdx_lt (Nat.two_pow_pos k) t
  have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
    rw [pow_succ, Nat.cast_mul]; ring
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  by_cases hlast : i + 1 < 2 ^ k
  · have hrange := (cellIdx_eq_iff_of_succ_lt hlast t).mp rfl
    have hsucc : (2 ^ k + i) + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
    rw [cellIdx_eq_iff_of_succ_lt hsucc, splitUnitInterval_true, hpow]
    have h1 : (i : ℝ) ≤ (t : ℝ) * ((2 ^ k : ℕ) : ℝ) := (div_le_iff₀ hpos).mp hrange.1
    have h2 : (t : ℝ) * ((2 ^ k : ℕ) : ℝ) < (i : ℝ) + 1 := (lt_div_iff₀ hpos).mp hrange.2
    push_cast at h1 h2 ⊢
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · have hi_eq : i = 2 ^ k - 1 := by omega
    have hge : ((2 ^ k - 1 : ℕ) : ℝ) / (2 ^ k : ℕ) ≤ (t : ℝ) :=
      (cellIdx_eq_sub_one_iff (Nat.two_pow_pos k) t).mp hi_eq
    have hsum : 2 ^ k + i = 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
    rw [hsum, cellIdx_eq_sub_one_iff (Nat.two_pow_pos (k + 1)), splitUnitInterval_true, hpow]
    have hcast1 : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) - 1 := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub this, Nat.cast_one, hpow]
    have hcast2 : ((2 ^ k - 1 : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) - 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast1]
    rw [hcast2, div_le_iff₀ hpos] at hge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

private def dyadicLeftLift (I : DyadicIdx) : DyadicIdx :=
  ⟨I.level + 1, I.pos, by have := I.pos_lt; rw [pow_succ]; omega⟩

private def dyadicRightLift (I : DyadicIdx) : DyadicIdx :=
  ⟨I.level + 1, 2 ^ I.level + I.pos, by have := I.pos_lt; rw [pow_succ]; omega⟩

private lemma mem_toSet_dyadicLeftLift_split_false (I : DyadicIdx) {t : unitInterval}
    (ht : (t : ℝ) < 1) :
    splitUnitInterval (t, false) ∈ (dyadicLeftLift I).toSet ↔ t ∈ I.toSet := by
  rw [DyadicIdx.mem_toSet_iff_cellIdx, DyadicIdx.mem_toSet_iff_cellIdx]
  change cellIdx (2 ^ (I.level + 1)) (splitUnitInterval (t, false)) = I.pos ↔
    cellIdx (2 ^ I.level) t = I.pos
  rw [cellIdx_splitUnitInterval_false ht]

private lemma not_mem_toSet_dyadicLeftLift_split_true (I : DyadicIdx) (t : unitInterval) :
    splitUnitInterval (t, true) ∉ (dyadicLeftLift I).toSet := by
  rw [DyadicIdx.mem_toSet_iff_cellIdx]
  change cellIdx (2 ^ (I.level + 1)) (splitUnitInterval (t, true)) ≠ I.pos
  rw [cellIdx_splitUnitInterval_true]
  have := I.pos_lt; omega

private lemma not_mem_toSet_dyadicRightLift_split_false (I : DyadicIdx) {t : unitInterval}
    (ht : (t : ℝ) < 1) :
    splitUnitInterval (t, false) ∉ (dyadicRightLift I).toSet := by
  rw [DyadicIdx.mem_toSet_iff_cellIdx]
  change cellIdx (2 ^ (I.level + 1)) (splitUnitInterval (t, false)) ≠ 2 ^ I.level + I.pos
  rw [cellIdx_splitUnitInterval_false ht]
  have := cellIdx_lt (Nat.two_pow_pos I.level) t; omega

private lemma mem_toSet_dyadicRightLift_split_true (I : DyadicIdx) (t : unitInterval) :
    splitUnitInterval (t, true) ∈ (dyadicRightLift I).toSet ↔ t ∈ I.toSet := by
  rw [DyadicIdx.mem_toSet_iff_cellIdx, DyadicIdx.mem_toSet_iff_cellIdx]
  change cellIdx (2 ^ (I.level + 1)) (splitUnitInterval (t, true)) = 2 ^ I.level + I.pos ↔
    cellIdx (2 ^ I.level) t = I.pos
  rw [cellIdx_splitUnitInterval_true]
  exact Nat.add_left_cancel_iff

private lemma haarFun_dyadicLeftLift_split_false (I : DyadicIdx) {t : unitInterval}
    (ht : (t : ℝ) < 1) :
    (dyadicLeftLift I).haarFun (splitUnitInterval (t, false)) = I.haarFun t := by
  classical
  rw [DyadicIdx.haarFun_eq_indicator_sub, DyadicIdx.haarFun_eq_indicator_sub,
    Pi.sub_apply, Pi.sub_apply]
  have hL : (dyadicLeftLift I).left = dyadicLeftLift I.left :=
    DyadicIdx.ext (by simp [dyadicLeftLift]) (by simp [dyadicLeftLift])
  have hR : (dyadicLeftLift I).right = dyadicLeftLift I.right :=
    DyadicIdx.ext (by simp [dyadicLeftLift]) (by simp [dyadicLeftLift])
  rw [hL, hR, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply,
    Pi.one_apply, Pi.one_apply, mem_toSet_dyadicLeftLift_split_false I.left ht,
    mem_toSet_dyadicLeftLift_split_false I.right ht]

private lemma haarFun_dyadicLeftLift_split_true (I : DyadicIdx) (t : unitInterval) :
    (dyadicLeftLift I).haarFun (splitUnitInterval (t, true)) = 0 :=
  (dyadicLeftLift I).haarFun_eq_zero_of_notMem (not_mem_toSet_dyadicLeftLift_split_true I t)

private lemma haarFun_dyadicRightLift_split_false (I : DyadicIdx) {t : unitInterval}
    (ht : (t : ℝ) < 1) :
    (dyadicRightLift I).haarFun (splitUnitInterval (t, false)) = 0 :=
  (dyadicRightLift I).haarFun_eq_zero_of_notMem (not_mem_toSet_dyadicRightLift_split_false I ht)

private lemma haarFun_dyadicRightLift_split_true (I : DyadicIdx) (t : unitInterval) :
    (dyadicRightLift I).haarFun (splitUnitInterval (t, true)) = I.haarFun t := by
  classical
  rw [DyadicIdx.haarFun_eq_indicator_sub, DyadicIdx.haarFun_eq_indicator_sub,
    Pi.sub_apply, Pi.sub_apply]
  have hL : (dyadicRightLift I).left = dyadicRightLift I.left :=
    DyadicIdx.ext (by simp [dyadicRightLift]) (by simp [dyadicRightLift, pow_succ]; ring)
  have hR : (dyadicRightLift I).right = dyadicRightLift I.right :=
    DyadicIdx.ext (by simp [dyadicRightLift]) (by simp [dyadicRightLift, pow_succ]; ring)
  rw [hL, hR, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply,
    Pi.one_apply, Pi.one_apply, mem_toSet_dyadicRightLift_split_true I.left t,
    mem_toSet_dyadicRightLift_split_true I.right t]

private lemma haarFun_root_split_false {t : unitInterval} (ht : (t : ℝ) < 1) :
    DyadicIdx.root.haarFun (splitUnitInterval (t, false)) = 1 := by
  apply DyadicIdx.haarFun_eq_one_of_mem_left
  have hL : DyadicIdx.root.left = dyadicLeftLift DyadicIdx.root :=
    DyadicIdx.ext (by simp [dyadicLeftLift]) (by simp [dyadicLeftLift])
  rw [hL, mem_toSet_dyadicLeftLift_split_false DyadicIdx.root ht,
    DyadicIdx.mem_toSet_iff_cellIdx, DyadicIdx.root_level, DyadicIdx.root_pos, pow_zero]
  have := cellIdx_lt Nat.one_pos t; omega

private lemma haarFun_root_split_true (t : unitInterval) :
    DyadicIdx.root.haarFun (splitUnitInterval (t, true)) = -1 := by
  apply DyadicIdx.haarFun_eq_neg_one_of_mem_right
  have hR : DyadicIdx.root.right = dyadicRightLift DyadicIdx.root :=
    DyadicIdx.ext (by simp [dyadicRightLift]) (by simp [dyadicRightLift])
  rw [hR, mem_toSet_dyadicRightLift_split_true DyadicIdx.root t,
    DyadicIdx.mem_toSet_iff_cellIdx, DyadicIdx.root_level, DyadicIdx.root_pos, pow_zero]
  have := cellIdx_lt Nat.one_pos t; omega

private lemma ae_lt_one_unitInterval : ∀ᵐ t : unitInterval ∂volume, (t : ℝ) < 1 := by
  have hae : ∀ᵐ t : unitInterval ∂volume, t ≠ (1 : unitInterval) := by
    rw [ae_iff]; simp
  exact hae.mono fun t ht ↦ lt_of_le_of_ne t.2.2 (fun h ↦ ht (Subtype.ext h))

private lemma ae_iff_prod_fairBool {P : unitInterval × Bool → Prop} :
    (∀ᵐ z ∂((volume : Measure unitInterval).prod fairBoolMeasure), P z) ↔
      (∀ᵐ t ∂volume, P (t, false)) ∧ (∀ᵐ t ∂volume, P (t, true)) := by
  rw [prod_fairBoolMeasure_eq, ae_add_measure_iff]
  have hhalf : ∀ e : Bool,
      (∀ᵐ z ∂((1 / 2 : ℝ≥0∞) • Measure.map (fun t : unitInterval ↦ (t, e)) volume), P z) ↔
        ∀ᵐ t ∂volume, P (t, e) := fun e ↦ by
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
      eq_false (show (1 / 2 : ℝ≥0∞) ≠ 0 by norm_num), false_or, ← ae_iff]
    have hm : MeasurableEmbedding (fun t : unitInterval ↦ (t, e)) :=
      { injective := fun _ _ h ↦ (Prod.ext_iff.mp h).1
        measurable := measurable_id.prodMk measurable_const
        measurableSet_image' := fun s hs ↦ by
          have heq : (fun t : unitInterval ↦ (t, e)) '' s = s ×ˢ {e} := by
            ext ⟨t, b⟩
            simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq]
            exact ⟨fun ⟨u, hu, hut, hub⟩ ↦ ⟨hut ▸ hu, hub.symm⟩,
              fun ⟨ht, hb⟩ ↦ ⟨t, ht, rfl, hb.symm⟩⟩
          rw [heq]; exact hs.prod (measurableSet_singleton e) }
    exact hm.ae_map_iff
  exact and_congr (hhalf false) (hhalf true)

private lemma coeFn_haarConstLp_ae (p : ℝ≥0∞) :
    (haarConstLp p : unitInterval → ℝ) =ᵐ[volume] fun _ ↦ 1 :=
  ((memLp_haarFun p 0).coeFn_toLp).trans (ae_of_all _ fun _ ↦ by simp [haarFun_zero])

private lemma comp_splitUnitInterval_haarConstLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ splitUnitInterval measurePreserving_splitUnitInterval
      (haarConstLp p) = disjointSumMap p volume (haarConstLp p, haarConstLp p) := by
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreserving (haarConstLp p) measurePreserving_splitUnitInterval
  have h2 := measurePreserving_splitUnitInterval.quasiMeasurePreserving.ae_eq_comp
    (coeFn_haarConstLp_ae p)
  have h3 := coeFn_disjointSumMap p volume (haarConstLp p, haarConstLp p)
  have h4 : ∀ᵐ z ∂((volume : Measure unitInterval).prod fairBoolMeasure),
      (haarConstLp p : unitInterval → ℝ) z.1 = 1 :=
    ae_iff_prod_fairBool.mpr ⟨coeFn_haarConstLp_ae p, coeFn_haarConstLp_ae p⟩
  filter_upwards [h1, h2, h3, h4] with z ha hb hc hd
  change ((Lp.compMeasurePreserving splitUnitInterval measurePreserving_splitUnitInterval)
    (haarConstLp p) : unitInterval × Bool → ℝ) z = _
  rw [ha, hb, hc]
  cases hzb : z.2 <;> simpa [hzb] using hd.symm

private lemma comp_splitUnitInterval_root (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ splitUnitInterval measurePreserving_splitUnitInterval
      (DyadicIdx.root.haarLp p) = disjointSumMap p volume (haarConstLp p, -haarConstLp p) := by
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreserving (DyadicIdx.root.haarLp p)
    measurePreserving_splitUnitInterval
  have h2 := measurePreserving_splitUnitInterval.quasiMeasurePreserving.ae_eq_comp
    (DyadicIdx.root.coeFn_haarLp p)
  have h3 := coeFn_disjointSumMap p volume (haarConstLp p, -haarConstLp p)
  have h4 : ∀ᵐ z ∂((volume : Measure unitInterval).prod fairBoolMeasure),
      DyadicIdx.root.haarFun (splitUnitInterval z) =
        if z.2 then ((-haarConstLp p : Lp ℝ p volume) : unitInterval → ℝ) z.1
        else (haarConstLp p : unitInterval → ℝ) z.1 := by
    refine ae_iff_prod_fairBool.mpr ⟨?_, ?_⟩
    · filter_upwards [ae_lt_one_unitInterval, coeFn_haarConstLp_ae p] with t ht hconst
      rw [haarFun_root_split_false ht, hconst]; simp
    · filter_upwards [Lp.coeFn_neg (haarConstLp p), coeFn_haarConstLp_ae p] with t hneg hconst
      rw [haarFun_root_split_true, hneg, Pi.neg_apply, hconst]; simp
  filter_upwards [h1, h2, h3, h4] with z ha hb hc hd
  change ((Lp.compMeasurePreserving splitUnitInterval measurePreserving_splitUnitInterval)
    (DyadicIdx.root.haarLp p) : unitInterval × Bool → ℝ) z = _
  rw [ha, hb, Function.comp_apply, hd, hc]

private lemma comp_splitUnitInterval_dyadicLeftLift (p : ℝ≥0∞) [Fact (1 ≤ p)] (I : DyadicIdx) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ splitUnitInterval measurePreserving_splitUnitInterval
      ((dyadicLeftLift I).haarLp p) = disjointSumMap p volume (I.haarLp p, 0) := by
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreserving ((dyadicLeftLift I).haarLp p)
    measurePreserving_splitUnitInterval
  have h2 := measurePreserving_splitUnitInterval.quasiMeasurePreserving.ae_eq_comp
    ((dyadicLeftLift I).coeFn_haarLp p)
  have h3 := coeFn_disjointSumMap p volume (I.haarLp p, (0 : Lp ℝ p volume))
  have h4 : ∀ᵐ z ∂((volume : Measure unitInterval).prod fairBoolMeasure),
      (dyadicLeftLift I).haarFun (splitUnitInterval z) =
        if z.2 then ((0 : Lp ℝ p volume) : unitInterval → ℝ) z.1
        else (I.haarLp p : unitInterval → ℝ) z.1 := by
    refine ae_iff_prod_fairBool.mpr ⟨?_, ?_⟩
    · filter_upwards [ae_lt_one_unitInterval, I.coeFn_haarLp p] with t ht hI
      rw [haarFun_dyadicLeftLift_split_false I ht, hI]; simp
    · filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure unitInterval)] with t h0
      rw [haarFun_dyadicLeftLift_split_true I t, h0]; simp
  filter_upwards [h1, h2, h3, h4] with z ha hb hc hd
  change ((Lp.compMeasurePreserving splitUnitInterval measurePreserving_splitUnitInterval)
    ((dyadicLeftLift I).haarLp p) : unitInterval × Bool → ℝ) z = _
  rw [ha, hb, Function.comp_apply, hd, hc]

private lemma comp_splitUnitInterval_dyadicRightLift (p : ℝ≥0∞) [Fact (1 ≤ p)] (I : DyadicIdx) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ splitUnitInterval measurePreserving_splitUnitInterval
      ((dyadicRightLift I).haarLp p) = disjointSumMap p volume (0, I.haarLp p) := by
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreserving ((dyadicRightLift I).haarLp p)
    measurePreserving_splitUnitInterval
  have h2 := measurePreserving_splitUnitInterval.quasiMeasurePreserving.ae_eq_comp
    ((dyadicRightLift I).coeFn_haarLp p)
  have h3 := coeFn_disjointSumMap p volume ((0 : Lp ℝ p volume), I.haarLp p)
  have h4 : ∀ᵐ z ∂((volume : Measure unitInterval).prod fairBoolMeasure),
      (dyadicRightLift I).haarFun (splitUnitInterval z) =
        if z.2 then (I.haarLp p : unitInterval → ℝ) z.1
        else ((0 : Lp ℝ p volume) : unitInterval → ℝ) z.1 := by
    refine ae_iff_prod_fairBool.mpr ⟨?_, ?_⟩
    · filter_upwards [ae_lt_one_unitInterval,
        Lp.coeFn_zero ℝ p (volume : Measure unitInterval)] with t ht h0
      rw [haarFun_dyadicRightLift_split_false I ht, h0]; simp
    · filter_upwards [I.coeFn_haarLp p] with t hI
      rw [haarFun_dyadicRightLift_split_true I t, hI]; simp
  filter_upwards [h1, h2, h3, h4] with z ha hb hc hd
  change ((Lp.compMeasurePreserving splitUnitInterval measurePreserving_splitUnitInterval)
    ((dyadicRightLift I).haarLp p) : unitInterval × Bool → ℝ) z = _
  rw [ha, hb, Function.comp_apply, hd, hc]

private def lpFinSuccDistributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    DistributionalIso p (disjointSum p volume (lpFin p n)) (lpFin p (n + 1)) := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ splitUnitInterval
    measurePreserving_splitUnitInterval (p := p)
  have hU_mem : ∀ f ∈ lpFin p (n + 1), U f ∈ disjointSum p volume (lpFin p n) := by
    have hle : lpFin p (n + 1) ≤ (disjointSum p volume (lpFin p n)).comap U.toLinearMap := by
      rw [lpFin_of_ne_zero p (Nat.succ_ne_zero n), Submodule.span_le]
      rintro _ (rfl | ⟨J, hJ, rfl⟩)
      · change U (haarConstLp p) ∈ disjointSum p volume (lpFin p n)
        rw [comp_splitUnitInterval_haarConstLp]
        have h1 : haarConstLp p ∈ lpFin p n := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rw [lpFin_zero]; exact Submodule.subset_span (Set.mem_singleton _)
          · rw [lpFin_of_ne_zero p hn.ne']; exact Submodule.subset_span (Or.inl rfl)
        exact disjointSumMap_mem_disjointSum p volume h1 h1
      · change U (J.haarLp p) ∈ disjointSum p volume (lpFin p n)
        rcases Nat.eq_zero_or_pos J.level with hlev | hlev
        · have hJroot : J = DyadicIdx.root := by
            have := J.pos_lt; rw [hlev, pow_zero] at this
            exact DyadicIdx.ext hlev (by simp only [DyadicIdx.root_pos]; omega)
          rw [hJroot, comp_splitUnitInterval_root]
          have h1 : haarConstLp p ∈ lpFin p n := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · rw [lpFin_zero]; exact Submodule.subset_span (Set.mem_singleton _)
            · rw [lpFin_of_ne_zero p hn.ne']; exact Submodule.subset_span (Or.inl rfl)
          exact disjointSumMap_mem_disjointSum p volume h1 (Submodule.neg_mem _ h1)
        · have hJlev : J.level ≤ n := by
            have h := Finset.mem_coe.mp hJ
            rw [Nat.succ_sub_one, mem_dyadicUpTo] at h; exact h
          have hn : 1 ≤ n := by omega
          by_cases hpos : J.pos < 2 ^ (J.level - 1)
          · let I : DyadicIdx := ⟨J.level - 1, J.pos, hpos⟩
            have hJeq : J = dyadicLeftLift I := by
              ext <;> simp [I, dyadicLeftLift]; omega
            have hImem : I ∈ dyadicUpTo (n - 1) := by
              rw [mem_dyadicUpTo]; change J.level - 1 ≤ n - 1; omega
            have hI_lp : I.haarLp p ∈ lpFin p n := by
              rw [lpFin_of_ne_zero p (by omega)]
              exact Submodule.subset_span (Or.inr ⟨I, Finset.mem_coe.mpr hImem, rfl⟩)
            rw [hJeq, comp_splitUnitInterval_dyadicLeftLift]
            exact disjointSumMap_mem_disjointSum p volume hI_lp (Submodule.zero_mem _)
          · let I : DyadicIdx := ⟨J.level - 1, J.pos - 2 ^ (J.level - 1), by
              have hlt := J.pos_lt
              have hpow : 2 ^ J.level = 2 ^ (J.level - 1) * 2 := by
                conv_lhs => rw [show J.level = (J.level - 1) + 1 by omega, pow_succ]
              omega⟩
            have hJeq : J = dyadicRightLift I := by
              ext
              · simp [I, dyadicRightLift]; omega
              · simp [I, dyadicRightLift]; omega
            have hImem : I ∈ dyadicUpTo (n - 1) := by
              rw [mem_dyadicUpTo]; change J.level - 1 ≤ n - 1; omega
            have hI_lp : I.haarLp p ∈ lpFin p n := by
              rw [lpFin_of_ne_zero p (by omega)]
              exact Submodule.subset_span (Or.inr ⟨I, Finset.mem_coe.mpr hImem, rfl⟩)
            rw [hJeq, comp_splitUnitInterval_dyadicRightLift]
            exact disjointSumMap_mem_disjointSum p volume (Submodule.zero_mem _) hI_lp
    exact fun f hf ↦ hle hf
  have hU_surj : ∀ g ∈ disjointSum p volume (lpFin p n), ∃ f ∈ lpFin p (n + 1), U f = g := by
    have h1_mem : haarConstLp p ∈ lpFin p (n + 1) := by
      rw [lpFin_of_ne_zero p (Nat.succ_ne_zero n)]; exact Submodule.subset_span (Or.inl rfl)
    have hroot_mem : DyadicIdx.root.haarLp p ∈ lpFin p (n + 1) := by
      rw [lpFin_of_ne_zero p (Nat.succ_ne_zero n)]
      exact Submodule.subset_span (Or.inr ⟨DyadicIdx.root,
        Finset.mem_coe.mpr (by rw [mem_dyadicUpTo]; exact Nat.zero_le _), rfl⟩)
    have hleft : ∀ b ∈ lpFin p n, ∃ f ∈ lpFin p (n + 1), U f = disjointSumMap p volume (b, 0) := by
      intro b hb
      let M : Submodule ℝ (Lp ℝ p volume) :=
        (Submodule.map U.toLinearMap (lpFin p (n + 1))).comap
          ((disjointSumMap p volume).toLinearMap.comp (LinearMap.inl ℝ _ _))
      suffices hle : lpFin p n ≤ M by
        obtain ⟨f, hf, hUf⟩ := hle hb
        exact ⟨f, hf, hUf⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [lpFin_zero, Submodule.span_le]
        rintro _ rfl
        refine ⟨(1 / 2 : ℝ) • (haarConstLp p + DyadicIdx.root.haarLp p),
          Submodule.smul_mem _ _ (Submodule.add_mem _ h1_mem hroot_mem), ?_⟩
        change U ((1 / 2 : ℝ) • (haarConstLp p + DyadicIdx.root.haarLp p)) =
          disjointSumMap p volume (haarConstLp p, 0)
        rw [map_smul, map_add, comp_splitUnitInterval_haarConstLp, comp_splitUnitInterval_root,
          ← map_add, ← map_smul]
        congr 1; ext1
        · change (1 / 2 : ℝ) • (haarConstLp p + haarConstLp p) = haarConstLp p
          rw [← two_smul ℝ, smul_smul]; norm_num
        · change (1 / 2 : ℝ) • (haarConstLp p + -haarConstLp p) = 0
          rw [add_neg_cancel, smul_zero]
      · rw [lpFin_of_ne_zero p hn.ne', Submodule.span_le]
        rintro _ (rfl | ⟨I, hI, rfl⟩)
        · refine ⟨(1 / 2 : ℝ) • (haarConstLp p + DyadicIdx.root.haarLp p),
            Submodule.smul_mem _ _ (Submodule.add_mem _ h1_mem hroot_mem), ?_⟩
          change U ((1 / 2 : ℝ) • (haarConstLp p + DyadicIdx.root.haarLp p)) =
            disjointSumMap p volume (haarConstLp p, 0)
          rw [map_smul, map_add, comp_splitUnitInterval_haarConstLp, comp_splitUnitInterval_root,
            ← map_add, ← map_smul]
          congr 1; ext1
          · change (1 / 2 : ℝ) • (haarConstLp p + haarConstLp p) = haarConstLp p
            rw [← two_smul ℝ, smul_smul]; norm_num
          · change (1 / 2 : ℝ) • (haarConstLp p + -haarConstLp p) = 0
            rw [add_neg_cancel, smul_zero]
        · refine ⟨(dyadicLeftLift I).haarLp p, ?_, comp_splitUnitInterval_dyadicLeftLift p I⟩
          rw [lpFin_of_ne_zero p (Nat.succ_ne_zero n)]
          refine Submodule.subset_span (Or.inr ⟨dyadicLeftLift I, Finset.mem_coe.mpr ?_, rfl⟩)
          rw [show n.succ - 1 = n from rfl, mem_dyadicUpTo]
          have hI' := mem_dyadicUpTo.mp (Finset.mem_coe.mp hI)
          change I.level + 1 ≤ n; omega
    have hright : ∀ b ∈ lpFin p n, ∃ f ∈ lpFin p (n + 1), U f = disjointSumMap p volume (0, b) := by
      intro b hb
      let M : Submodule ℝ (Lp ℝ p volume) :=
        (Submodule.map U.toLinearMap (lpFin p (n + 1))).comap
          ((disjointSumMap p volume).toLinearMap.comp (LinearMap.inr ℝ _ _))
      suffices hle : lpFin p n ≤ M by
        obtain ⟨f, hf, hUf⟩ := hle hb
        exact ⟨f, hf, hUf⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [lpFin_zero, Submodule.span_le]
        rintro _ rfl
        refine ⟨(1 / 2 : ℝ) • (haarConstLp p - DyadicIdx.root.haarLp p),
          Submodule.smul_mem _ _ (Submodule.sub_mem _ h1_mem hroot_mem), ?_⟩
        change U ((1 / 2 : ℝ) • (haarConstLp p - DyadicIdx.root.haarLp p)) =
          disjointSumMap p volume (0, haarConstLp p)
        rw [map_smul, map_sub, comp_splitUnitInterval_haarConstLp, comp_splitUnitInterval_root,
          ← map_sub, ← map_smul]
        congr 1; ext1
        · change (1 / 2 : ℝ) • (haarConstLp p - haarConstLp p) = 0
          rw [sub_self, smul_zero]
        · change (1 / 2 : ℝ) • (haarConstLp p - -haarConstLp p) = haarConstLp p
          rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
      · rw [lpFin_of_ne_zero p hn.ne', Submodule.span_le]
        rintro _ (rfl | ⟨I, hI, rfl⟩)
        · refine ⟨(1 / 2 : ℝ) • (haarConstLp p - DyadicIdx.root.haarLp p),
            Submodule.smul_mem _ _ (Submodule.sub_mem _ h1_mem hroot_mem), ?_⟩
          change U ((1 / 2 : ℝ) • (haarConstLp p - DyadicIdx.root.haarLp p)) =
            disjointSumMap p volume (0, haarConstLp p)
          rw [map_smul, map_sub, comp_splitUnitInterval_haarConstLp, comp_splitUnitInterval_root,
            ← map_sub, ← map_smul]
          congr 1; ext1
          · change (1 / 2 : ℝ) • (haarConstLp p - haarConstLp p) = 0
            rw [sub_self, smul_zero]
          · change (1 / 2 : ℝ) • (haarConstLp p - -haarConstLp p) = haarConstLp p
            rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
        · refine ⟨(dyadicRightLift I).haarLp p, ?_, comp_splitUnitInterval_dyadicRightLift p I⟩
          rw [lpFin_of_ne_zero p (Nat.succ_ne_zero n)]
          refine Submodule.subset_span (Or.inr ⟨dyadicRightLift I, Finset.mem_coe.mpr ?_, rfl⟩)
          rw [show n.succ - 1 = n from rfl, mem_dyadicUpTo]
          have hI' := mem_dyadicUpTo.mp (Finset.mem_coe.mp hI)
          change I.level + 1 ≤ n; omega
    intro g hg
    rw [mem_disjointSum_iff] at hg
    obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := hg
    obtain ⟨f₀, hf₀, hUf₀⟩ := hleft b₀ hb₀
    obtain ⟨f₁, hf₁, hUf₁⟩ := hright b₁ hb₁
    refine ⟨f₀ + f₁, Submodule.add_mem _ hf₀ hf₁, ?_⟩
    rw [map_add, hUf₀, hUf₁, ← map_add]
    congr 1; ext1 <;> simp
  let φ : lpFin p (n + 1) →ₗ[ℝ] disjointSum p volume (lpFin p n) :=
    { toFun := fun f ↦ ⟨U f.1, hU_mem f.1 f.2⟩
      map_add' := fun f g ↦ Subtype.ext (map_add U f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (map_smul U c f.1) }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun f₁ f₂ h ↦ Subtype.ext (U.injective (congrArg Subtype.val h)), fun g ↦ ?_⟩
    obtain ⟨f, hf, hUf⟩ := hU_surj g.1 g.2
    exact ⟨⟨f, hf⟩, Subtype.ext hUf⟩
  have hIso : DistributionalIso p (lpFin p (n + 1)) (disjointSum p volume (lpFin p n)) :=
    { toLinearEquiv := LinearEquiv.ofBijective φ hφ_bij
      identDistrib' := fun f ↦ by
        have hmp := measurePreserving_splitUnitInterval
        have h1 : IdentDistrib (f.1 : unitInterval → ℝ)
            (fun z ↦ (f.1 : unitInterval → ℝ) (splitUnitInterval z))
            volume ((volume : Measure unitInterval).prod fairBoolMeasure) := by
          refine ⟨(Lp.aestronglyMeasurable f.1).aemeasurable,
            (Lp.aestronglyMeasurable f.1).aemeasurable.comp_quasiMeasurePreserving
              hmp.quasiMeasurePreserving, ?_⟩
          have ham : AEMeasurable (f.1 : unitInterval → ℝ)
              (((volume : Measure unitInterval).prod fairBoolMeasure).map splitUnitInterval) := by
            rw [hmp.map_eq]; exact (Lp.aestronglyMeasurable f.1).aemeasurable
          calc (volume : Measure unitInterval).map (f.1 : unitInterval → ℝ)
              = (((volume : Measure unitInterval).prod fairBoolMeasure).map
                  splitUnitInterval).map (f.1 : unitInterval → ℝ) := by rw [hmp.map_eq]
            _ = ((volume : Measure unitInterval).prod fairBoolMeasure).map
                  (fun z ↦ (f.1 : unitInterval → ℝ) (splitUnitInterval z)) :=
                AEMeasurable.map_map_of_aemeasurable ham hmp.measurable.aemeasurable
        exact h1.trans (IdentDistrib.of_ae_eq
          ((Lp.aestronglyMeasurable f.1).aemeasurable.comp_quasiMeasurePreserving
            hmp.quasiMeasurePreserving)
          (Lp.coeFn_compMeasurePreserving f.1 hmp).symm) }
  exact hIso.symm

private def constBoolToUnitIso (p : ℝ≥0∞) :
    DistributionalIso p
      (Submodule.span ℝ {(memLp_const (1 : ℝ) (μ :=
        fairBoolMeasure)).toLp (fun _ : Bool ↦ (1 : ℝ))})
      (lpFin p 0) := by
  let oneB : Lp ℝ p fairBoolMeasure := (memLp_const (1 : ℝ)).toLp (fun _ : Bool ↦ (1 : ℝ))
  let oneI : Lp ℝ p (volume : Measure unitInterval) := haarConstLp p
  have hneB : oneB ≠ 0 := by
    intro h
    have h0 := (memLp_const (1 : ℝ) (μ := fairBoolMeasure) (p := p)).coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp h)
    obtain ⟨b, hb⟩ := h0.exists
    simp at hb
  have hneI : oneI ≠ 0 := by
    intro h
    have h0 := (coeFn_haarConstLp_ae p).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h)
    obtain ⟨t, ht⟩ := h0.exists
    simp at ht
  let eB : ℝ ≃ₗ[ℝ] Submodule.span ℝ {oneB} :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ ⟨c • oneB, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ oneB)
        map_smul' := fun r c ↦ Subtype.ext (smul_assoc r c oneB) }
      ⟨fun c₁ c₂ h ↦ by
        have h' : (c₁ - c₂) • oneB = 0 := by
          rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
        exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hneB),
       fun x ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
        exact ⟨c, Subtype.ext hc⟩⟩
  let eI : ℝ ≃ₗ[ℝ] lpFin p 0 :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ ⟨c • oneI, by
          rw [lpFin_zero]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ oneI)
        map_smul' := fun r c ↦ Subtype.ext (smul_assoc r c oneI) }
      ⟨fun c₁ c₂ h ↦ by
        have h' : (c₁ - c₂) • oneI = 0 := by
          rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
        exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hneI),
       fun x ↦ by
        have hx : (x : Lp ℝ p volume) ∈ Submodule.span ℝ {oneI} := by
          simpa only [lpFin_zero] using x.2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
        exact ⟨c, Subtype.ext hc⟩⟩
  refine { toLinearEquiv := eB.symm.trans eI, identDistrib' := fun x ↦ ?_ }
  set c : ℝ := eB.symm x
  have hx : x.1 = c • oneB := congrArg Subtype.val (eB.apply_symm_apply x).symm
  have hy : ((eB.symm.trans eI) x).1 = c • oneI := rfl
  have h1 : (x.1 : Bool → ℝ) =ᵐ[fairBoolMeasure] fun _ ↦ c := by
    rw [hx]
    filter_upwards [Lp.coeFn_smul c oneB,
      (memLp_const (1 : ℝ) (μ := fairBoolMeasure) (p := p)).coeFn_toLp] with b hsm h1b
    rw [hsm, Pi.smul_apply, h1b, smul_eq_mul, mul_one]
  have h2 : (((eB.symm.trans eI) x).1 : unitInterval → ℝ) =ᵐ[volume] fun _ ↦ c := by
    rw [hy]
    filter_upwards [Lp.coeFn_smul c oneI, coeFn_haarConstLp_ae p] with t hsm h1t
    rw [hsm, Pi.smul_apply, h1t, smul_eq_mul, mul_one]
  have hconst : IdentDistrib (fun _ : Bool ↦ c) (fun _ : unitInterval ↦ c)
      fairBoolMeasure volume :=
    ⟨aemeasurable_const, aemeasurable_const, by
      rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]⟩
  exact ((IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable h1).trans hconst).trans
    (IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable h2).symm

/-- **Remark 4.5 (`\label{import rem for R omega space}`, finite-ordinal step)**: for every
`n : ℕ`, the Bourgain–Rosenthal–Schechtman space `R_n^p` is distributionally isomorphic to `L_p^n`.
-/
def brsSubmodule_nat_distributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    DistributionalIso p (brsSubmodule p (n : Ordinal.{0})) (lpFin p n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact (brsSubmoduleZeroIso p).trans (constBoolToUnitIso p)
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ((brsSubmoduleSuccIso p (n : Ordinal.{0})).trans
      (disjointSumDistributionalIso p ih)).trans (lpFinSuccDistributionalIso p n)

private def brsTransportEq {α β : Ordinal.{0}} (h : α = β) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DistributionalIso p (brsSubmodule p α) (brsSubmodule p β) := by
  subst h; exact DistributionalIso.refl p _

@[instance_reducible]
private def romegaCoordMeas (n : ℕ) : MeasurableSpace unitInterval :=
  MeasurableSpace.comap (fun t : unitInterval ↦ romegaSeqMap t n) inferInstance

private lemma romegaCoordMeas_le (n : ℕ) :
    romegaCoordMeas n ≤ (inferInstance : MeasurableSpace unitInterval) :=
  ((measurable_pi_apply n).comp measurable_romegaSeqMap).comap_le

private lemma iIndep_romegaCoordMeas :
    ProbabilityTheory.iIndep romegaCoordMeas (volume : Measure unitInterval) := by
  have h := iIndepFun_romegaCoord
  rwa [iIndepFun_iff_iIndep] at h

private def compRomegaCoordIso (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    (B : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval))) :
    DistributionalIso p B
      (B.map (Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t n)
        (measurePreserving_romegaCoord n)).toLinearMap) := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t n)
    (measurePreserving_romegaCoord n) (p := p)
  let φ : B →ₗ[ℝ] B.map U.toLinearMap :=
    { toFun := fun f ↦ ⟨U f.1, ⟨f.1, f.2, rfl⟩⟩
      map_add' := fun f g ↦ Subtype.ext (map_add U f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (map_smul U c f.1) }
  have hbij : Function.Bijective φ :=
    ⟨fun f₁ f₂ h ↦ Subtype.ext (U.injective (congrArg Subtype.val h)),
     fun ⟨_, ⟨f, hf, rfl⟩⟩ ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  refine { toLinearEquiv := LinearEquiv.ofBijective φ hbij, identDistrib' := fun f ↦ ?_ }
  have hmp := measurePreserving_romegaCoord n
  have h1 : IdentDistrib (f.1 : unitInterval → ℝ)
      (fun t ↦ (f.1 : unitInterval → ℝ) (romegaSeqMap t n)) volume volume := by
    refine ⟨(Lp.aestronglyMeasurable f.1).aemeasurable,
      (Lp.aestronglyMeasurable f.1).aemeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving, ?_⟩
    have ham : AEMeasurable (f.1 : unitInterval → ℝ)
        ((volume : Measure unitInterval).map (fun t ↦ romegaSeqMap t n)) := by
      rw [hmp.map_eq]; exact (Lp.aestronglyMeasurable f.1).aemeasurable
    calc (volume : Measure unitInterval).map (f.1 : unitInterval → ℝ)
        = ((volume : Measure unitInterval).map (fun t ↦ romegaSeqMap t n)).map
            (f.1 : unitInterval → ℝ) := by rw [hmp.map_eq]
      _ = (volume : Measure unitInterval).map
            (fun t ↦ (f.1 : unitInterval → ℝ) (romegaSeqMap t n)) :=
          AEMeasurable.map_map_of_aemeasurable ham hmp.measurable.aemeasurable
  exact h1.trans (IdentDistrib.of_ae_eq
    ((Lp.aestronglyMeasurable f.1).aemeasurable.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving)
    (Lp.coeFn_compMeasurePreserving f.1 hmp).symm)

private lemma compRomegaCoord_haarConstLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t n)
      (measurePreserving_romegaCoord n) (haarConstLp p) = haarConstLp p := by
  refine Lp.ext ?_
  have hmp := measurePreserving_romegaCoord n
  filter_upwards [Lp.coeFn_compMeasurePreserving (haarConstLp p) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_haarConstLp_ae p),
    coeFn_haarConstLp_ae p] with t h1 h2 h3
  change ((Lp.compMeasurePreserving (fun t ↦ romegaSeqMap t n) hmp)
    (haarConstLp p) : unitInterval → ℝ) t = _
  rw [h1, h2, h3]; rfl

private lemma compRomegaCoord_haarLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (I : DyadicIdx) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t n)
      (measurePreserving_romegaCoord n) (I.haarLp p) = romegaHaarLp p n I := by
  refine Lp.ext ?_
  have hmp := measurePreserving_romegaCoord n
  filter_upwards [Lp.coeFn_compMeasurePreserving (I.haarLp p) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (I.coeFn_haarLp p),
    coeFn_romegaHaarLp p n I] with t h1 h2 h3
  change ((Lp.compMeasurePreserving (fun t ↦ romegaSeqMap t n) hmp)
    (I.haarLp p) : unitInterval → ℝ) t = _
  rw [h1, h2, h3, Function.comp_apply, romegaHaarFun_apply]

private lemma compRomegaCoord_mem_lpMeas (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t n)
      (measurePreserving_romegaCoord n) f ∈
      lpMeas ℝ ℝ (romegaCoordMeas n) p (volume : Measure unitInterval) := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  let f_mk := (Lp.aestronglyMeasurable f).mk f
  have hsm : StronglyMeasurable f_mk := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hmeas_comap : StronglyMeasurable[romegaCoordMeas n]
      (fun t : unitInterval ↦ f_mk (romegaSeqMap t n)) :=
    hsm.comp_measurable (Measurable.of_comap_le le_rfl)
  refine ⟨fun t ↦ f_mk (romegaSeqMap t n), hmeas_comap, ?_⟩
  have hmp := measurePreserving_romegaCoord n
  exact (Lp.coeFn_compMeasurePreserving f hmp).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable f).ae_eq_mk)

/-- **Remark 4.5**: the Bourgain–Rosenthal–Schechtman
space `R_ω^p` is distributionally isomorphic to `romegaSubspace p`. -/
def brsSubmodule_omega0_distributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DistributionalIso p (brsSubmodule p Ordinal.omega0) (romegaSubspace p) := by
  have hlim : Order.IsSuccLimit Ordinal.omega0.{0} := Ordinal.isSuccLimit_omega0
  have hlt : Ordinal.omega0.{0} < ω₁ :=
    Ordinal.omega_zero ▸ Ordinal.omega_strictMono (zero_lt_one)
  let eLim := brsSubmoduleLimitIso p hlim hlt
  have hnat : ∀ n : ℕ, ∃ k : ℕ, brsLimitIdx Ordinal.omega0 n = (k : Ordinal.{0}) := fun n ↦
    Ordinal.lt_omega0.mp (brsLimitIdx_lt hlim hlt n)
  let kFun : ℕ → ℕ := fun n ↦ (hnat n).choose
  have hk_eq : ∀ n : ℕ, brsLimitIdx Ordinal.omega0 n = (kFun n : Ordinal.{0}) :=
    fun n ↦ (hnat n).choose_spec
  have hk_bij : Function.Bijective kFun := by
    have hbij := brsLimitIdx_bijective hlim hlt
    refine ⟨fun n₁ n₂ h ↦ ?_, fun m ↦ ?_⟩
    · apply hbij.1
      ext; dsimp only; rw [hk_eq n₁, hk_eq n₂, h]
    · obtain ⟨n, hn⟩ := hbij.2 ⟨(m : Ordinal.{0}), Ordinal.natCast_lt_omega0 m⟩
      refine ⟨n, ?_⟩
      have h' : brsLimitIdx Ordinal.omega0 n = (m : Ordinal.{0}) := congrArg Subtype.val hn
      rw [hk_eq n] at h'
      exact Nat.cast_injective h'
  let U : ∀ m : ℕ, Lp ℝ p (volume : Measure unitInterval) →ₗᵢ[ℝ]
      Lp ℝ p (volume : Measure unitInterval) :=
    fun m ↦ Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t m)
      (measurePreserving_romegaCoord m)
  have hSle : ∀ n, romegaCoordMeas (kFun n) ≤ (inferInstance : MeasurableSpace unitInterval) :=
    fun n ↦ romegaCoordMeas_le (kFun n)
  have hS : ProbabilityTheory.iIndep (fun n ↦ romegaCoordMeas (kFun n))
      (volume : Measure unitInterval) := by
    have hcomp : iIndepFun (fun n (t : unitInterval) ↦ romegaSeqMap t (kFun n)) volume :=
      iIndepFun_romegaCoord.precomp hk_bij.1
    rwa [iIndepFun_iff_iIndep] at hcomp
  let X : ℕ → Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
    fun n ↦ (lpFin p (kFun n)).map (U (kFun n)).toLinearMap
  let eCoord : ∀ n : ℕ, DistributionalIso p (brsSubmodule p (brsLimitIdx Ordinal.omega0 n)) (X n) :=
    fun n ↦ ((brsTransportEq (hk_eq n) p).trans
      (brsSubmodule_nat_distributionalIso p (kFun n))).trans
      (compRomegaCoordIso p (kFun n) (lpFin p (kFun n)))
  have hX : ∀ n, X n ≤ lpMeas ℝ ℝ (romegaCoordMeas (kFun n)) p (volume : Measure unitInterval) := by
    intro n x hx
    rcases hx with ⟨f, _, rfl⟩
    exact compRomegaCoord_mem_lpMeas p (kFun n) f
  let eInd := indepSumDistributionalIso p
    (fun n ↦ brsMeasure (brsLimitIdx Ordinal.omega0 n))
    (fun n ↦ brsSubmodule p (brsLimitIdx Ordinal.omega0 n))
    hSle hS eCoord hX
  have hEq : Submodule.topologicalClosure (⨆ n, X n) = romegaSubspace p := by
    apply le_antisymm
    · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_romegaSubspace p)
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨f, hf, rfl⟩
      have hmap_le : lpFin p (kFun n) ≤ (romegaSubspace p).comap (U (kFun n)).toLinearMap := by
        rcases Nat.eq_zero_or_pos (kFun n) with hk0 | hkpos
        · rw [hk0, lpFin_zero, Submodule.span_le]
          rintro _ rfl
          change U 0 (haarConstLp p) ∈ romegaSubspace p
          rw [compRomegaCoord_haarConstLp]
          exact haarConstLp_mem_romegaSubspace p
        · rw [lpFin_of_ne_zero p hkpos.ne', Submodule.span_le]
          rintro _ (rfl | ⟨I, hI, rfl⟩)
          · change U (kFun n) (haarConstLp p) ∈ romegaSubspace p
            rw [compRomegaCoord_haarConstLp]
            exact haarConstLp_mem_romegaSubspace p
          · change U (kFun n) (I.haarLp p) ∈ romegaSubspace p
            rw [compRomegaCoord_haarLp]
            exact romegaZeroSubspace_le_romegaSubspace p
              (romegaHaarLp_mem_romegaZeroSubspace p ⟨kFun n, hkpos, I, Finset.mem_coe.mp hI⟩)
      exact hmap_le hf
    · rw [romegaSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_topologicalClosure _)
      rintro _ (rfl | ⟨x, rfl⟩)
      · obtain ⟨n, hn⟩ := hk_bij.2 0
        refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n ?_)
        refine ⟨haarConstLp p, ?_, ?_⟩
        · rw [hn, lpFin_zero]; exact Submodule.subset_span (Set.mem_singleton _)
        · exact compRomegaCoord_haarConstLp p (kFun n)
      · obtain ⟨n, hn⟩ := hk_bij.2 x.level
        refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n ?_)
        refine ⟨x.interval.haarLp p, ?_, ?_⟩
        · rw [hn, lpFin_of_ne_zero p (by have := x.level_pos; omega)]
          exact Submodule.subset_span (Or.inr ⟨x.interval, Finset.mem_coe.mpr x.interval_mem, rfl⟩)
        · change U (kFun n) (x.interval.haarLp p) = romegaHaarLp p x.level x.interval
          rw [hn, compRomegaCoord_haarLp]
  exact eLim.trans (hEq ▸ eInd)

end Remark45

/-! ### Part 2: Mean-Zero Identification of `R_ω^{p,0}` (Remark 4.7) -/

section Remark47

/-- **Remark 4.7 (`\label{important rem for R omega space 2}`, Part 1)**:
`R_ω^p ∩ L_p^0 = R_ω^{p,0}`. -/
theorem romegaSubspace_inf_lpMeanZero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    romegaSubspace p ⊓ lpMeanZero p (volume : Measure unitInterval) = romegaZeroSubspace p := by
  apply le_antisymm
  · let Q : Lp ℝ p (volume : Measure unitInterval) →L[ℝ] Lp ℝ p (volume : Measure unitInterval) :=
      ContinuousLinearMap.id ℝ _ - (integralLpCLM p).smulRight (haarConstLp p)
    have hQ_const : Q (haarConstLp p) = 0 := by
      simp only [Q, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, integralLpCLM_apply]
      have hint : ∫ t, (haarConstLp p : unitInterval → ℝ) t = 1 := by
        rw [integral_congr_ae (coeFn_haarConstLp_ae p)]
        simp
      rw [hint, one_smul, sub_self]
    have hQ_haar : ∀ x : DOmegaIdx, Q (romegaHaarLp p x.level x.interval) =
        romegaHaarLp p x.level x.interval := fun x ↦ by
      simp only [Q, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, integralLpCLM_apply]
      have hint : ∫ t, (romegaHaarLp p x.level x.interval : unitInterval → ℝ) t = 0 := by
        rw [integral_congr_ae (coeFn_romegaHaarLp p x.level x.interval)]
        exact integral_romegaHaarFun x.level x.interval
      rw [hint, zero_smul, sub_zero]
    have hQ_mem : romegaSubspace p ≤ (romegaZeroSubspace p).comap Q.toLinearMap := by
      rw [romegaSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((isClosed_romegaZeroSubspace p).preimage Q.continuous)
      rintro _ (rfl | ⟨x, rfl⟩)
      · change Q (haarConstLp p) ∈ romegaZeroSubspace p
        rw [hQ_const]; exact Submodule.zero_mem _
      · change Q (romegaHaarLp p x.level x.interval) ∈ romegaZeroSubspace p
        rw [hQ_haar x]; exact romegaHaarLp_mem_romegaZeroSubspace p x
    intro f ⟨hfR, hf0⟩
    have hQf : Q f = f := by
      simp only [Q, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, integralLpCLM_apply]
      rw [mem_lpMeanZero.mp hf0, zero_smul, sub_zero]
    rw [← hQf]
    exact hQ_mem hfR
  · refine le_inf (romegaZeroSubspace_le_romegaSubspace p) ?_
    intro f hf
    rw [mem_lpMeanZero]
    exact (mem_lpZero p).mp (romegaZeroSubspace_le_lpZero p hf)

/-- **Remark 4.7 (`\label{important rem for R omega space 2}`, Part 2)**:
`R_ω^{p,0}` is distributionally isomorphic to the independent sum `(∑_{n ≥ 1} L_p^{n,0})_{Ind,p}`.
-/
def romegaZeroSubspace_distributionalIso_indepSum (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DistributionalIso p (romegaZeroSubspace p)
      (indepSum p (fun _ : ℕ ↦ (volume : Measure unitInterval)) (fun n ↦ lpFinZero p (n + 1))) := by
  let U : ∀ n : ℕ, Lp ℝ p (volume : Measure unitInterval) →ₗᵢ[ℝ]
      Lp ℝ p (volume : Measure unitInterval) :=
    fun n ↦ Lp.compMeasurePreservingₗᵢ (E := ℝ) ℝ (fun t : unitInterval ↦ romegaSeqMap t (n + 1))
      (measurePreserving_romegaCoord (n + 1))
  have hSle : ∀ n, romegaCoordMeas (n + 1) ≤ (inferInstance : MeasurableSpace unitInterval) :=
    fun n ↦ romegaCoordMeas_le (n + 1)
  have hS : ProbabilityTheory.iIndep (fun n ↦ romegaCoordMeas (n + 1))
      (volume : Measure unitInterval) := by
    have hcomp : iIndepFun (fun n (t : unitInterval) ↦ romegaSeqMap t (n + 1)) volume :=
      iIndepFun_romegaCoord.precomp Nat.succ_injective
    rwa [iIndepFun_iff_iIndep] at hcomp
  let X : ℕ → Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
    fun n ↦ (lpFinZero p (n + 1)).map (U n).toLinearMap
  let eCoord : ∀ n : ℕ, DistributionalIso p (lpFinZero p (n + 1)) (X n) :=
    fun n ↦ compRomegaCoordIso p (n + 1) (lpFinZero p (n + 1))
  have hX : ∀ n, X n ≤ lpMeas ℝ ℝ (romegaCoordMeas (n + 1)) p (volume : Measure unitInterval) := by
    intro n x hx
    rcases hx with ⟨f, _, rfl⟩
    exact compRomegaCoord_mem_lpMeas p (n + 1) f
  let eInd := indepSumDistributionalIso p
    (fun _ : ℕ ↦ (volume : Measure unitInterval)) (fun n ↦ lpFinZero p (n + 1)) hSle hS eCoord hX
  have hEq : Submodule.topologicalClosure (⨆ n, X n) = romegaZeroSubspace p := by
    apply le_antisymm
    · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_romegaZeroSubspace p)
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨f, hf, rfl⟩
      have hmap_le : lpFinZero p (n + 1) ≤ (romegaZeroSubspace p).comap (U n).toLinearMap := by
        rw [lpFinZero_of_ne_zero p (Nat.succ_ne_zero n), Submodule.span_le]
        rintro _ ⟨I, hI, rfl⟩
        change U n (I.haarLp p) ∈ romegaZeroSubspace p
        rw [compRomegaCoord_haarLp]
        exact romegaHaarLp_mem_romegaZeroSubspace p
          ⟨n + 1, Nat.succ_pos n, I, Finset.mem_coe.mp hI⟩
      exact hmap_le hf
    · rw [romegaZeroSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_topologicalClosure _)
      rintro _ ⟨x, rfl⟩
      refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (x.level - 1) ?_)
      refine ⟨x.interval.haarLp p, ?_, ?_⟩
      · rw [Nat.sub_add_cancel x.level_pos, lpFinZero_of_ne_zero p (by have := x.level_pos; omega)]
        exact Submodule.subset_span ⟨x.interval, Finset.mem_coe.mpr x.interval_mem, rfl⟩
      · change U (x.level - 1) (x.interval.haarLp p) = romegaHaarLp p x.level x.interval
        rw [compRomegaCoord_haarLp, Nat.sub_add_cancel x.level_pos]
  exact (hEq ▸ eInd).symm

end Remark47

/-! ### Part 3: Level Slices on `𝒟_ω` -/

section LevelFinset

/-- The finite slice `{(n, I) ∈ 𝒟_ω : I ∈ 𝒟_{n-1}}` at level `n ≥ 1` (`∅` for `n = 0`). -/
def DOmegaIdx.levelFinset (n : ℕ) : Finset DOmegaIdx :=
  if hn : 1 ≤ n then
    (dyadicUpTo (n - 1)).attach.image fun I ↦ ⟨n, hn, I.1, I.2⟩
  else ∅

theorem DOmegaIdx.mem_levelFinset {n : ℕ} {x : DOmegaIdx} :
    x ∈ DOmegaIdx.levelFinset n ↔ x.level = n := by
  simp only [DOmegaIdx.levelFinset]
  split_ifs with hn
  · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨I, _, rfl⟩; rfl
    · rintro rfl; exact ⟨x.interval, x.interval_mem, rfl⟩
  · constructor
    · intro h; simp at h
    · intro h; have := x.level_pos; omega

theorem DOmegaIdx.disjoint_levelFinset {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (DOmegaIdx.levelFinset m) (DOmegaIdx.levelFinset n) := by
  rw [Finset.disjoint_left]
  intro x hm hn
  rw [DOmegaIdx.mem_levelFinset] at hm hn
  exact hmn (hm.symm.trans hn)

theorem DOmegaIdx.hasSum_levelFinset_of_unconditional {E : Type*} [NormedAddCommGroup E]
    {f : DOmegaIdx → E} {s : E}
    (hf : HasSum f s (SummationFilter.unconditional DOmegaIdx)) :
    HasSum (fun n : ℕ ↦ ∑ x ∈ DOmegaIdx.levelFinset n, f x) s := by
  let e : (Σ n : ℕ, DOmegaIdx.levelFinset n) ≃ DOmegaIdx :=
    { toFun := fun p ↦ p.2.1
      invFun := fun x ↦ ⟨x.level, ⟨x, DOmegaIdx.mem_levelFinset.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨x, hx⟩⟩ ↦ by
        obtain rfl := DOmegaIdx.mem_levelFinset.mp hx; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : HasSum (fun p : Σ n : ℕ, DOmegaIdx.levelFinset n ↦ f p.2.1) s :=
    (e.hasSum_iff (f := f)).mpr hf
  have hrow : ∀ n : ℕ, HasSum (fun y : DOmegaIdx.levelFinset n ↦ f y.1)
      (∑ x ∈ DOmegaIdx.levelFinset n, f x) := fun n ↦ by
    simpa only [Finset.sum_coe_sort] using hasSum_fintype fun y : DOmegaIdx.levelFinset n ↦ f y.1
  exact hsig.sigma hrow

end LevelFinset

end Papers.arxiv_2401_09583.BRS
