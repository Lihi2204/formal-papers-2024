module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11597.Concentration
public import Papers.arxiv_2409_11597.Defs

import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Middle-Layer Sampling and Balanced Inner-Function Concentration (Section 6)

Formalization of the middle-layer sampling process and concentration of squared balanced
inner-function correlations (`prop:sampling-from-middle-layer`, `cor:sub-gaussian`,
`lem:concentration-alphas-proof-overview`) from Section 6 (`Lifting.tex`) of `arXiv:2409.11597`,
plus the exact second moment `1 / (2^n - 1)` and the sharpened Bernstein bound
`lem_concentration_alphas_sharp` for `k ≤ 2^(n - 1)`.

## Main definitions

* `middleLayer`, `flipToBalanced`

## Main results

* `prop_sampling_from_middle_layer`
* `cor_sub_gaussian`
* `lem_concentration_alphas`
* `expect_balanced_corr_sq`, `lem_concentration_alphas_sharp`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Sampling from the middle layer (`prop:sampling-from-middle-layer`, `cor:sub-gaussian`) -/

/-- The middle layer of `BitString (2 * h)`: strings of Hamming weight `h`. -/
@[expose] def middleLayer (h : ℕ) : Finset (BitString (2 * h)) :=
  Finset.univ.filter (fun x => weight x = h)

/-- The middle layer of `BitString (2 * h)` is nonempty. -/
theorem middleLayer_nonempty (h : ℕ) : (middleLayer h).Nonempty := by
  refine ⟨fun i => decide (i.val < h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp only [weight, decide_eq_true_eq]
  have heq : (Finset.univ.filter fun i : Fin (2 * h) => i.val < h) =
      Finset.univ.image (fun j : Fin h => ⟨j.val, by omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa using hab)),
    Finset.card_univ, Fintype.card_fin]

/-- Given `U : BitString (2 * h)`, flip uniformly at random `|weight U - h|` coordinates of the
majority sign to produce a string of Hamming weight `h` (`prop:sampling-from-middle-layer`). -/
@[expose] noncomputable def flipToBalanced (h : ℕ) (U : BitString (2 * h)) :
    PMF (BitString (2 * h)) :=
  if hle : weight U ≤ h then
    let zeros := Finset.univ.filter (fun i : Fin (2 * h) => U i = false)
    let d := h - weight U
    have hd : d ≤ zeros.card := by
      have hcard := card_filter_eq_false_eq_card_sub_weight U
      simp only [Fintype.card_fin] at hcard
      change d ≤ #{i | U i = false}
      rw [hcard]
      omega
    have hne : (zeros.powersetCard d).Nonempty := by
      rw [Finset.powersetCard_nonempty]; exact hd
    (PMF.uniformOfFinset (zeros.powersetCard d) hne).map (fun T i => if i ∈ T then true else U i)
  else
    let ones := Finset.univ.filter (fun i : Fin (2 * h) => U i = true)
    let d := weight U - h
    have hd : d ≤ ones.card := by
      change weight U - h ≤ weight U
      omega
    have hne : (ones.powersetCard d).Nonempty := by
      rw [Finset.powersetCard_nonempty]; exact hd
    (PMF.uniformOfFinset (ones.powersetCard d) hne).map (fun T i => if i ∈ T then false else U i)

/-- Every outcome in the support of `flipToBalanced h U` lies in the middle layer and differs from
`U` in exactly `|weight U - h|` positions, so its inner product with any `V` differs from
`V · U` by at most `|∑ i, signVal (U i)|`. -/
theorem flipToBalanced_support_props {h : ℕ} {U W : BitString (2 * h)}
    (hW : W ∈ (flipToBalanced h U).support) :
    weight W = h ∧
    ∀ V : BitString (2 * h),
      |∑ i : Fin (2 * h), signVal (V i) * signVal (W i)| ≤
        |∑ i : Fin (2 * h), signVal (V i) * signVal (U i)| +
          |∑ i : Fin (2 * h), signVal (U i)| := by
  unfold flipToBalanced at hW
  split_ifs at hW with hle
  · simp only [PMF.mem_support_map_iff, PMF.mem_support_uniformOfFinset_iff,
      Finset.mem_powersetCard] at hW
    obtain ⟨T, ⟨hTsub, hTcard⟩, rfl⟩ := hW
    have hTfalse : ∀ i ∈ T, U i = false := fun i hi => (Finset.mem_filter.mp (hTsub hi)).2
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * h) => U i = true) T :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => by
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := hTfalse i hi2
        simp [h1] at h2
    have hw : weight (fun i => if i ∈ T then true else U i) = h := by
      unfold weight
      have hfilt :
          (Finset.univ.filter fun i : Fin (2 * h) => (if i ∈ T then true else U i) = true) =
            (Finset.univ.filter fun i : Fin (2 * h) => U i = true) ∪ T := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hi : i ∈ T <;> simp [hi]
      rw [hfilt, Finset.card_union_of_disjoint hdisj, hTcard]
      change weight U + (h - weight U) = h
      omega
    refine ⟨hw, fun V => ?_⟩
    have hdiff :
        |(∑ i : Fin (2 * h), signVal (V i) * signVal (if i ∈ T then true else U i)) -
          ∑ i : Fin (2 * h), signVal (V i) * signVal (U i)| ≤ 2 * (T.card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin (2 * h), |signVal (V i) * signVal (if i ∈ T then true else U i) -
              signVal (V i) * signVal (U i)|
          ≤ ∑ i : Fin (2 * h), if i ∈ T then (2 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ∈ T
            · simp only [hi, ↓reduceIte, hTfalse i hi, signVal_true, signVal_false]
              cases V i <;> norm_num [signVal]
            · simp [hi]
        _ = 2 * (T.card : ℝ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsumU : |∑ i : Fin (2 * h), signVal (U i)| = 2 * (T.card : ℝ) := by
      rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin, hTcard]
      have hsub : (0 : ℝ) ≤ (2 * h : ℕ) - 2 * (weight U : ℝ) := by
        have : 2 * weight U ≤ 2 * h := by omega
        have h' : (2 * (weight U : ℝ)) ≤ (2 * h : ℕ) := by exact_mod_cast this
        linarith
      rw [abs_of_nonneg hsub]
      push_cast
      have hcast : ((h - weight U : ℕ) : ℝ) = (h : ℝ) - (weight U : ℝ) := Nat.cast_sub hle
      rw [hcast]
      ring
    have htri := abs_sub_abs_le_abs_sub
      (∑ i : Fin (2 * h), signVal (V i) * signVal (if i ∈ T then true else U i))
      (∑ i : Fin (2 * h), signVal (V i) * signVal (U i))
    linarith
  · simp only [PMF.mem_support_map_iff, PMF.mem_support_uniformOfFinset_iff,
      Finset.mem_powersetCard] at hW
    obtain ⟨T, ⟨hTsub, hTcard⟩, rfl⟩ := hW
    have hTtrue : ∀ i ∈ T, U i = true := fun i hi => (Finset.mem_filter.mp (hTsub hi)).2
    have hsub1 : T ⊆ Finset.univ.filter (fun i : Fin (2 * h) => U i = true) := hTsub
    have hw : weight (fun i => if i ∈ T then false else U i) = h := by
      unfold weight
      have hfilt :
          (Finset.univ.filter fun i : Fin (2 * h) => (if i ∈ T then false else U i) = true) =
            (Finset.univ.filter fun i : Fin (2 * h) => U i = true) \ T := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        by_cases hi : i ∈ T <;> simp [hi]
      rw [hfilt, Finset.card_sdiff_of_subset hsub1, hTcard]
      change weight U - (weight U - h) = h
      omega
    refine ⟨hw, fun V => ?_⟩
    have hdiff :
        |(∑ i : Fin (2 * h), signVal (V i) * signVal (if i ∈ T then false else U i)) -
          ∑ i : Fin (2 * h), signVal (V i) * signVal (U i)| ≤ 2 * (T.card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin (2 * h), |signVal (V i) * signVal (if i ∈ T then false else U i) -
              signVal (V i) * signVal (U i)|
          ≤ ∑ i : Fin (2 * h), if i ∈ T then (2 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ∈ T
            · simp only [hi, ↓reduceIte, hTtrue i hi, signVal_true, signVal_false]
              cases V i <;> norm_num [signVal]
            · simp [hi]
        _ = 2 * (T.card : ℝ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsumU : |∑ i : Fin (2 * h), signVal (U i)| = 2 * (T.card : ℝ) := by
      rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin, hTcard]
      have hle' : h ≤ weight U := Nat.le_of_lt (not_le.mp hle)
      have hsub : (2 * h : ℕ) - 2 * (weight U : ℝ) ≤ 0 := by
        have : 2 * h ≤ 2 * weight U := by omega
        have h' : ((2 * h : ℕ) : ℝ) ≤ 2 * (weight U : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_nonpos hsub]
      push_cast
      have hcast : ((weight U - h : ℕ) : ℝ) = (weight U : ℝ) - (h : ℝ) := Nat.cast_sub hle'
      rw [hcast]
      ring
    have htri := abs_sub_abs_le_abs_sub
      (∑ i : Fin (2 * h), signVal (V i) * signVal (if i ∈ T then false else U i))
      (∑ i : Fin (2 * h), signVal (V i) * signVal (U i))
    linarith

/-- Coordinate-permutation equivariance of `flipToBalanced`. -/
private theorem flipToBalanced_map_perm (h : ℕ) (σ : Equiv.Perm (Fin (2 * h)))
    (U : BitString (2 * h)) :
    (flipToBalanced h U).map (fun W i => W (σ i)) = flipToBalanced h (fun i => U (σ i)) := by
  have hw : weight (fun i => U (σ i)) = weight U := by
    unfold weight
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi => ⟨σ.symm i, by simpa using hi, by simp⟩⟩
  let mapSet (T : Finset (Fin (2 * h))) : Finset (Fin (2 * h)) := T.map σ.symm.toEmbedding
  have hmap_equiv (b : Bool) (d : ℕ)
      (h1 : (Finset.univ.filter (fun i : Fin (2 * h) => U i = b)).powersetCard d |>.Nonempty)
      (h2 : (Finset.univ.filter (fun i : Fin (2 * h) => U (σ i) = b)).powersetCard d |>.Nonempty) :
      (PMF.uniformOfFinset ((Finset.univ.filter fun i => U i = b).powersetCard d) h1).map mapSet =
        PMF.uniformOfFinset ((Finset.univ.filter fun i => U (σ i) = b).powersetCard d) h2 := by
    let S₁ := (Finset.univ.filter fun i : Fin (2 * h) => U i = b).powersetCard d
    let S₂ := (Finset.univ.filter fun i : Fin (2 * h) => U (σ i) = b).powersetCard d
    have hcard_eq : S₁.card = S₂.card := by
      have hfilt : (Finset.univ.filter fun i : Fin (2 * h) => U (σ i) = b).card =
          (Finset.univ.filter fun i : Fin (2 * h) => U i = b).card := by
        rw [← Finset.card_map σ.toEmbedding]
        congr 1; ext i; simp
      simp [S₁, S₂, hfilt]
    ext T
    change (PMF.map mapSet (PMF.uniformOfFinset S₁ h1)) T = (PMF.uniformOfFinset S₂ h2) T
    rw [PMF.map_apply, PMF.uniformOfFinset_apply]
    by_cases hT : T ∈ S₂
    · simp only [hT, ↓reduceIte]
      let T₀ : Finset (Fin (2 * h)) := T.map σ.toEmbedding
      have hT₀_mem : T₀ ∈ S₁ := by
        simp only [S₁, S₂, Finset.mem_powersetCard] at hT ⊢
        refine ⟨fun i hi => ?_, by simp [T₀, hT.2]⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hT.1 hj)).2⟩
      have huniq : ∀ A ∈ S₁, mapSet A = T ↔ A = T₀ := by
        intro A _
        constructor
        · intro hA
          ext i
          have hmem : σ.symm i ∈ mapSet A ↔ σ.symm i ∈ T := by rw [hA]
          simpa [mapSet, T₀] using hmem
        · rintro rfl
          ext i
          simp [mapSet, T₀]
      rw [tsum_eq_single T₀]
      · rw [PMF.uniformOfFinset_apply, (huniq T₀ hT₀_mem).mpr rfl, hcard_eq]
        simp [hT₀_mem]
      · intro A hA
        by_cases hAs : A ∈ S₁
        · have hne : T ≠ mapSet A := fun heq => hA ((huniq A hAs).mp heq.symm)
          simp [hne]
        · rw [PMF.uniformOfFinset_apply]
          simp [hAs]
    · simp only [hT, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun A => ?_
      by_cases hAs : A ∈ S₁
      · have hne : T ≠ mapSet A := by
          intro heq
          apply hT
          rw [heq]
          simp only [S₁, S₂, Finset.mem_powersetCard] at hAs ⊢
          refine ⟨fun i hi => ?_, by simp [mapSet, hAs.2]⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
          simpa using Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hAs.1 hj)).2⟩
        simp [hne]
      · rw [PMF.uniformOfFinset_apply]
        simp [hAs]
  unfold flipToBalanced
  by_cases h1 : weight U ≤ h
  · simp only [h1, ↓reduceDIte, PMF.map_comp, hw]
    have hfn : ((fun W (i : Fin (2 * h)) => W (σ i)) ∘ fun T i => if i ∈ T then true else U i) =
        (fun T i => if i ∈ T then true else U (σ i)) ∘ mapSet := by
      ext T i
      simp [mapSet]
    rw [hfn, ← PMF.map_comp, hmap_equiv false (h - weight U)]
  · simp only [h1, ↓reduceDIte, PMF.map_comp, hw]
    have hfn : ((fun W (i : Fin (2 * h)) => W (σ i)) ∘ fun T i => if i ∈ T then false else U i) =
        (fun T i => if i ∈ T then false else U (σ i)) ∘ mapSet := by
      ext T i
      simp [mapSet]
    rw [hfn, ← PMF.map_comp, hmap_equiv true (weight U - h)]

/-- **Proposition 6.1 (`prop:sampling-from-middle-layer`)**: sampling `U ~ Unif(BitString (2*h))`
and applying `flipToBalanced h U` yields the exact uniform distribution over the middle layer
`{W : BitString (2*h) | weight W = h}`. -/
theorem prop_sampling_from_middle_layer (h : ℕ) :
    (PMF.uniformOfFintype (BitString (2 * h))).bind (flipToBalanced h) =
      PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h) := by
  set P := (PMF.uniformOfFintype (BitString (2 * h))).bind (flipToBalanced h)
  have hperm (σ : Equiv.Perm (Fin (2 * h))) : P.map (fun W i => W (σ i)) = P := by
    dsimp [P]
    rw [PMF.map_bind]
    have h1 : ∀ U, (flipToBalanced h U).map (fun W i => W (σ i)) =
        flipToBalanced h (fun i => U (σ i)) := flipToBalanced_map_perm h σ
    simp_rw [h1]
    exact uniformOfFintype_bind_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) (flipToBalanced h)
  have hsupp : ∀ W, W ∉ middleLayer h → P W = 0 := by
    intro W hW
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨U, -, hUW⟩ := hmem
    exact hW (Finset.mem_filter.mpr ⟨Finset.mem_univ W, (flipToBalanced_support_props hUW).1⟩)
  have heq_on (W₁ W₂ : BitString (2 * h)) (h1 : W₁ ∈ middleLayer h) (h2 : W₂ ∈ middleLayer h) :
      P W₁ = P W₂ := by
    have hw1 : weight W₁ = h := (Finset.mem_filter.mp h1).2
    have hw2 : weight W₂ = h := (Finset.mem_filter.mp h2).2
    let T₁ := Finset.univ.filter (fun i : Fin (2 * h) => W₁ i = true)
    let T₂ := Finset.univ.filter (fun i : Fin (2 * h) => W₂ i = true)
    have hcT : T₁.card = T₂.card := by change weight W₁ = weight W₂; rw [hw1, hw2]
    have hcTc : (Finset.univ \ T₁).card = (Finset.univ \ T₂).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcT]
    let eT : T₁ ≃ T₂ := Fintype.equivOfCardEq (by simp [hcT])
    let eTc : (Finset.univ \ T₁ : Finset (Fin (2 * h))) ≃
        (Finset.univ \ T₂ : Finset (Fin (2 * h))) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcTc])
    let σ : Equiv.Perm (Fin (2 * h)) :=
      { toFun := fun i =>
          if hi : i ∈ T₁ then (eT ⟨i, hi⟩).1
          else (eTc ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
        invFun := fun j =>
          if hj : j ∈ T₂ then (eT.symm ⟨j, hj⟩).1
          else (eTc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).1
        left_inv := by
          intro i
          by_cases hi : i ∈ T₁
          · simp [hi, (eT ⟨i, hi⟩).2]
          · have hnot : (eTc ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1 ∉ T₂ :=
              (Finset.mem_sdiff.mp (eTc _).2).2
            simp [hi, hnot]
        right_inv := by
          intro j
          by_cases hj : j ∈ T₂
          · simp [hj, (eT.symm ⟨j, hj⟩).2]
          · have hnot : (eTc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩).1 ∉ T₁ :=
              (Finset.mem_sdiff.mp (eTc.symm _).2).2
            simp [hj, hnot] }
    have hact : (fun i => W₂ (σ i)) = W₁ := by
      funext i
      by_cases hi : i ∈ T₁
      · have h1i : W₁ i = true := (Finset.mem_filter.mp hi).2
        have h2i : W₂ (σ i) = true := by
          have : σ i ∈ T₂ := by
            change (if hi : i ∈ T₁ then (eT ⟨i, hi⟩).1 else _) ∈ T₂
            simp only [hi, ↓reduceDIte]
            exact (eT ⟨i, hi⟩).2
          exact (Finset.mem_filter.mp this).2
        rw [h1i, h2i]
      · have h1i : W₁ i = false := Bool.eq_false_iff.mpr fun ht =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        have h2i : W₂ (σ i) = false := Bool.eq_false_iff.mpr fun ht => by
          have hmem : σ i ∈ T₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
          have hnot : σ i ∉ T₂ := by
            change (if hi : i ∈ T₁ then (eT ⟨i, hi⟩).1 else
              (eTc ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1) ∉ T₂
            simp only [hi, ↓reduceDIte]
            exact (Finset.mem_sdiff.mp (eTc _).2).2
          exact hnot hmem
        rw [h1i, h2i]
    have hmap := congrArg (fun q : PMF (BitString (2 * h)) => q W₁) (hperm σ)
    rw [PMF.map_apply] at hmap
    rw [← hmap, tsum_eq_single W₂]
    · simp [hact]
    · intro W hW
      have hne : W₁ ≠ (fun i => W (σ i)) := by
        intro heq
        apply hW
        funext j
        have h1 := congrFun heq (σ.symm j)
        have h2 := congrFun hact (σ.symm j)
        rw [Equiv.apply_symm_apply] at h1 h2
        exact h1.symm.trans h2.symm
      simp [hne]
  obtain ⟨W₀, hW₀⟩ := middleLayer_nonempty h
  have hsum : (middleLayer h).card * P W₀ = 1 := by
    have htot : ∑ W : BitString (2 * h), P W = 1 := by
      simpa using P.tsum_coe
    rw [← Finset.sum_subset (Finset.subset_univ (middleLayer h)) (fun W _ hW => hsupp W hW)] at htot
    rw [Finset.sum_congr rfl (fun W hW => heq_on W W₀ hW hW₀), Finset.sum_const,
      nsmul_eq_mul] at htot
    exact htot
  ext W
  change P W = (PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)) W
  rw [PMF.uniformOfFinset_apply]
  by_cases hW : W ∈ middleLayer h
  · simp only [hW, ↓reduceIte]
    rw [heq_on W W₀ hW hW₀]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
  · simp only [hW, ↓reduceIte]
    exact hsupp W hW

/-- Canonical equivalence identifying `BitString n` (`n ≥ 1`) with `Fin (2 * 2 ^ (n - 1))`. -/
@[expose] noncomputable def bitStringEquivHalf {n : ℕ} (hn : 1 ≤ n) :
    BitString n ≃ Fin (2 * 2 ^ (n - 1)) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_succ',
      Nat.sub_add_cancel hn])

/-- **Corollary 6.1 (`cor:sub-gaussian`)**: for any fixed `f : BooleanFunction n` (`n ≥ 1`)
and uniformly random balanced `f'`, the correlation `α = 𝔼_x[f(x) f'(x)]` is coupled to two
random variables `(Y, Z)` on a common finite probability space, each having mean `0`, variance
`1 / 2^n`, and sub-Gaussian parameter `3 / √(2^n)`, such that `|α| ≤ |Y| + |Z|` everywhere on the
support. -/
theorem cor_sub_gaussian {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    let N := 2 ^ n
    let h := 2 ^ (n - 1)
    have hN : N = 2 * h := by
      dsimp [N, h]; rw [← pow_succ', Nat.sub_add_cancel hn]
    let e : BitString n ≃ Fin (2 * h) := bitStringEquivHalf hn
    let P_bal : PMF (BitString (2 * h)) :=
      PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
    let U : PMF (BitString (2 * h)) := PMF.uniformOfFintype (BitString (2 * h))
    let joint : PMF (BitString (2 * h) × BitString (2 * h)) :=
      U.bind fun u => (flipToBalanced h u).map fun w => (u, w)
    let V : BitString (2 * h) := fun j => f (e.symm j)
    let α : BitString (2 * h) → ℝ := fun w =>
      (∑ j : Fin (2 * h), signVal (V j) * signVal (w j)) / (N : ℝ)
    let Y : BitString (2 * h) → ℝ := fun u =>
      (∑ j : Fin (2 * h), signVal (V j) * signVal (u j)) / (N : ℝ)
    let Z : BitString (2 * h) → ℝ := fun u =>
      (∑ j : Fin (2 * h), signVal (u j)) / (N : ℝ)
    joint.map Prod.snd = P_bal ∧
    joint.map Prod.fst = U ∧
    pmfExpect U Y = 0 ∧ pmfExpect U (fun u => Y u ^ 2) = 1 / (N : ℝ) ∧
    IsSubGaussian U Y (3 / Real.sqrt N) ∧
    pmfExpect U Z = 0 ∧ pmfExpect U (fun u => Z u ^ 2) = 1 / (N : ℝ) ∧
    IsSubGaussian U Z (3 / Real.sqrt N) ∧
    (∀ p ∈ joint.support, |α p.2| ≤ |Y p.1| + |Z p.1|) := by
  intro N h hN e P_bal U joint V α Y Z
  have hNpos : 1 ≤ 2 * h := by
    have : 0 < 2 ^ (n - 1) := by positivity
    omega
  have hNR : (0 : ℝ) < (N : ℝ) := by positivity
  have hfst : joint.map Prod.fst = U := by
    dsimp [joint]
    rw [PMF.map_bind]
    have h1 : ∀ u, ((flipToBalanced h u).map fun w => (u, w)).map Prod.fst = PMF.pure u :=
      fun u => by
      rw [PMF.map_comp]; exact PMF.map_const _ _
    simp_rw [h1]
    exact PMF.bind_pure U
  have hsnd : joint.map Prod.snd = P_bal := by
    dsimp [joint]
    rw [PMF.map_bind]
    have h1 : ∀ u, ((flipToBalanced h u).map fun w => (u, w)).map Prod.snd = flipToBalanced h u :=
      fun u => by
      rw [PMF.map_comp]; exact PMF.map_id _
    simp_rw [h1]
    exact prop_sampling_from_middle_layer h
  have hZ_stats := fact_sum_symmetric_bernoullis hNpos
  have hZ_mean : pmfExpect U Z = 0 := by
    have h1 : pmfExpect U Z =
      (pmfExpect U fun u => ∑ j : Fin (2 * h), signVal (u j)) / (N : ℝ) := by
      unfold Z; simp only [pmfExpect_eq_sum]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, hZ_stats.1, zero_div]
  have hZ_var : pmfExpect U (fun u => Z u ^ 2) = 1 / (N : ℝ) := by
    have h1 : pmfExpect U (fun u => Z u ^ 2) =
        (pmfExpect U fun u => (∑ j : Fin (2 * h), signVal (u j)) ^ 2) / (N : ℝ) ^ 2 := by
      unfold Z; simp only [pmfExpect_eq_sum]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by rw [div_pow]; ring
    rw [h1, hZ_stats.2.1, ← hN]
    field_simp
  have hZ_sg : IsSubGaussian U Z (3 / Real.sqrt N) := by
    refine ⟨by positivity, ?_⟩
    have hrew : ∀ u : BitString (2 * h),
        Z u ^ 2 / (3 / Real.sqrt N) ^ 2 =
          (∑ j : Fin (2 * h), signVal (u j)) ^ 2 / (3 * Real.sqrt (2 * h)) ^ 2 := by
      intro u
      dsimp [Z]
      have hcast : (2 : ℝ) * (h : ℝ) = (N : ℝ) := by exact_mod_cast hN.symm
      rw [hcast, div_pow, div_pow, mul_pow, Real.sq_sqrt hNR.le]
      field_simp
    simp_rw [hrew]
    simpa [U, Nat.cast_mul, Nat.cast_ofNat] using hZ_stats.2.2.2
  let eV : BitString (2 * h) ≃ BitString (2 * h) :=
    (Function.Involutive.toPerm (f := fun u j => V j ^^ u j)
      (fun u => by funext j; dsimp only; cases V j <;> cases u j <;> rfl))
  have hYV (u : BitString (2 * h)) : Y u = Z (eV u) := by
    dsimp [Y, Z, eV]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change signVal (V j) * signVal (u j) = signVal (V j ^^ u j)
    cases V j <;> cases u j <;> simp [signVal]
  have hY_eq (φ : ℝ → ℝ) : pmfExpect U (fun u => φ (Y u)) = pmfExpect U (fun u => φ (Z u)) := by
    simp_rw [hYV]
    unfold U; simp only [pmfExpect_eq_sum]
    simp only [PMF.uniformOfFintype_apply]
    exact Fintype.sum_equiv eV _ _ fun _ => rfl
  refine ⟨hsnd, hfst,
    by simpa using hY_eq id |>.trans hZ_mean,
    by simpa using hY_eq (· ^ 2) |>.trans hZ_var,
    ⟨by positivity,
      by rw [show (pmfExpect U fun a => Real.exp (Y a ^ 2 / (3 / Real.sqrt N) ^ 2)) =
          pmfExpect U (fun a => Real.exp (Z a ^ 2 / (3 / Real.sqrt N) ^ 2)) from
          hY_eq (fun r => Real.exp (r ^ 2 / (3 / Real.sqrt N) ^ 2))]; exact hZ_sg.2⟩,
    hZ_mean, hZ_var, hZ_sg, ?_⟩
  rintro ⟨u, w⟩ hmem
  rw [PMF.mem_support_bind_iff] at hmem
  obtain ⟨u', -, hmap⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨w', hw', hp⟩ := hmap
  have hu : u = u' := congrArg Prod.fst hp.symm
  have hw : w = w' := congrArg Prod.snd hp.symm
  subst hu; subst hw
  have hbound := (flipToBalanced_support_props hw').2 V
  dsimp [α, Y, Z]
  rw [abs_div, abs_div, abs_div, abs_of_pos hNR, ← add_div]
  exact div_le_div_of_nonneg_right hbound hNR.le

/-- Shared sub-exponential bound `36 / 2^n` for each squared balanced correlation. -/
private theorem isSubExponential_balanced_corr_sq {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    let h := 2 ^ (n - 1)
    let e : BitString n ≃ Fin (2 * h) := bitStringEquivHalf hn
    let P_bal : PMF (BitString (2 * h)) :=
      PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
    let corr (w : BitString (2 * h)) : ℝ :=
      (∑ j : Fin (2 * h), signVal (f (e.symm j)) * signVal (w j)) / (2 ^ n : ℝ)
    IsSubExponential P_bal (fun w => corr w ^ 2) (36 / (2 : ℝ) ^ n) := by
  intro h e P_bal corr
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hMpos : (0 : ℝ) < 36 / (2 : ℝ) ^ n := by positivity
  obtain ⟨hsnd, hfst, _, _, hYsg, _, _, hZsg, hdom⟩ := cor_sub_gaussian hn f
  set U := PMF.uniformOfFintype (BitString (2 * h))
  set joint := U.bind fun u => (flipToBalanced h u).map fun w => (u, w)
  let V : BitString (2 * h) := fun j => f (e.symm j)
  let Y : BitString (2 * h) → ℝ := fun u =>
    (∑ j : Fin (2 * h), signVal (V j) * signVal (u j)) / ((2 ^ n : ℕ) : ℝ)
  let Z : BitString (2 * h) → ℝ := fun u =>
    (∑ j : Fin (2 * h), signVal (u j)) / ((2 ^ n : ℕ) : ℝ)
  refine ⟨hMpos, ?_⟩
  have hpull :
      pmfExpect P_bal (fun w => Real.exp (|corr w ^ 2| / (36 / (2 : ℝ) ^ n))) =
        pmfExpect joint (fun p => Real.exp (corr p.2 ^ 2 / (36 / (2 : ℝ) ^ n))) := by
    change pmfExpect (PMF.uniformOfFinset (middleLayer (2 ^ (n - 1))) _) _ = _
    rw [← hsnd]
    simp only [pmfExpect_eq_sum]
    rw [sum_map_mul]
    refine Finset.sum_congr rfl fun p _ => by rw [abs_of_nonneg (sq_nonneg _)]
  rw [hpull]
  have hpt : ∀ p ∈ joint.support,
      Real.exp (corr p.2 ^ 2 / (36 / (2 : ℝ) ^ n)) ≤
        (Real.exp (Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2) +
          Real.exp (Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2)) / 2 := by
    intro p hp
    have hle : |corr p.2| ≤ |Y p.1| + |Z p.1| := by simpa [corr, V, Y, Z] using hdom p hp
    have hsq : corr p.2 ^ 2 ≤ 2 * Y p.1 ^ 2 + 2 * Z p.1 ^ 2 := by
      have h1 : corr p.2 ^ 2 ≤ (|Y p.1| + |Z p.1|) ^ 2 := by
        rw [← sq_abs (corr p.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      nlinarith [sq_nonneg (|Y p.1| - |Z p.1|), sq_abs (Y p.1), sq_abs (Z p.1)]
    have hdiv :
        corr p.2 ^ 2 / (36 / (2 : ℝ) ^ n) ≤
          (Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2 +
            Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2) / 2 := by
      have hsqN : (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2 = 9 / (2 : ℝ) ^ n := by
        rw [div_pow, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat]; norm_num
      rw [hsqN]
      have h1 : corr p.2 ^ 2 / (36 / (2 : ℝ) ^ n) = corr p.2 ^ 2 * (2 : ℝ) ^ n / 36 := by field_simp
      have h2 : (Y p.1 ^ 2 / (9 / (2 : ℝ) ^ n) + Z p.1 ^ 2 / (9 / (2 : ℝ) ^ n)) / 2 =
          (2 * Y p.1 ^ 2 + 2 * Z p.1 ^ 2) * (2 : ℝ) ^ n / 36 := by field_simp; ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hNpos.le) (by norm_num)
    set a := Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2
    set b := Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2
    have hamgm : Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
      have ha : Real.exp (a / 2) ^ 2 = Real.exp a := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hb : Real.exp (b / 2) ^ 2 = Real.exp b := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hab : Real.exp (a / 2) * Real.exp (b / 2) = Real.exp ((a + b) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (a / 2) - Real.exp (b / 2)), ha, hb, hab]
    exact (Real.exp_le_exp.mpr hdiv).trans hamgm
  calc pmfExpect joint (fun p => Real.exp (corr p.2 ^ 2 / (36 / (2 : ℝ) ^ n)))
      ≤ pmfExpect joint (fun p =>
          (Real.exp (Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2) +
            Real.exp (Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2)) / 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : p ∈ joint.support
        · exact mul_le_mul_of_nonneg_left (hpt p hp) ENNReal.toReal_nonneg
        · rw [(joint.apply_eq_zero_iff p).mpr hp, ENNReal.toReal_zero, zero_mul, zero_mul]
    _ = (pmfExpect U (fun u => Real.exp (Y u ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2)) +
          pmfExpect U (fun u => Real.exp (Z u ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2))) / 2 := by
        have hmap : ∀ g : BitString (2 * h) → ℝ,
            pmfExpect joint (fun p => g p.1) = pmfExpect U g := fun g => by
          rw [← hfst]; simp only [pmfExpect_eq_sum]; exact (sum_map_mul joint Prod.fst g).symm
        have hsplit :
            pmfExpect joint (fun p =>
              (Real.exp (Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2) +
                Real.exp (Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2)) / 2) =
            (pmfExpect joint (fun p => Real.exp (Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2)) +
              pmfExpect joint (fun p =>
                Real.exp (Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2))) / 2 := by
          simp only [pmfExpect_eq_sum]
          have hrew :
              (∑ p, (joint p).toReal * ((Real.exp (Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2) +
                Real.exp (Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2)) / 2)) =
              (∑ p, ((joint p).toReal * Real.exp (Y p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2) +
                (joint p).toReal *
                  Real.exp (Z p.1 ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2))) / 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun p _ => by ring
          rw [hrew, Finset.sum_add_distrib]
        rw [hsplit,
          hmap (fun u => Real.exp (Y u ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2)),
          hmap (fun u => Real.exp (Z u ^ 2 / (3 / Real.sqrt (2 ^ n : ℕ)) ^ 2))]
    _ ≤ (2 + 2) / 2 := by linarith [hYsg.2, hZsg.2]
    _ = 2 := by norm_num

/-- **Lemma 3.4 (`lem:concentration-alphas-proof-overview`)**: for `n ≥ 1`, fixed
`f_1, ..., f_k : BooleanFunction n`, and independent uniformly random balanced `f'_1, ..., f'_k`,
the squared correlations `α_i = 𝔼_x[f_i(x) f'_i(x)]` satisfy
`Pr[∑_{i=1}^k α_i² ≥ t] ≤ exp(-(t * 2^n / 36 - k))`. -/
theorem lem_concentration_alphas {k n : ℕ} (hn : 1 ≤ n)
    (f : Fin k → BooleanFunction n) (t : ℝ) :
    let h := 2 ^ (n - 1)
    let e : BitString n ≃ Fin (2 * h) := bitStringEquivHalf hn
    let P_bal : PMF (BitString (2 * h)) :=
      PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
    let corr (i : Fin k) (w : BitString (2 * h)) : ℝ :=
      (∑ j : Fin (2 * h), signVal (f i (e.symm j)) * signVal (w j)) / (2 ^ n : ℝ)
    ((Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)).toOuterMeasure
      {w | t ≤ ∑ i : Fin k, corr i (w i) ^ 2}).toReal ≤
      Real.exp (-(t * (2 : ℝ) ^ n / 36 - (k : ℝ))) := by
  intro h e P_bal corr
  have hMpos : (0 : ℝ) < 36 / (2 : ℝ) ^ n := by positivity
  have hsubexp : ∀ i : Fin k, IsSubExponential P_bal (fun w => corr i w ^ 2) (36 / (2 : ℝ) ^ n) :=
    fun i => isSubExponential_balanced_corr_sq hn (f i)
  have hbern := fact_bernstein (fun _ : Fin k => P_bal)
    (fun i w => corr i w ^ 2) hMpos hsubexp (t := t)
  have hdiv_eq : t / (36 / (2 : ℝ) ^ n) = t * (2 : ℝ) ^ n / 36 := by field_simp
  rwa [hdiv_eq] at hbern

/-- Exact second moment of the inner-product correlation with a uniformly random balanced string:
for any balanced `V : BitString (2 * h)` with `h ≥ 1`,
`𝔼_{W ~ middleLayer h}[(V · W / (2 * h))²] = 1 / (2 * h - 1)`. -/
theorem expect_balanced_corr_sq {h : ℕ} (hh : 1 ≤ h) (V : BitString (2 * h))
    (hV : weight V = h) :
    let P_bal := PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
    pmfExpect P_bal (fun W => ((∑ j : Fin (2 * h),
      signVal (V j) * signVal (W j)) / (2 * h : ℝ)) ^ 2) =
      1 / (2 * (h : ℝ) - 1) := by
  intro P_bal
  let N : ℕ := 2 * h
  have hN2 : 2 ≤ N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    linarith
  have hcov_const (j₁ l₁ j₂ l₂ : Fin N) (h1 : j₁ ≠ l₁) (h2 : j₂ ≠ l₂) :
      pmfExpect P_bal (fun W => signVal (W j₁) * signVal (W l₁)) =
        pmfExpect P_bal (fun W => signVal (W j₂) * signVal (W l₂)) := by
    let σ₁ : Equiv.Perm (Fin N) := Equiv.swap j₁ j₂
    let σ₂ : Equiv.Perm (Fin N) := Equiv.swap (σ₁ l₁) l₂
    let σ : Equiv.Perm (Fin N) := σ₁.trans σ₂
    have hσj : σ j₁ = j₂ := by
      dsimp [σ, σ₁, σ₂]
      rw [Equiv.swap_apply_left]
      have hne1 : σ₁ l₁ ≠ j₂ := by
        intro heq
        have := σ₁.injective (heq.trans (Equiv.swap_apply_left j₁ j₂).symm)
        exact h1 this.symm
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm h2
    have hσl : σ l₁ = l₂ := by
      dsimp [σ, σ₁, σ₂]
      exact Equiv.swap_apply_left (σ₁ l₁) l₂
    have hperm : P_bal.map (fun W i => W (σ i)) = P_bal := by
      dsimp only [P_bal]
      rw [← prop_sampling_from_middle_layer h, PMF.map_bind]
      have hfl : ∀ U, (flipToBalanced h U).map (fun W i => W (σ i)) =
          flipToBalanced h (fun i => U (σ i)) := flipToBalanced_map_perm h σ
      simp_rw [hfl]
      exact uniformOfFintype_bind_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool))
        (flipToBalanced h)
    conv_lhs => rw [← hperm]
    simp only [pmfExpect_eq_sum]
    rw [sum_map_mul]
    refine Finset.sum_congr rfl fun W _ => by dsimp only; rw [hσj, hσl]
  let j₀ : Fin N := ⟨0, by omega⟩
  let l₀ : Fin N := ⟨1, by omega⟩
  have hjl0 : j₀ ≠ l₀ := by intro h; simp [j₀, l₀] at h
  set c : ℝ := pmfExpect P_bal (fun W => signVal (W j₀) * signVal (W l₀))
  have hsum_zero : ∀ W ∈ P_bal.support, ∑ j : Fin N, signVal (W j) = 0 := by
    intro W hW
    dsimp only [P_bal] at hW
    rw [PMF.mem_support_uniformOfFinset_iff] at hW
    rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin, (Finset.mem_filter.mp hW).2]
    dsimp only [N]; push_cast; ring
  have h0eq : pmfExpect P_bal (fun W => (∑ j : Fin N, signVal (W j)) ^ 2) = 0 := by
    simp only [pmfExpect_eq_sum]
    refine Finset.sum_eq_zero fun W _ => ?_
    by_cases hW : W ∈ P_bal.support
    · rw [hsum_zero W hW]; simp
    · rw [(P_bal.apply_eq_zero_iff W).mpr hW, ENNReal.toReal_zero, zero_mul]
  have hexpand (f : Fin N → ℝ) (hf : ∀ j, f j ^ 2 = 1) :
      pmfExpect P_bal (fun W => (∑ j : Fin N, f j * signVal (W j)) ^ 2) =
        (N : ℝ) + c * ((∑ j : Fin N, f j) ^ 2 - (N : ℝ)) := by
    have hsq (W : BitString N) :
        (∑ j : Fin N, f j * signVal (W j)) ^ 2 =
          (N : ℝ) + ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
            (f j * f l) * (signVal (W j) * signVal (W l)) := by
      rw [sq, Finset.sum_mul]
      have h1 : (∑ j : Fin N, ∑ l : Fin N, (f j * signVal (W j)) * (f l * signVal (W l))) =
          ∑ j : Fin N, ((f j * signVal (W j)) * (f j * signVal (W j)) +
            ∑ l ∈ Finset.univ.erase j, (f j * signVal (W j)) * (f l * signVal (W l))) :=
        Finset.sum_congr rfl fun j _ => (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      rw [Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _, h1, Finset.sum_add_distrib]
      congr 1
      · have hdiag : ∀ j : Fin N, (f j * signVal (W j)) * (f j * signVal (W j)) = 1 := fun j => by
          have hs := signVal_mul_self (W j)
          have hfj := hf j
          calc (f j * signVal (W j)) * (f j * signVal (W j))
              = f j ^ 2 * (signVal (W j) * signVal (W j)) := by ring
            _ = 1 := by rw [hfj, hs, one_mul]
        simp [hdiag]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hsq]
    simp only [pmfExpect_eq_sum]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
      one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ j : Fin N, ∑ W : BitString N, ∑ l ∈ Finset.univ.erase j,
          (P_bal W).toReal * ((f j * f l) * (signVal (W j) * signVal (W l)))) =
        ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, (f j * f l) * c := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlj : j ≠ l := (Finset.mem_erase.mp hl).1.symm
      change ∑ x, (P_bal x).toReal * (f j * f l * (signVal (x j) * signVal (x l))) =
        f j * f l * (pmfExpect P_bal fun W => signVal (W j₀) * signVal (W l₀))
      rw [← hcov_const j l j₀ l₀ hlj hjl0]
      simp only [pmfExpect_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => by ring
    rw [hswap]
    have hsum_off : (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, (f j * f l) * c) =
        c * ((∑ j : Fin N, f j) ^ 2 - (N : ℝ)) := by
      have h2 : (∑ j : Fin N, f j) ^ 2 =
          (N : ℝ) + ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, f j * f l := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have h3 : (∑ j : Fin N, ∑ l : Fin N, f j * f l) =
            ∑ j : Fin N, (f j * f j + ∑ l ∈ Finset.univ.erase j, f j * f l) :=
          Finset.sum_congr rfl fun j _ => (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        rw [h3, Finset.sum_add_distrib]
        congr 1
        simp_rw [← sq, hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      have h4 : (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, (f j * f l) * c) =
          (∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, f j * f l) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      rw [h4, h2]; ring
    exact hsum_off
  have hc_val : c = -1 / ((N : ℝ) - 1) := by
    have h1 := hexpand (fun _ => 1) (fun _ => by norm_num)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    rw [h0eq] at h1
    have hfac : (N : ℝ) * (1 + c * ((N : ℝ) - 1)) = 0 := by linarith
    have hzero' : 1 + c * ((N : ℝ) - 1) = 0 := (mul_eq_zero.mp hfac).resolve_left hNR.ne'
    have hne : ((N : ℝ) - 1) ≠ 0 := hN1.ne'
    field_simp
    linarith
  have hV_sum : ∑ j : Fin N, signVal (V j) = 0 := by
    rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin, hV]
    dsimp only [N]; push_cast; ring
  have hV_sq := hexpand (fun j => signVal (V j)) (fun j => by rw [sq, signVal_mul_self])
  rw [hV_sum, zero_pow two_ne_zero, zero_sub, hc_val] at hV_sq
  have hdiv :
      pmfExpect P_bal (fun W => ((∑ j : Fin N, signVal (V j) * signVal (W j)) / (N : ℝ)) ^ 2) =
        pmfExpect P_bal (fun W => (∑ j : Fin N,
          signVal (V j) * signVal (W j)) ^ 2) / (N : ℝ) ^ 2 := by
    simp only [pmfExpect_eq_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun W _ => by rw [div_pow]; ring
  rw [show (2 * (h : ℝ)) = (N : ℝ) by dsimp only [N]; push_cast; ring, hdiv, hV_sq]
  have hneN : (N : ℝ) ≠ 0 := hNR.ne'
  have hneN1 : ((N : ℝ) - 1) ≠ 0 := hN1.ne'
  field_simp
  ring

/-- Sharper Bernstein concentration of squared balanced-function correlations when `k ≤ 2^(n - 1)`:
absorbs the `-k` term cleanly for `n ≥ 4, t ≥ 9 / 16` (and `n ≥ 2, t ≥ 1`). -/
theorem lem_concentration_alphas_sharp {k n : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 ^ (n - 1))
    (f : Fin k → BooleanFunction n) (hf : ∀ i, IsBalanced (f i)) {t : ℝ}
    (ht : (4 ≤ n ∧ 9 / 16 ≤ t) ∨ 1 ≤ t) :
    let h := 2 ^ (n - 1)
    let e : BitString n ≃ Fin (2 * h) := bitStringEquivHalf (by omega)
    let P_bal : PMF (BitString (2 * h)) :=
      PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
    let corr (i : Fin k) (w : BitString (2 * h)) : ℝ :=
      (∑ j : Fin (2 * h), signVal (f i (e.symm j)) * signVal (w j)) / (2 ^ n : ℝ)
    ((Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)).toOuterMeasure
      {w | t ≤ ∑ i : Fin k, corr i (w i) ^ 2}).toReal ≤
      Real.exp (-(t * (2 : ℝ) ^ n / 30000000)) := by
  intro h e P_bal corr
  classical
  have hN : 2 ^ n = 2 * h := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set M : ℝ := 36 / (2 : ℝ) ^ n
  have hMpos : 0 < M := by positivity
  have hexp_quad (x s : ℝ) (hx : 0 ≤ x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      Real.exp (s * x) ≤ 1 + s * x + 8 * s ^ 2 * Real.exp x := by
    have htail : Real.exp (s * x) - (1 + s * x) ≤ (s * x) ^ 2 * Real.exp (s * x) := by
      have h1 : HasSum (fun m : ℕ => (s * x) ^ m / (m.factorial : ℝ)) (Real.exp (s * x)) := by
        simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (s * x))
      have hshift : HasSum (fun m : ℕ => (s * x) ^ (m + 2) / ((m + 2).factorial : ℝ))
          (Real.exp (s * x) - (1 + s * x)) := by
        have h2 := (hasSum_nat_add_iff' 2).mpr h1
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h2
        simpa [sub_eq_add_neg, add_assoc] using h2
      have hrhs : HasSum (fun m : ℕ => (s * x) ^ 2 * ((s * x) ^ m / (m.factorial : ℝ)))
          ((s * x) ^ 2 * Real.exp (s * x)) := h1.mul_left ((s * x) ^ 2)
      refine hasSum_le (fun m => ?_) hshift hrhs
      have hfac : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hpow : (s * x) ^ (m + 2) = (s * x) ^ 2 * (s * x) ^ m := by rw [pow_add, mul_comm]
      rw [hpow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hs0 hx) m) (by positivity) hfac)
        (sq_nonneg _)
    have hx2 : x ^ 2 ≤ 8 * Real.exp (x / 2) := by
      have h2 := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 2
      rw [div_pow, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at h2
      linarith
    have hprod : (s * x) ^ 2 * Real.exp (s * x) ≤ 8 * s ^ 2 * Real.exp x := by
      have hexp_le : Real.exp (s * x) ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by nlinarith)
      have hcombine : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      calc (s * x) ^ 2 * Real.exp (s * x)
          = s ^ 2 * (x ^ 2 * Real.exp (s * x)) := by ring
        _ ≤ s ^ 2 * ((8 * Real.exp (x / 2)) * Real.exp (x / 2)) := by gcongr
        _ = 8 * s ^ 2 * Real.exp x := by rw [mul_assoc 8, hcombine]; ring
    linarith
  set s : ℝ := 1 / 20000
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 2 := by norm_num [s]
  set lam : ℝ := s / M
  have hlam_pos : 0 < lam := by positivity
  have hcoord (i : Fin k) :
      pmfExpect P_bal (fun w => Real.exp (lam * corr i w ^ 2)) ≤
        Real.exp (s * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) / 36 + 16 * s ^ 2) := by
    have hsubexp : IsSubExponential P_bal (fun w => corr i w ^ 2) M :=
      isSubExponential_balanced_corr_sq (by omega) (f i)
    have hmean_corr : pmfExpect P_bal (fun w => corr i w ^ 2) = 1 / ((2 : ℝ) ^ n - 1) := by
      have hbalV : weight (fun j : Fin (2 * h) => f i (e.symm j)) = h := by
        have hfi := hf i
        rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hfi
        have hw : weight (fun j : Fin (2 * h) => f i (e.symm j)) = weight (f i) := by
          unfold weight
          rw [← Finset.card_map e.symm.toEmbedding]
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.coe_toEmbedding]
          exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hx => ⟨e x, by simpa using hx, by simp⟩⟩
        omega
      have h' := expect_balanced_corr_sq (show 1 ≤ h by
        dsimp [h]; exact Nat.one_le_pow _ _ (by norm_num)) (fun j => f i (e.symm j)) hbalV
      have h2h : (2 * (h : ℝ)) = (2 : ℝ) ^ n := by exact_mod_cast hN.symm
      simpa [corr, h2h] using h'
    have hle1 :
        pmfExpect P_bal (fun w => Real.exp (lam * corr i w ^ 2)) ≤
          1 + (s / M) * pmfExpect P_bal (fun w => corr i w ^ 2) +
            8 * s ^ 2 * pmfExpect P_bal (fun w => Real.exp (corr i w ^ 2 / M)) := by
      have hsum_eq :
          1 + (s / M) * pmfExpect P_bal (fun w => corr i w ^ 2) +
            8 * s ^ 2 * pmfExpect P_bal (fun w => Real.exp (corr i w ^ 2 / M)) =
          pmfExpect P_bal (fun w => 1 + s * (corr i w ^ 2 / M) +
            8 * s ^ 2 * Real.exp (corr i w ^ 2 / M)) := by
        simp only [pmfExpect_eq_sum]
        simp_rw [mul_add, Finset.sum_add_distrib, mul_one, Cslib.Probability.PMF.sum_toReal,
          Finset.mul_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun w _ => by ring
        · refine Finset.sum_congr rfl fun w _ => by ring
      rw [hsum_eq]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hrew : lam * corr i w ^ 2 = s * (corr i w ^ 2 / M) := by dsimp [lam]; ring
      dsimp only
      rw [hrew]
      exact hexp_quad (corr i w ^ 2 / M) s (by positivity) hs0 hs1
    have h2 : pmfExpect P_bal (fun w => Real.exp (corr i w ^ 2 / M)) ≤ 2 := by
      refine le_trans (le_of_eq ?_) hsubexp.2
      refine Finset.sum_congr rfl fun w _ => by dsimp only; rw [abs_of_nonneg (sq_nonneg _)]
    have hratio : (s / M) * (1 / ((2 : ℝ) ^ n - 1)) =
      s * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) / 36 := by
      dsimp [M]; field_simp
    have hle2 :
        pmfExpect P_bal (fun w => Real.exp (lam * corr i w ^ 2)) ≤
          1 + (s * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) / 36 + 16 * s ^ 2) := by
      rw [hmean_corr, hratio] at hle1; nlinarith
    exact hle2.trans (by linarith [Real.add_one_le_exp (s * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) / 36 +
      16 * s ^ 2)])
  set B : ℝ := s * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) / 36 + 16 * s ^ 2
  have hprod_mgf :
      pmfExpect (Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal))
        (fun w => Real.exp (lam * ∑ i : Fin k, corr i (w i) ^ 2)) ≤ Real.exp ((k : ℝ) * B) := by
    simp only [pmfExpect_eq_sum]
    have hprod :
        (∑ w : Fin k → BitString (2 * h),
          (Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal) w).toReal *
            Real.exp (lam * ∑ i : Fin k, corr i (w i) ^ 2)) =
        ∏ i : Fin k, ∑ a : BitString (2 * h), (P_bal a).toReal * Real.exp (lam * corr i a ^ 2) := by
      have hterm (w : Fin k → BitString (2 * h)) :
          (Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal) w).toReal *
            Real.exp (lam * ∑ i : Fin k, corr i (w i) ^ 2) =
          ∏ i : Fin k, (P_bal (w i)).toReal * Real.exp (lam * corr i (w i) ^ 2) := by
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum,
          Finset.prod_mul_distrib]
      simp_rw [hterm]
      exact (Fintype.prod_sum fun i a => (P_bal a).toReal * Real.exp (lam * corr i a ^ 2)).symm
    rw [hprod]
    calc ∏ i : Fin k, ∑ a : BitString (2 * h), (P_bal a).toReal * Real.exp (lam * corr i a ^ 2)
        ≤ ∏ _i : Fin k, Real.exp B := by
          gcongr with i _
          exact hcoord i
      _ = Real.exp ((k : ℝ) * B) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hmarkov :
      ((Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)).toOuterMeasure
        {w | t ≤ ∑ i : Fin k, corr i (w i) ^ 2}).toReal ≤
        Real.exp (-(lam * t - (k : ℝ) * B)) := by
    have hmk :
        Real.exp (lam * t) *
          ((Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)).toOuterMeasure
            {w | t ≤ ∑ i : Fin k, corr i (w i) ^ 2}).toReal ≤
          Real.exp ((k : ℝ) * B) := by
      refine le_trans ?_ hprod_mgf
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [pmfExpect_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hw
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hlam_pos.le)) ENNReal.toReal_nonneg
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * t))).mpr hmk
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]; congr 1; ring
  refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
  have hkR : (k : ℝ) ≤ (2 : ℝ) ^ n / 2 := by
    have hk' : (k : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hk
    have h2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have hlam_eq : lam = (2 : ℝ) ^ n / (36 * 20000) := by dsimp [lam, s, M]; field_simp
  have hB_pos : 0 ≤ B := by
    have : (1 : ℝ) < (2 : ℝ) ^ n := by
      have : 1 < 2 ^ n :=
        (by norm_num : 1 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by norm_num) hn)
      exact_mod_cast this
    have : 0 < (2 : ℝ) ^ n - 1 := by linarith
    dsimp [B]; positivity
  rcases ht with ⟨hn4, ht9⟩ | ht1
  · have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (by norm_num : 16 = 2 ^ 4).le.trans (Nat.pow_le_pow_right (by norm_num) hn4)
    have hfrac : (2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1) ≤ 16 / 15 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hBle : B ≤ (16 / 15 : ℝ) * s / 36 + 16 * s ^ 2 := by
      dsimp [B]
      have : s * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) / 36 ≤ s * (16 / 15) / 36 := by gcongr
      linarith
    have hkB : (k : ℝ) * B ≤ ((2 : ℝ) ^ n / 2) * ((16 / 15 : ℝ) * s / 36 + 16 * s ^ 2) :=
      mul_le_mul hkR hBle hB_pos (by positivity)
    have hscale_t : ((2 : ℝ) ^ n / 2) * ((16 / 15 : ℝ) * s / 36 + 16 * s ^ 2) ≤
        ((16 / 9 : ℝ) * t) * (((2 : ℝ) ^ n / 2) * ((16 / 15 : ℝ) * s / 36 + 16 * s ^ 2)) := by
      have hc : 0 ≤ ((2 : ℝ) ^ n / 2) * ((16 / 15 : ℝ) * s / 36 + 16 * s ^ 2) := by positivity
      nlinarith
    rw [hlam_eq]
    dsimp [s] at hkB hscale_t ⊢
    nlinarith
  · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by norm_num) hn)
    have hfrac : (2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hBle : B ≤ (4 / 3 : ℝ) * s / 36 + 16 * s ^ 2 := by
      dsimp [B]
      have : s * ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) / 36 ≤ s * (4 / 3) / 36 := by gcongr
      linarith
    have hkB : (k : ℝ) * B ≤ ((2 : ℝ) ^ n / 2) * ((4 / 3 : ℝ) * s / 36 + 16 * s ^ 2) :=
      mul_le_mul hkR hBle hB_pos (by positivity)
    have hscale_t : ((2 : ℝ) ^ n / 2) * ((4 / 3 : ℝ) * s / 36 + 16 * s ^ 2) ≤
        t * (((2 : ℝ) ^ n / 2) * ((4 / 3 : ℝ) * s / 36 + 16 * s ^ 2)) := by
      have hc : 0 ≤ ((2 : ℝ) ^ n / 2) * ((4 / 3 : ℝ) * s / 36 + 16 * s ^ 2) := by positivity
      nlinarith
    rw [hlam_eq]
    dsimp [s] at hkB hscale_t ⊢
    nlinarith

end Papers.arxiv_2409_11597
