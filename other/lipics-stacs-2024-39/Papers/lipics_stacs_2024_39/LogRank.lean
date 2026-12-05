module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.SymRank

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Rank Conjecture for Permutation-Invariant Boolean Functions (Section 4)

This module proves **Theorem 6** of `lipics-stacs-2024-39`, establishing the Log-Rank Conjecture
`D(f) = O(log² rank(f))` for every non-trivial total permutation-invariant Boolean function
`f : BitString n → BitString n → Bool`.

Specifically, it formalizes:
- **Lemma 24** (`lemma24_rank_lower`): for every non-constant slice `f_{a,b}`,
  `log rank(f) = Ω(max(log n, min(a, b, n - a, n - b)))`.
- **Lemma 25** (`lemma25_det_upper`): deterministic communication protocol achieving
  `D(f) = O(max_{f_{a,b} non-const} min(a, b, n - a, n - b) * log n)`.
- **Theorem 6** (`theorem6_log_rank`): `D(f) ≤ C * (Real.logb 2 (rank(M_f))) ^ 2`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Finset Matrix

/-! ### Lemma 24: Rank Lower Bound from Non-constant Slice -/

private theorem rank_signMatrix_comap_le {X Y X' Y' : Type*} [Fintype Y] [Fintype Y']
    (f : X → Y → Bool) (α : X' → X) (β : Y' → Y) :
    (signMatrix ℝ fun x' y' ↦ f (α x') (β y')).rank ≤ (signMatrix ℝ f).rank := by
  have heq : (signMatrix ℝ fun x' y' ↦ f (α x') (β y')) = (signMatrix ℝ f).submatrix α β := by
    ext x' y'; rfl
  rw [heq]
  exact Matrix.rank_submatrix_le _ _ _

private theorem bitNot_weight {n : ℕ} (x : BitString n) : weight (bitNot x) = n - weight x := by
  classical
  have h : (univ.filter fun i : Fin n ↦ bitNot x i = true) =
      (univ.filter fun i : Fin n ↦ x i = true)ᶜ := by
    ext i; simp [bitNot_apply]
  change (univ.filter fun i : Fin n ↦ bitNot x i = true).card =
    n - (univ.filter fun i : Fin n ↦ x i = true).card
  rw [h, card_compl, Fintype.card_fin]

private theorem bitAnd_bitNot_left_weight {n : ℕ} (x y : BitString n) :
    weight (bitAnd (bitNot x) y) = weight y - weight (bitAnd x y) := by
  classical
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ bitAnd x y i = true)
      (univ.filter fun i : Fin n ↦ bitAnd (bitNot x) y i = true) := by
    rw [disjoint_filter]
    intro i _ h1 h2
    simp only [bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    exact Bool.false_ne_true (h2.1.symm.trans h1.1)
  have hunion : (univ.filter fun i : Fin n ↦ bitAnd x y i = true) ∪
      (univ.filter fun i : Fin n ↦ bitAnd (bitNot x) y i = true) =
      univ.filter fun i : Fin n ↦ y i = true := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, bitAnd_apply, bitNot_apply,
      Bool.and_eq_true, Bool.not_eq_true']
    cases x i <;> cases y i <;> simp
  have hu := card_union_of_disjoint hdisj
  rw [hunion] at hu
  change weight y = weight (bitAnd x y) + weight (bitAnd (bitNot x) y) at hu
  omega

private theorem sliceNonConstant_flip_left {n a b : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (ha : a ≤ n) (hb : b ≤ n)
    (hnc : SliceNonConstant (ofTotal f) a b) :
    SliceNonConstant (ofTotal fun x y ↦ f (bitNot x) y) (n - a) b := by
  obtain ⟨z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnc
  have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) a b z = some v) :
      z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z := by
    by_contra h
    simp [sliceFun_eq_ite, ha, hb, h] at hz
  have h1 := hfeas z₁ v₁ hz1
  have h2 := hfeas z₂ v₂ hz2
  have hv1 : f (canonicalPair n a b z₁).1 (canonicalPair n a b z₁).2 = v₁ := by
    simpa [sliceFun_eq_ite, ha, hb, h1, ofTotal_apply] using hz1
  have hv2 : f (canonicalPair n a b z₂).1 (canonicalPair n a b z₂).2 = v₂ := by
    simpa [sliceFun_eq_ite, ha, hb, h2, ofTotal_apply] using hz2
  have hz_eval (z : ℕ) (hz : z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z) (v : Bool)
      (hv : f (canonicalPair n a b z).1 (canonicalPair n a b z).2 = v) :
      sliceFun (ofTotal fun x y ↦ f (bitNot x) y) (n - a) b (b - z) = some v := by
    have hfeas' : n - a ≤ n ∧ b ≤ n ∧ b - z ≤ n - a ∧ b - z ≤ b ∧ n - a + b ≤ n + (b - z) := by
      omega
    simp only [sliceFun_eq_ite, hfeas', and_self, ↓reduceIte, ofTotal_apply, Option.some.injEq]
    let p' := canonicalPair n (n - a) b (b - z)
    have hwx : weight (bitNot p'.1) = a := by
      rw [bitNot_weight, weight_canonicalPair_fst (by omega)]; omega
    have hwy : weight p'.2 = b := weight_canonicalPair_snd (by omega) (by omega) (by omega)
    have hwand : weight (bitAnd (bitNot p'.1) p'.2) = z := by
      rw [bitAnd_bitNot_left_weight, hwy,
        weight_bitAnd_canonicalPair (by omega) (by omega) (by omega)]
      omega
    obtain ⟨π, hπx, hπy⟩ := exists_perm_of_weights_eq
      (x := (canonicalPair n a b z).1) (y := (canonicalPair n a b z).2)
      (x' := bitNot p'.1) (y' := p'.2)
      (by rw [weight_canonicalPair_fst ha, hwx])
      (by rw [weight_canonicalPair_snd hz.1 hz.2.1 hz.2.2, hwy])
      (by rw [weight_bitAnd_canonicalPair hz.1 hz.2.1 hz.2.2, hwand])
    have hp := hf (bitNot p'.1) p'.2 π
    simp only [ofTotal_apply, Option.some.injEq] at hp
    rw [hπx, hπy] at hp
    exact hp.symm.trans hv
  refine ⟨b - z₁, b - z₂, v₁, v₂, hz_eval z₁ h1 v₁ hv1, hz_eval z₂ h2 v₂ hv2, hne⟩

private theorem sliceNonConstant_swap {n a b : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (ha : a ≤ n) (hb : b ≤ n)
    (hnc : SliceNonConstant (ofTotal f) a b) :
    SliceNonConstant (ofTotal fun x y ↦ f y x) b a := by
  obtain ⟨z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnc
  have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) a b z = some v) :
      z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z := by
    by_contra h
    simp [sliceFun_eq_ite, ha, hb, h] at hz
  have h1 := hfeas z₁ v₁ hz1
  have h2 := hfeas z₂ v₂ hz2
  have hv1 : f (canonicalPair n a b z₁).1 (canonicalPair n a b z₁).2 = v₁ := by
    simpa [sliceFun_eq_ite, ha, hb, h1, ofTotal_apply] using hz1
  have hv2 : f (canonicalPair n a b z₂).1 (canonicalPair n a b z₂).2 = v₂ := by
    simpa [sliceFun_eq_ite, ha, hb, h2, ofTotal_apply] using hz2
  have hz_eval (z : ℕ) (hz : z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z) (v : Bool)
      (hv : f (canonicalPair n a b z).1 (canonicalPair n a b z).2 = v) :
      sliceFun (ofTotal fun x y ↦ f y x) b a z = some v := by
    have hfeas' : b ≤ n ∧ a ≤ n ∧ z ≤ b ∧ z ≤ a ∧ b + a ≤ n + z := by omega
    simp only [sliceFun_eq_ite, hfeas', and_self, ↓reduceIte, ofTotal_apply, Option.some.injEq]
    let p' := canonicalPair n b a z
    have hwx : weight p'.2 = a := weight_canonicalPair_snd hz.2.1 hz.1 (by omega)
    have hwy : weight p'.1 = b := weight_canonicalPair_fst hb
    have hwand : weight (bitAnd p'.2 p'.1) = z := by
      have hcomm : bitAnd p'.2 p'.1 = bitAnd p'.1 p'.2 := by
        ext i; simp [bitAnd_apply, Bool.and_comm]
      rw [hcomm, weight_bitAnd_canonicalPair hz.2.1 hz.1 (by omega)]
    obtain ⟨π, hπx, hπy⟩ := exists_perm_of_weights_eq
      (x := (canonicalPair n a b z).1) (y := (canonicalPair n a b z).2)
      (x' := p'.2) (y' := p'.1)
      (by rw [weight_canonicalPair_fst ha, hwx])
      (by rw [weight_canonicalPair_snd hz.1 hz.2.1 hz.2.2, hwy])
      (by rw [weight_bitAnd_canonicalPair hz.1 hz.2.1 hz.2.2, hwand])
    have hp := hf p'.2 p'.1 π
    simp only [ofTotal_apply, Option.some.injEq] at hp
    rw [hπx, hπy] at hp
    exact hp.symm.trans hv
  refine ⟨z₁, z₂, v₁, v₂, hz_eval z₁ h1 v₁ hv1, hz_eval z₂ h2 v₂ hv2, hne⟩

private theorem isPermInvariantTotal_flip_left {n : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) :
    IsPermInvariantTotal fun x y ↦ f (bitNot x) y := by
  intro x y π
  have hnot : bitNot (permBitString π x) = permBitString π (bitNot x) := rfl
  simpa [ofTotal_apply, hnot] using hf (bitNot x) y π

private theorem isPermInvariantTotal_swap {n : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) :
    IsPermInvariantTotal fun x y ↦ f y x :=
  fun x y π ↦ hf y x π

private theorem weight_append {m₁ m₂ : ℕ} (u : BitString m₁) (v : BitString m₂) :
    weight (fun i : Fin (m₁ + m₂) ↦
      if h : i.val < m₁ then u ⟨i.val, h⟩ else v ⟨i.val - m₁, by omega⟩) =
      weight u + weight v := by
  classical
  let s : BitString (m₁ + m₂) :=
    fun i ↦ if h : i.val < m₁ then u ⟨i.val, h⟩ else v ⟨i.val - m₁, by omega⟩
  change #(univ.filter fun i : Fin (m₁ + m₂) ↦ s i = true) =
    #(univ.filter fun i : Fin m₁ ↦ u i = true) + #(univ.filter fun i : Fin m₂ ↦ v i = true)
  rw [← Finset.card_disjSum]
  refine card_bij (fun i _ ↦ if h : i.val < m₁ then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val -
    m₁, by omega⟩)
    ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, s] at hi
    split_ifs with h
    · simp only [mem_disjSum, mem_filter, mem_univ, true_and]
      simpa [h] using hi
    · simp only [mem_disjSum, mem_filter, mem_univ, true_and]
      simpa [h] using hi
  · intro i₁ _ i₂ _ heq
    split_ifs at heq
    · exact Fin.ext (Fin.mk.inj (Sum.inl.inj heq))
    · have h := Fin.mk.inj (Sum.inr.inj heq)
      exact Fin.ext (by omega)
  · intro e he
    rcases e with i | j
    · simp only [Finset.inl_mem_disjSum, mem_filter, mem_univ, true_and] at he
      refine ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp [s, i.isLt, he]⟩, ?_⟩
      simp [i.isLt]
    · simp only [Finset.inr_mem_disjSum, mem_filter, mem_univ, true_and] at he
      refine ⟨⟨m₁ + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp [s, he]⟩, ?_⟩
      simp

/-- Concatenate two bitstrings of lengths `m₁` and `m₂`. -/
private def appendBS {m₁ m₂ : ℕ} (u : BitString m₁) (v : BitString m₂) : BitString (m₁ + m₂) :=
  fun i ↦ if h : i.val < m₁ then u ⟨i.val, h⟩ else v ⟨i.val - m₁, by omega⟩

private theorem weight_appendBS {m₁ m₂ : ℕ} (u : BitString m₁) (v : BitString m₂) :
    weight (appendBS u v) = weight u + weight v :=
  weight_append u v

private theorem bitAnd_appendBS {m₁ m₂ : ℕ} (u₁ u₂ : BitString m₁) (v₁ v₂ : BitString m₂) :
    bitAnd (appendBS u₁ v₁) (appendBS u₂ v₂) = appendBS (bitAnd u₁ u₂) (bitAnd v₁ v₂) := by
  ext i
  simp only [bitAnd_apply, appendBS]
  split_ifs <;> rfl

/-- Constant bitstring of length `m` filled with `b`. -/
private def constBS (m : ℕ) (b : Bool) : BitString m := fun _ ↦ b

private theorem weight_constBS_true (m : ℕ) : weight (constBS m true) = m := by
  simp [constBS, weight]

private theorem weight_constBS_false (m : ℕ) : weight (constBS m false) = 0 := by
  simp [constBS, weight]

/-- Reindex a bitstring across an equality of lengths. -/
private def castBS {m n : ℕ} (h : m = n) (u : BitString m) : BitString n :=
  fun i ↦ u ⟨i.val, h ▸ i.isLt⟩

private theorem weight_castBS {m n : ℕ} (h : m = n) (u : BitString m) :
    weight (castBS h u) = weight u := by
  subst h; rfl

private theorem bitAnd_castBS {m n : ℕ} (h : m = n) (u v : BitString m) :
    bitAnd (castBS h u) (castBS h v) = castBS h (bitAnd u v) := by
  subst h; rfl

/-- Core of **Lemma 24** (`a / 1200 ≤ log rank(M_f)`) in the normalized regime `a ≤ b ≤ n / 2`. -/
private theorem lemma24_a_bound {n a b : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (hab : a ≤ b) (hbn : 2 * b ≤ n)
    (hnc : SliceNonConstant (ofTotal f) a b) :
    (a : ℝ) / 1200 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := by
  have han : a ≤ n := by omega
  have hbn' : b ≤ n := by omega
  have hrank2 : 2 ≤ (signMatrix ℝ f).rank :=
    two_le_rank_of_isNonTrivial hf ⟨a, han, b, hbn', hnc⟩
  have hrank_pos : (0 : ℝ) < (signMatrix ℝ f).rank := by
    exact_mod_cast (by omega : 0 < (signMatrix ℝ f).rank)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge_2 : Real.log 2 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hrank2)
  have hlog_nonneg : 0 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (signMatrix ℝ f).rank))
  -- Helper: adjacent transition in `[0, a)` exists since `[0, a]` is the full feasible range.
  let sliceB : ℕ → Bool := fun z ↦ f (canonicalPair n a b z).1 (canonicalPair n a b z).2
  have hslice_eq (z : ℕ) (hz : z ≤ a) :
      sliceFun (ofTotal f) a b z = some (sliceB z) := by
    have hfeas : a ≤ n ∧ b ≤ n ∧ z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z := by omega
    simp [sliceFun_eq_ite, hfeas, sliceB, ofTotal_apply]
  have hval (x y : BitString n) (hx : weight x = a) (hy : weight y = b) :
      f x y = sliceB (weight (bitAnd x y)) := by
    have hza : weight (bitAnd x y) ≤ a := by
      rw [← hx]
      refine card_le_card fun i hi ↦ ?_
      simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
      exact hi.1
    have hfp : ofTotal f x y = sliceFun (ofTotal f) a b (weight (bitAnd x y)) := by
      simpa [hx, hy] using eq_sliceFun_of_isPermInvariant hf x y
    rw [hslice_eq _ hza] at hfp
    exact Option.some.inj hfp
  have ha1 : 1 ≤ a := by
    obtain ⟨z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnc
    by_contra ha0
    have ha_eq : a = 0 := by omega
    subst ha_eq
    have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) 0 b z = some v) : z = 0 := by
      by_contra h
      simp only [sliceFun_eq_ite] at hz
      split_ifs at hz; simp_all
    have e1 := hfeas z₁ v₁ hz1
    have e2 := hfeas z₂ v₂ hz2
    subst e1; subst e2
    exact hne (Option.some.inj (hz1.symm.trans hz2))
  have hn2 : 2 ≤ n := by omega
  have hadj : ∃ c < a, sliceB c ≠ sliceB (c + 1) := by
    obtain ⟨z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnc
    have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) a b z = some v) : z ≤ a := by
      by_contra h
      simp only [sliceFun_eq_ite] at hz
      split_ifs at hz; simp_all
    have hz1a := hfeas z₁ v₁ hz1
    have hz2a := hfeas z₂ v₂ hz2
    have hv1 : sliceB z₁ = v₁ := Option.some.inj ((hslice_eq z₁ hz1a).symm.trans hz1)
    have hv2 : sliceB z₂ = v₂ := Option.some.inj ((hslice_eq z₂ hz2a).symm.trans hz2)
    by_contra hall
    push Not at hall
    have hconst_all : ∀ z ≤ a, sliceB z = sliceB 0 := by
      intro z hz
      induction z with
      | zero => rfl
      | succ k ih => exact (hall k (by omega)).symm.trans (ih (by omega))
    exact hne (hv1.symm.trans ((hconst_all z₁ hz1a).trans ((hconst_all z₂ hz2a).symm.trans hv2)))
  by_cases ha_small : a < 60
  · have : (a : ℝ) / 1200 ≤ Real.log 2 := by
      have : (a : ℝ) ≤ 59 := by exact_mod_cast (by omega : a ≤ 59)
      linarith [Real.log_two_gt_d9]
    exact this.trans hlog_ge_2
  ·   push Not at ha_small
      -- Check Cases 1, 2, 3 on transitions in [0, a).
      by_cases hc1 : ∃ c : ℕ, 4 * a ≤ 7 * c ∧ 5 * c < 3 * a ∧ sliceB c ≠ sliceB (c + 1)
      · obtain ⟨c, hc_lo, hc_hi, hdiff⟩ := hc1
        let k := a / 2
        let k' := (a + 1) / 2
        have hkk' : k + k' = a := by omega
        have hk20 : 21 ≤ k := by omega
        have hnrem : k + k + k + k' + (b - a) + (n - b - 2 * k) = n := by omega
        let α : BitString k → BitString n := fun x ↦ castBS hnrem
          (appendBS (appendBS (appendBS (appendBS (appendBS x (bitNot x)) (constBS k false))
            (constBS k' true)) (constBS (b - a) false)) (constBS (n - b - 2 * k) false))
        let β : BitString k → BitString n := fun y ↦ castBS hnrem
          (appendBS (appendBS (appendBS (appendBS (appendBS y (constBS k false)) (bitNot y))
            (constBS k' true)) (constBS (b - a) true)) (constBS (n - b - 2 * k) false))
        have hwa (x : BitString k) : weight (α x) = a := by
          simp only [α, weight_castBS, weight_appendBS, bitNot_weight, weight_constBS_false,
            weight_constBS_true]
          have hwx : weight x ≤ k := weight_le_length x
          omega
        have hwb (y : BitString k) : weight (β y) = b := by
          simp only [β, weight_castBS, weight_appendBS, bitNot_weight, weight_constBS_false,
            weight_constBS_true]
          have hwy : weight y ≤ k := weight_le_length y
          omega
        have hwand (x y : BitString k) : weight (bitAnd (α x) (β y)) =
          weight (bitAnd x y) + k' := by
          simp only [α, β, bitAnd_castBS, bitAnd_appendBS, weight_castBS, weight_appendBS]
          have h1 : weight (bitAnd (bitNot x) (constBS k false)) = 0 := by
            simp [bitAnd_apply, constBS, weight]
          have h2 : weight (bitAnd (constBS k false) (bitNot y)) = 0 := by
            simp [bitAnd_apply, constBS, weight]
          have h3 : weight (bitAnd (constBS k' true) (constBS k' true)) = k' := by
            simp [bitAnd_apply, constBS, weight]
          have h4 : weight (bitAnd (constBS (b - a) false) (constBS (b - a) true)) = 0 := by
            simp [bitAnd_apply, constBS, weight]
          have h5 : weight (bitAnd (constBS (n - b - 2 * k) false) (constBS (n - b -
            2 * k) false)) = 0 := by
            simp [bitAnd_apply, constBS, weight]
          rw [h1, h2, h3, h4, h5]
          omega
        let D : ℕ → Bool := fun z ↦ sliceB (z + k')
        have hfg : (fun x y : BitString k ↦ D (weight (bitAnd x y))) = fun x y ↦ f (α x) (β y) := by
          funext x y
          rw [hval (α x) (β y) (hwa x) (hwb y), hwand x y]
        have hdiffD : D (c - k') ≠ D (c - k' + 1) := by
          have hck' : k' ≤ c := by omega
          simpa [D, show c - k' + k' = c by omega, show c - k' + 1 + k' =
            c + 1 by omega] using hdiff
        -- Smallest `t ≤ c - k' + 1` with `D t ≠ D 0`:
        have hnonconstD : ∃ i ≤ c - k' + 1, D i ≠ D 0 := by
          by_cases h0 : D (c - k') = D 0
          · exact ⟨c - k' + 1, le_rfl, fun h ↦ hdiffD (h0.trans h.symm)⟩
          · exact ⟨c - k', by omega, h0⟩
        let t := Nat.find hnonconstD
        have ht_spec := Nat.find_spec hnonconstD
        have ht1 : 1 ≤ t := by
          by_contra ht0
          have ht_eq : Nat.find hnonconstD = 0 := by omega
          exact ht_spec.2 (by rw [ht_eq])
        have ht_le : t ≤ c - k' + 1 := ht_spec.1
        have htk : t ≤ k / 2 := by omega
        have hconstD : ∀ i < t, D i = D 0 := by
          intro i hi
          by_contra hne
          exact Nat.find_min hnonconstD hi ⟨by omega, hne⟩
        have hf26 := (log_rank_and_symmetric_ge (by omega : 1 ≤ k) ht1 (by omega : t ≤ k)
          D hconstD ht_spec.2).1
        rw [hfg] at hf26
        have hrank_mono : Real.log ((signMatrix ℝ fun x y ↦ f (α x) (β y)).rank : ℝ) ≤
            Real.log ((signMatrix ℝ f).rank : ℝ) := by
          have h1 := rank_signMatrix_comap_le f α β
          have h2 : 2 ≤ (signMatrix ℝ fun x y ↦ f (α x) (β y)).rank := by
            rw [← hfg]
            exact (log_rank_and_symmetric_ge (by omega : 1 ≤ k) ht1 (by omega : t ≤ k)
              D hconstD ht_spec.2).2
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < _)) (by exact_mod_cast h1)
        have htail : (2 : ℝ) ^ (k - 1) ≤ ∑ i ∈ Finset.Icc t k, (Nat.choose k i : ℝ) := by
          have hk2sum : (2 : ℕ) ^ k ≤ 2 * ∑ i ∈ Finset.Icc t k, Nat.choose k i := by
            have hhalf : ∑ i ∈ Finset.Icc 0 (k / 2), Nat.choose k i ≤
                ∑ i ∈ Finset.Icc (k / 2) k, Nat.choose k i := by
              calc ∑ i ∈ Finset.Icc 0 (k / 2), Nat.choose k i
                  = ∑ i ∈ Finset.Icc (k - k / 2) k, Nat.choose k i := by
                    refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
                    · intro i hi
                      have hi2 := (mem_Icc.mp hi).2
                      exact mem_Icc.mpr ⟨by omega, Nat.sub_le k i⟩
                    · intro i₁ hi₁ i₂ hi₂ h
                      have h1 := (mem_Icc.mp hi₁).2
                      have h2 := (mem_Icc.mp hi₂).2
                      omega
                    · intro j hj
                      have hj1 := (mem_Icc.mp hj).1
                      have hj2 := (mem_Icc.mp hj).2
                      refine ⟨k - j, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
                    · intro i hi
                      exact (Nat.choose_symm (by have := (mem_Icc.mp hi).2; omega)).symm
                _ ≤ ∑ i ∈ Finset.Icc (k / 2) k, Nat.choose k i :=
                    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) le_rfl)
            have hunion : Finset.range (k + 1) =
                Finset.Icc 0 (k / 2) ∪ Finset.Icc (k / 2 + 1) k := by
              ext i; simp only [mem_range, mem_union, mem_Icc]; omega
            have hdisj_u : Disjoint (Finset.Icc 0 (k / 2)) (Finset.Icc (k / 2 + 1) k) := by
              rw [Finset.disjoint_left]
              intro i hi1 hi2
              simp only [mem_Icc] at hi1 hi2
              omega
            calc 2 ^ k = ∑ i ∈ Finset.range (k + 1), Nat.choose k i := (Nat.sum_range_choose k).symm
              _ = ∑ i ∈ Finset.Icc 0 (k / 2), Nat.choose k i +
                    ∑ i ∈ Finset.Icc (k / 2 + 1) k, Nat.choose k i := by
                  rw [hunion, Finset.sum_union hdisj_u]
              _ ≤ 2 * ∑ i ∈ Finset.Icc (k / 2) k, Nat.choose k i := by
                  have hsub : Finset.Icc (k / 2 + 1) k ⊆ Finset.Icc (k / 2) k :=
                    Finset.Icc_subset_Icc (by omega) le_rfl
                  have hs1 := Finset.sum_le_sum_of_subset (f := fun i ↦ Nat.choose k i) hsub
                  omega
              _ ≤ 2 * ∑ i ∈ Finset.Icc t k, Nat.choose k i :=
                  Nat.mul_le_mul_left 2
                    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc htk le_rfl))
          have hpow : (2 : ℕ) ^ (k - 1) ≤ ∑ i ∈ Finset.Icc t k, Nat.choose k i := by
            have hk_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
            omega
          exact_mod_cast hpow
        have hlog_tail : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤
            Real.log (∑ i ∈ Finset.Icc t k, (Nat.choose k i : ℝ)) := by
          calc ((k - 1 : ℕ) : ℝ) * Real.log 2
              = Real.log ((2 : ℝ) ^ (k - 1)) := (Real.log_pow 2 (k - 1)).symm
            _ ≤ Real.log (∑ i ∈ Finset.Icc t k, (Nat.choose k i : ℝ)) :=
                Real.log_le_log (by positivity) htail
        have ha_le_k1 : (a : ℝ) ≤ 3 * ((k - 1 : ℕ) : ℝ) := by
          have : a ≤ 3 * (k - 1) := by omega
          exact_mod_cast this
        have hlog_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hk1_nonneg : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc (a : ℝ) / 1200 ≤ 3 * ((k - 1 : ℕ) : ℝ) / 1200 := by gcongr
          _ ≤ 1 / 20 * (((k - 1 : ℕ) : ℝ) * (1 / 2)) := by linarith
          _ ≤ 1 / 20 * (((k - 1 : ℕ) : ℝ) * Real.log 2) := by gcongr
          _ ≤ 1 / 20 * Real.log (∑ i ∈ Finset.Icc t k, (Nat.choose k i : ℝ)) := by gcongr
          _ ≤ Real.log ((signMatrix ℝ fun x y ↦ f (α x) (β y)).rank : ℝ) := hf26
          _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := hrank_mono
      · -- Case 2 or Case 3
        push Not at hc1
        let L := 3 * a / 5
        have hL_lt : L < a := by omega
        by_cases h2 : ∃ c < L, sliceB c ≠ sliceB (c + 1)
        · -- Case 2: take the largest `c < L` with `sliceB c ≠ sliceB (c + 1)`.
          let cs := (Finset.range L).filter fun c ↦ sliceB c ≠ sliceB (c + 1)
          have hcs_ne : cs.Nonempty := by
            obtain ⟨c, hcl, hcd⟩ := h2
            exact ⟨c, mem_filter.mpr ⟨mem_range.mpr hcl, hcd⟩⟩
          let c := cs.max' hcs_ne
          have hcmem : c ∈ cs := Finset.max'_mem cs hcs_ne
          have hcL : c < L := mem_range.mp (mem_filter.mp hcmem).1
          have hcdiff : sliceB c ≠ sliceB (c + 1) := (mem_filter.mp hcmem).2
          have hc47 : 7 * c < 4 * a := by
            by_contra hge
            push Not at hge
            exact hcdiff (hc1 c hge (by omega))
          have hconst_mid : ∀ z, c + 1 ≤ z → z ≤ L → sliceB z = sliceB (c + 1) := by
            intro z hz1 hz2
            induction z with
            | zero => omega
            | succ k ih =>
              rcases eq_or_lt_of_le hz1 with h_eq | hgt
              · rw [← h_eq]
              · have hk_eq : sliceB k = sliceB (c + 1) := ih (by omega) (by omega)
                have hno : sliceB k = sliceB (k + 1) := by
                  by_contra hdiff'
                  have hk_mem : k ∈ cs := mem_filter.mpr ⟨mem_range.mpr (by omega), hdiff'⟩
                  have hkle := Finset.le_max' cs k hk_mem
                  change k ≤ c at hkle
                  omega
                exact hno.symm.trans hk_eq
          let l' := a - L
          let m := n - (c + (b - a) + 2 * l')
          have hm_len : m + c + (b - a) + l' + l' = n := by omega
          have hm2 : 2 * (L - c) ≤ m := by omega
          let k := L - c
          have hk_pos : 1 ≤ k := by omega
          let α : {x : BitString m // weight x = k} → BitString n := fun x ↦ castBS hm_len
            (appendBS (appendBS (appendBS (appendBS x.1 (constBS c true))
              (constBS (b - a) false)) (constBS l' false)) (constBS l' true))
          let β : {y : BitString m // weight y = k} → BitString n := fun y ↦ castBS hm_len
            (appendBS (appendBS (appendBS (appendBS y.1 (constBS c true))
              (constBS (b - a) true)) (constBS l' true)) (constBS l' false))
          have hwa (x : {x : BitString m // weight x = k}) : weight (α x) = a := by
            simp only [α, weight_castBS, weight_appendBS, weight_constBS_true, weight_constBS_false,
              x.2]
            omega
          have hwb (y : {y : BitString m // weight y = k}) : weight (β y) = b := by
            simp only [β, weight_castBS, weight_appendBS, weight_constBS_true, weight_constBS_false,
              y.2]
            omega
          have hwand (x y : {x : BitString m // weight x = k}) :
              weight (bitAnd (α x) (β y)) = weight (bitAnd x.1 y.1) + c := by
            simp only [α, β, bitAnd_castBS, bitAnd_appendBS, weight_castBS, weight_appendBS]
            have h1 : weight (bitAnd (constBS c true) (constBS c true)) = c := by
              simp [bitAnd_apply, constBS, weight]
            have h2 : weight (bitAnd (constBS (b - a) false) (constBS (b - a) true)) = 0 := by
              simp [bitAnd_apply, constBS, weight]
            have h3 : weight (bitAnd (constBS l' false) (constBS l' true)) = 0 := by
              simp [bitAnd_apply, constBS, weight]
            have h4 : weight (bitAnd (constBS l' true) (constBS l' false)) = 0 := by
              simp [bitAnd_apply, constBS, weight]
            rw [h1, h2, h3, h4]
            omega
          have hsm : signMatrix ℝ (disjWeightFun m k) =
              (if sliceB (c + 1) then (-1 : ℝ) else 1) •
                (signMatrix ℝ fun x y : {x : BitString m // weight x = k} ↦ f (α x) (β y)) := by
            ext x y
            have hval_xy : f (α x) (β y) = sliceB (weight (bitAnd x.1 y.1) + c) := by
              rw [hval (α x) (β y) (hwa x) (hwb y), hwand x y]
            have hle : weight (bitAnd x.1 y.1) ≤ k := by
              refine (card_le_card fun i hi ↦ ?_).trans_eq x.2
              simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
              exact hi.1
            by_cases h0 : weight (bitAnd x.1 y.1) = 0
            · have hne_bool : sliceB c = !sliceB (c + 1) := by
                cases hc0 : sliceB c <;> cases hc1' : sliceB (c + 1) <;> simp_all
              have hfx : f (α x) (β y) = !sliceB (c + 1) := by
                rw [hval_xy, h0, zero_add, hne_bool]
              simp only [signMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
                disjWeightFun_apply, h0, decide_true, hfx]
              cases hc1' : sliceB (c + 1) <;> simp
            · have hpos : c + 1 ≤ weight (bitAnd x.1 y.1) + c := by omega
              have hup : weight (bitAnd x.1 y.1) + c ≤ L := by omega
              have hfx : f (α x) (β y) = sliceB (c + 1) := by
                rw [hval_xy, hconst_mid _ hpos hup]
              simp only [signMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
                disjWeightFun_apply, h0, decide_false, hfx]
              cases hc1' : sliceB (c + 1) <;> simp
          have hrank_disj : (signMatrix ℝ (disjWeightFun m k)).rank ≤ (signMatrix ℝ f).rank := by
            rw [hsm]
            exact (Matrix.rank_smul_le _ _).trans (rank_signMatrix_comap_le f α β)
          have hkpow : 2 ^ k - 1 ≤ (signMatrix ℝ f).rank := by
            have h1 : m.choose k - 1 ≤ (signMatrix ℝ (disjWeightFun m k)).rank :=
              rank_disjWeight_ge hm2
            have h2 : 2 ^ k ≤ m.choose k := two_pow_le_choose_of_two_mul_le hm2
            omega
          have hk2 : 2 ≤ k := by omega
          have h2_k1 : 2 ^ (k - 1) ≤ (signMatrix ℝ f).rank := by
            have h1 : 2 ^ (k - 1) + 1 ≤ 2 ^ k := by
              have hk' : k = k - 1 + 1 := by omega
              conv_rhs => rw [hk', pow_succ']
              have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
              omega
            omega
          have hlog_k1 : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤
            Real.log ((signMatrix ℝ f).rank : ℝ) := by
            calc ((k - 1 : ℕ) : ℝ) * Real.log 2
                = Real.log ((2 : ℝ) ^ (k - 1)) := (Real.log_pow 2 (k - 1)).symm
              _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
                  Real.log_le_log (by positivity) (by exact_mod_cast h2_k1)
          have ha_le : (a : ℝ) ≤ 93 * ((k - 1 : ℕ) : ℝ) := by
            have : a ≤ 93 * (k - 1) := by omega
            exact_mod_cast this
          have hlog_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          calc (a : ℝ) / 1200 ≤ 93 * ((k - 1 : ℕ) : ℝ) / 1200 := by gcongr
            _ ≤ ((k - 1 : ℕ) : ℝ) * (1 / 2) := by linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
            _ ≤ ((k - 1 : ℕ) : ℝ) * Real.log 2 := by gcongr
            _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := hlog_k1
        · -- Case 3: `sliceB` is constant on `[0, L]`.
          push Not at h2
          have hconst_L : ∀ z ≤ L, sliceB z = sliceB 0 := by
            intro z hz
            induction z with
            | zero => rfl
            | succ k ih => exact (h2 k (by omega)).symm.trans (ih (by omega))
          obtain ⟨c₀, hc₀_lt, hc₀_diff⟩ := hadj
          -- Search over `z ≤ a` for `sliceB z ≠ sliceB 0`.
          have hex_neq : ∃ z ≤ a, sliceB z ≠ sliceB 0 := by
            by_cases hc0 : sliceB c₀ = sliceB 0
            · exact ⟨c₀ + 1, by omega, fun h ↦ hc₀_diff (hc0.trans h.symm)⟩
            · exact ⟨c₀, by omega, hc0⟩
          let r := Nat.find hex_neq
          have hr_spec := Nat.find_spec hex_neq
          have hr_le : r ≤ a := hr_spec.1
          have hr_const : ∀ z < r, sliceB z = sliceB 0 := fun z hz ↦ by
            by_contra hne
            exact Nat.find_min hex_neq hz ⟨by omega, hne⟩
          have hr_gtL : L < r := by
            by_contra hle
            exact hr_spec.2 (hconst_L r (by omega))
          let d := a - r
          let m := n - (b - a) - 2 * d
          have hm_len : m + (b - a) + d + d = n := by omega
          have hm2r : 2 * r ≤ m := by omega
          let α : {x : BitString m // weight x = r} → BitString n := fun x ↦ castBS hm_len
            (appendBS (appendBS (appendBS x.1 (constBS (b - a) false)) (constBS d true))
              (constBS d false))
          let β : {y : BitString m // weight y = r} → BitString n := fun y ↦ castBS hm_len
            (appendBS (appendBS (appendBS y.1 (constBS (b - a) true)) (constBS d false))
              (constBS d true))
          have hwa (x : {x : BitString m // weight x = r}) : weight (α x) = a := by
            simp only [α, weight_castBS, weight_appendBS, weight_constBS_false, weight_constBS_true,
              x.2]
            omega
          have hwb (y : {y : BitString m // weight y = r}) : weight (β y) = b := by
            simp only [β, weight_castBS, weight_appendBS, weight_constBS_false, weight_constBS_true,
              y.2]
            omega
          have hwand (x y : {x : BitString m // weight x = r}) :
              weight (bitAnd (α x) (β y)) = weight (bitAnd x.1 y.1) := by
            simp only [α, β, bitAnd_castBS, bitAnd_appendBS, weight_castBS, weight_appendBS]
            have h1 : weight (bitAnd (constBS (b - a) false) (constBS (b - a) true)) = 0 := by
              simp [bitAnd_apply, constBS, weight]
            have h2 : weight (bitAnd (constBS d true) (constBS d false)) = 0 := by
              simp [bitAnd_apply, constBS, weight]
            have h3 : weight (bitAnd (constBS d false) (constBS d true)) = 0 := by
              simp [bitAnd_apply, constBS, weight]
            rw [h1, h2, h3]
            omega
          have hsm : signMatrix ℝ (eqWeightFun m r) =
              (if sliceB 0 then (-1 : ℝ) else 1) •
                (signMatrix ℝ fun x y : {x : BitString m // weight x = r} ↦ f (α x) (β y)) := by
            ext x y
            have hval_xy : f (α x) (β y) = sliceB (weight (bitAnd x.1 y.1)) := by
              rw [hval (α x) (β y) (hwa x) (hwb y), hwand x y]
            have hle : weight (bitAnd x.1 y.1) ≤ r := by
              refine (card_le_card fun i hi ↦ ?_).trans_eq x.2
              simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
              exact hi.1
            have hxy_eq : x = y ↔ weight (bitAnd x.1 y.1) = r := by
              constructor
              · rintro rfl
                have hand_self : bitAnd x.1 x.1 = x.1 := by ext i; simp [bitAnd_apply]
                rw [hand_self, x.2]
              · intro hw
                apply Subtype.ext
                have hsub1 : (univ.filter fun i : Fin m ↦ bitAnd x.1 y.1 i = true) ⊆
                    (univ.filter fun i : Fin m ↦ x.1 i = true) := by
                  intro i hi
                  simp only [mem_filter, mem_univ, true_and, bitAnd_apply,
                    Bool.and_eq_true] at hi ⊢
                  exact hi.1
                have hsub2 : (univ.filter fun i : Fin m ↦ bitAnd x.1 y.1 i = true) ⊆
                    (univ.filter fun i : Fin m ↦ y.1 i = true) := by
                  intro i hi
                  simp only [mem_filter, mem_univ, true_and, bitAnd_apply,
                    Bool.and_eq_true] at hi ⊢
                  exact hi.2
                have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by
                  change weight (bitAnd x.1 y.1) ≥ weight x.1
                  rw [hw, x.2])
                have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by
                  change weight (bitAnd x.1 y.1) ≥ weight y.1
                  rw [hw, y.2])
                have heq12 := heq1.symm.trans heq2
                ext i
                have hi1 := Finset.ext_iff.mp heq12 i
                simp only [mem_filter, mem_univ, true_and] at hi1
                cases hx : x.1 i <;> cases hy : y.1 i <;> simp_all
            by_cases hxy : x = y
            · subst hxy
              have hwr := hxy_eq.mp rfl
              have hne_bool : sliceB r = !sliceB 0 := by
                have hdiff_r : sliceB r ≠ sliceB 0 := hr_spec.2
                cases hr0 : sliceB 0 <;> cases hrr : sliceB r <;> simp_all
              have hfx : f (α x) (β x) = !sliceB 0 := by rw [hval_xy, hwr, hne_bool]
              simp only [signMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
                eqWeightFun_apply, decide_true]
              simp [hfx]
              cases hs0 : sliceB 0 <;> simp
            · have hwr : weight (bitAnd x.1 y.1) < r :=
                lt_of_le_of_ne hle fun h ↦ hxy (hxy_eq.mpr h)
              have hfx : f (α x) (β y) = sliceB 0 := by rw [hval_xy, hr_const _ hwr]
              simp only [signMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
                eqWeightFun_apply, hxy, decide_false]
              simp [hfx]
              cases hs0 : sliceB 0 <;> simp
          have hrank_eq : (signMatrix ℝ (eqWeightFun m r)).rank ≤ (signMatrix ℝ f).rank := by
            rw [hsm]
            exact (Matrix.rank_smul_le _ _).trans (rank_signMatrix_comap_le f α β)
          have hrpow : 2 ^ r - 1 ≤ (signMatrix ℝ f).rank := by
            have h1 : m.choose r - 1 ≤ (signMatrix ℝ (eqWeightFun m r)).rank :=
              rank_eqWeight_ge m r
            have h2 : 2 ^ r ≤ m.choose r := two_pow_le_choose_of_two_mul_le hm2r
            omega
          have h2_r1 : 2 ^ (r - 1) ≤ (signMatrix ℝ f).rank := by
            have h1 : 2 ^ (r - 1) + 1 ≤ 2 ^ r := by
              have hr' : r = r - 1 + 1 := by omega
              conv_rhs => rw [hr', pow_succ']
              have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
              omega
            omega
          have hlog_r1 : ((r - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := by
            calc ((r - 1 : ℕ) : ℝ) * Real.log 2
                = Real.log ((2 : ℝ) ^ (r - 1)) := (Real.log_pow 2 (r - 1)).symm
              _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
                  Real.log_le_log (by positivity) (by exact_mod_cast h2_r1)
          have ha_le : (a : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by
            have : a ≤ 2 * (r - 1) := by omega
            exact_mod_cast this
          have hlog_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          calc (a : ℝ) / 1200 ≤ 2 * ((r - 1 : ℕ) : ℝ) / 1200 := by gcongr
            _ ≤ ((r - 1 : ℕ) : ℝ) * (1 / 2) := by linarith [Nat.cast_nonneg (α := ℝ) (r - 1)]
            _ ≤ ((r - 1 : ℕ) : ℝ) * Real.log 2 := by gcongr
            _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := hlog_r1

/-- Core of **Lemma 24** in the normalized regime `a ≤ b ≤ n / 2` (so `2 * b ≤ n`). -/
private theorem lemma24_normalized {n a b : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (hab : a ≤ b) (hbn : 2 * b ≤ n)
    (hnc : SliceNonConstant (ofTotal f) a b) :
    1 / 1200 * max (Real.log n) (a : ℝ) ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := by
  have han : a ≤ n := by omega
  have hbn' : b ≤ n := by omega
  have hrank2 : 2 ≤ (signMatrix ℝ f).rank :=
    two_le_rank_of_isNonTrivial hf ⟨a, han, b, hbn', hnc⟩
  have hrank_pos : (0 : ℝ) < (signMatrix ℝ f).rank := by
    exact_mod_cast (by omega : 0 < (signMatrix ℝ f).rank)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge_2 : Real.log 2 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hrank2)
  have hlog_nonneg : 0 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (signMatrix ℝ f).rank))
  have ha_bound : (a : ℝ) / 1200 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
    lemma24_a_bound hf hab hbn hnc
  let sliceB : ℕ → Bool := fun z ↦ f (canonicalPair n a b z).1 (canonicalPair n a b z).2
  have hslice_eq (z : ℕ) (hz : z ≤ a) :
      sliceFun (ofTotal f) a b z = some (sliceB z) := by
    have hfeas : a ≤ n ∧ b ≤ n ∧ z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z := by omega
    simp [sliceFun_eq_ite, hfeas, sliceB, ofTotal_apply]
  have hval (x y : BitString n) (hx : weight x = a) (hy : weight y = b) :
      f x y = sliceB (weight (bitAnd x y)) := by
    have hza : weight (bitAnd x y) ≤ a := by
      rw [← hx]
      refine card_le_card fun i hi ↦ ?_
      simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
      exact hi.1
    have hfp : ofTotal f x y = sliceFun (ofTotal f) a b (weight (bitAnd x y)) := by
      simpa [hx, hy] using eq_sliceFun_of_isPermInvariant hf x y
    rw [hslice_eq _ hza] at hfp
    exact Option.some.inj hfp
  have ha1 : 1 ≤ a := by
    obtain ⟨z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnc
    by_contra ha0
    have ha_eq : a = 0 := by omega
    subst ha_eq
    have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) 0 b z = some v) : z = 0 := by
      by_contra h
      simp only [sliceFun_eq_ite] at hz
      split_ifs at hz; simp_all
    have e1 := hfeas z₁ v₁ hz1
    have e2 := hfeas z₂ v₂ hz2
    subst e1; subst e2
    exact hne (Option.some.inj (hz1.symm.trans hz2))
  have hadj : ∃ c < a, sliceB c ≠ sliceB (c + 1) := by
    obtain ⟨z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnc
    have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) a b z = some v) : z ≤ a := by
      by_contra h
      simp only [sliceFun_eq_ite] at hz
      split_ifs at hz; simp_all
    have hz1a := hfeas z₁ v₁ hz1
    have hz2a := hfeas z₂ v₂ hz2
    have hv1 : sliceB z₁ = v₁ := Option.some.inj ((hslice_eq z₁ hz1a).symm.trans hz1)
    have hv2 : sliceB z₂ = v₂ := Option.some.inj ((hslice_eq z₂ hz2a).symm.trans hz2)
    by_contra hall
    push Not at hall
    have hconst_all : ∀ z ≤ a, sliceB z = sliceB 0 := by
      intro z hz
      induction z with
      | zero => rfl
      | succ k ih => exact (hall k (by omega)).symm.trans (ih (by omega))
    exact hne (hv1.symm.trans ((hconst_all z₁ hz1a).trans ((hconst_all z₂ hz2a).symm.trans hv2)))
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_bound : Real.log n / 1200 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := by
    by_cases han4 : a ≤ n / 4
    · by_cases hn16 : n < 16
      · have hlogn : Real.log n ≤ 4 * Real.log 2 := by
          calc Real.log n ≤ Real.log ((2 : ℝ) ^ 4) :=
                Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ 2 ^ 4))
            _ = 4 * Real.log 2 := Real.log_pow 2 4
        calc Real.log n / 1200 ≤ 4 * Real.log 2 / 1200 := by gcongr
          _ ≤ Real.log 2 := by linarith [hlog2_pos]
          _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := hlog_ge_2
      · push Not at hn16
        obtain ⟨c, hca, hcdiff⟩ := hadj
        let n' := n - (a + b - c - 2)
        have hn'_ge : n / 4 + 2 ≤ n' := by omega
        have hlen : n' + c + (a - c - 1) + (b - c - 1) = n := by omega
        have hn'2 : 2 * 1 ≤ n' := by omega
        let α : {x : BitString n' // weight x = 1} → BitString n := fun x ↦ castBS hlen
          (appendBS (appendBS (appendBS x.1 (constBS c true)) (constBS (a - c - 1) true))
            (constBS (b - c - 1) false))
        let β : {y : BitString n' // weight y = 1} → BitString n := fun y ↦ castBS hlen
          (appendBS (appendBS (appendBS y.1 (constBS c true)) (constBS (a - c - 1) false))
            (constBS (b - c - 1) true))
        have hwa (x : {x : BitString n' // weight x = 1}) : weight (α x) = a := by
          simp only [α, weight_castBS, weight_appendBS, weight_constBS_true, weight_constBS_false,
            x.2]
          omega
        have hwb (y : {y : BitString n' // weight y = 1}) : weight (β y) = b := by
          simp only [β, weight_castBS, weight_appendBS, weight_constBS_true, weight_constBS_false,
            y.2]
          omega
        have hwand (x y : {x : BitString n' // weight x = 1}) :
            weight (bitAnd (α x) (β y)) = weight (bitAnd x.1 y.1) + c := by
          simp only [α, β, bitAnd_castBS, bitAnd_appendBS, weight_castBS, weight_appendBS]
          have h1 : weight (bitAnd (constBS c true) (constBS c true)) = c := by
            simp [bitAnd_apply, constBS, weight]
          have h2 : weight (bitAnd (constBS (a - c - 1) true) (constBS (a - c - 1) false)) = 0 := by
            simp [bitAnd_apply, constBS, weight]
          have h3 : weight (bitAnd (constBS (b - c - 1) false) (constBS (b - c - 1) true)) = 0 := by
            simp [bitAnd_apply, constBS, weight]
          rw [h1, h2, h3]
          omega
        have hsm : signMatrix ℝ (disjWeightFun n' 1) =
            (if sliceB (c + 1) then (-1 : ℝ) else 1) •
              (signMatrix ℝ fun x y : {x : BitString n' // weight x = 1} ↦ f (α x) (β y)) := by
          ext x y
          have hval_xy : f (α x) (β y) = sliceB (weight (bitAnd x.1 y.1) + c) := by
            rw [hval (α x) (β y) (hwa x) (hwb y), hwand x y]
          have hle : weight (bitAnd x.1 y.1) ≤ 1 := by
            refine (card_le_card fun i hi ↦ ?_).trans_eq x.2
            simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
            exact hi.1
          by_cases h0 : weight (bitAnd x.1 y.1) = 0
          · have hne_bool : sliceB c = !sliceB (c + 1) := by
              cases hc0 : sliceB c <;> cases hc1' : sliceB (c + 1) <;> simp_all
            have hfx : f (α x) (β y) = !sliceB (c + 1) := by
              rw [hval_xy, h0, zero_add, hne_bool]
            simp only [signMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
              disjWeightFun_apply, h0, decide_true, hfx]
            cases hc1' : sliceB (c + 1) <;> simp
          · have h1 : weight (bitAnd x.1 y.1) = 1 := by omega
            have hfx : f (α x) (β y) = sliceB (c + 1) := by
              rw [hval_xy, h1, add_comm]
            simp only [signMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
              disjWeightFun_apply, h0, decide_false, hfx]
            cases hc1' : sliceB (c + 1) <;> simp
        have hrank_disj : n' - 1 ≤ (signMatrix ℝ f).rank := by
          have h1 : n'.choose 1 - 1 ≤ (signMatrix ℝ (disjWeightFun n' 1)).rank :=
            rank_disjWeight_ge hn'2
          rw [Nat.choose_one_right] at h1
          have h2 : (signMatrix ℝ (disjWeightFun n' 1)).rank ≤ (signMatrix ℝ f).rank := by
            rw [hsm]
            exact (Matrix.rank_smul_le _ _).trans (rank_signMatrix_comap_le f α β)
          omega
        have hn_le_sq : n ≤ (signMatrix ℝ f).rank ^ 2 := by
          have h5 : 5 ≤ n' - 1 := by omega
          have hn4' : n ≤ 4 * (n' - 1) := by omega
          have hr5 : 5 ≤ (signMatrix ℝ f).rank := by omega
          have hsq : 4 * (signMatrix ℝ f).rank ≤ (signMatrix ℝ f).rank * (signMatrix ℝ f).rank :=
            Nat.mul_le_mul_right _ (by omega)
          calc n ≤ 4 * (n' - 1) := hn4'
            _ ≤ 4 * (signMatrix ℝ f).rank := Nat.mul_le_mul_left 4 hrank_disj
            _ ≤ (signMatrix ℝ f).rank * (signMatrix ℝ f).rank := hsq
            _ = (signMatrix ℝ f).rank ^ 2 := (sq _).symm
        have hlog_sq : Real.log n ≤ 2 * Real.log ((signMatrix ℝ f).rank : ℝ) := by
          calc Real.log n ≤ Real.log (((signMatrix ℝ f).rank : ℝ) ^ 2) :=
                Real.log_le_log (by positivity) (by exact_mod_cast hn_le_sq)
            _ = 2 * Real.log ((signMatrix ℝ f).rank : ℝ) := Real.log_pow _ _
        calc Real.log n / 1200 ≤ 2 * Real.log ((signMatrix ℝ f).rank : ℝ) / 1200 := by gcongr
          _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := by
              linarith [hlog_nonneg]
    · push Not at han4
      by_cases hn100 : n < 100
      · have hlogn : Real.log n ≤ 7 * Real.log 2 := by
          calc Real.log n ≤ Real.log ((2 : ℝ) ^ 7) :=
                Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ 2 ^ 7))
            _ = 7 * Real.log 2 := Real.log_pow 2 7
        calc Real.log n / 1200 ≤ 7 * Real.log 2 / 1200 := by gcongr
          _ ≤ Real.log 2 := by linarith [hlog2_pos]
          _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := hlog_ge_2
      · push Not at hn100
        have hn_posR : (0 : ℝ) < n := by positivity
        have hsqn10 : 10 ≤ Real.sqrt n := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 10 ^ 2 ≤ n))
        have hsqrt_pos : 0 < Real.sqrt n := by linarith
        have hlog_sqrt : Real.log n ≤ 2 * Real.sqrt n := by
          have h1 : Real.log n = 2 * Real.log (Real.sqrt n) := by
            conv_lhs => rw [← Real.sq_sqrt hn_posR.le, Real.log_pow]
            ring
          have h2 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 :=
            Real.log_le_sub_one_of_pos hsqrt_pos
          linarith
        have h5sqrt : 10 * Real.sqrt n ≤ (n : ℝ) := by
          calc 10 * Real.sqrt n ≤ Real.sqrt n * Real.sqrt n := by gcongr
            _ = n := Real.mul_self_sqrt hn_posR.le
        have hn_le_a : (n : ℝ) ≤ 5 * (a : ℝ) := by
          have : n ≤ 5 * a := by omega
          exact_mod_cast this
        have hlog_le_a : Real.log n ≤ (a : ℝ) := by linarith
        calc Real.log n / 1200 ≤ (a : ℝ) / 1200 := by gcongr
          _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := ha_bound
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le (by linarith) (by linarith)

/-- **Lemma 24**: For any non-trivial total permutation-invariant function `f` and any weights
`a, b ≤ n` such that `f_{a,b}` is non-constant,
`log rank(M_f) = Ω(max(log n, min(a, b, n - a, n - b)))`. -/
theorem lemma24_rank_lower {n a b : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (ha : a ≤ n) (hb : b ≤ n)
    (hnc : SliceNonConstant (ofTotal f) a b) :
    1 / 1200 * max (Real.log n) (min (min a b) (min (n - a) (n - b)) : ℝ) ≤
      Real.log ((signMatrix ℝ f).rank : ℝ) := by
  let minAB := min (min a b) (min (n - a) (n - b))
  have h1 : ∀ (a' b' : ℕ) (f' : BitString n → BitString n → Bool),
      IsPermInvariantTotal f' → a' ≤ n → b' ≤ n → SliceNonConstant (ofTotal f') a' b' →
      (signMatrix ℝ f').rank ≤ (signMatrix ℝ f).rank →
      a' ≤ n / 2 → b' ≤ n / 2 →
      minAB ≤ min a' b' →
      1 / 1200 * max (Real.log n) (minAB : ℝ) ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := by
    intro a' b' f' hf' ha' hb' hnc' hrank_le ha2 hb2 hmin
    have hlog_mono : Real.log ((signMatrix ℝ f').rank : ℝ) ≤
      Real.log ((signMatrix ℝ f).rank : ℝ) := by
      have hr2 : 2 ≤ (signMatrix ℝ f').rank :=
        two_le_rank_of_isNonTrivial hf' ⟨a', ha', b', hb', hnc'⟩
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < _)) (by exact_mod_cast hrank_le)
    by_cases hab' : a' ≤ b'
    · have hnorm := lemma24_normalized hf' hab' (by omega) hnc'
      have hma : (minAB : ℝ) ≤ a' := by exact_mod_cast hmin.trans (min_le_left _ _)
      have hmax : max (Real.log n) (minAB : ℝ) ≤ max (Real.log n) (a' : ℝ) :=
        max_le_max le_rfl hma
      linarith
    · push Not at hab'
      have hf'_swap := isPermInvariantTotal_swap hf'
      have hnc'_swap := sliceNonConstant_swap hf' ha' hb' hnc'
      have hnorm := lemma24_normalized hf'_swap (by omega) (by omega) hnc'_swap
      have hrank_swap : (signMatrix ℝ fun x y ↦ f' y x).rank ≤ (signMatrix ℝ f').rank := by
        have : signMatrix ℝ (fun x y ↦ f' y x) = (signMatrix ℝ f')ᵀ := by ext x y; rfl
        rw [this, Matrix.rank_transpose]
      have hr2 : 2 ≤ (signMatrix ℝ fun x y ↦ f' y x).rank :=
        two_le_rank_of_isNonTrivial hf'_swap ⟨b', hb', a', ha', hnc'_swap⟩
      have hlog_swap : Real.log ((signMatrix ℝ fun x y ↦ f' y x).rank : ℝ) ≤
          Real.log ((signMatrix ℝ f').rank : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < _)) (by exact_mod_cast hrank_swap)
      have hmb : (minAB : ℝ) ≤ b' := by exact_mod_cast hmin.trans (min_le_right _ _)
      have hmax : max (Real.log n) (minAB : ℝ) ≤ max (Real.log n) (b' : ℝ) :=
        max_le_max le_rfl hmb
      linarith
  have hcast_min : (minAB : ℝ) =
      min (min (a : ℝ) (b : ℝ)) (min ((n : ℝ) - a) ((n : ℝ) - b)) := by
    simp only [minAB, Nat.cast_min, Nat.cast_sub ha, Nat.cast_sub hb]
  rw [← hcast_min]
  by_cases ha2 : a ≤ n / 2 <;> by_cases hb2 : b ≤ n / 2
  · exact h1 a b f hf ha hb hnc le_rfl ha2 hb2 (min_le_left _ _)
  · have hb' : n - b ≤ n / 2 := by omega
    let g := fun x y ↦ f x (bitNot y)
    have hg : IsPermInvariantTotal g := by
      have h1' := isPermInvariantTotal_swap hf
      have h2' := isPermInvariantTotal_flip_left h1'
      exact isPermInvariantTotal_swap h2'
    have hnc_g : SliceNonConstant (ofTotal g) a (n - b) := by
      have h1' := sliceNonConstant_swap hf ha hb hnc
      have h2' := sliceNonConstant_flip_left (isPermInvariantTotal_swap hf) hb ha h1'
      exact sliceNonConstant_swap (isPermInvariantTotal_flip_left (isPermInvariantTotal_swap hf))
        (by omega) ha h2'
    have hrank_g : (signMatrix ℝ g).rank ≤ (signMatrix ℝ f).rank :=
      rank_signMatrix_comap_le f id bitNot
    exact h1 a (n - b) g hg ha (by omega) hnc_g hrank_g ha2 hb' (by
      simp only [minAB]; omega)
  · have ha' : n - a ≤ n / 2 := by omega
    let g := fun x y ↦ f (bitNot x) y
    have hg := isPermInvariantTotal_flip_left hf
    have hnc_g := sliceNonConstant_flip_left hf ha hb hnc
    have hrank_g : (signMatrix ℝ g).rank ≤ (signMatrix ℝ f).rank :=
      rank_signMatrix_comap_le f bitNot id
    exact h1 (n - a) b g hg (by omega) hb hnc_g hrank_g ha' hb2 (by
      simp only [minAB]; omega)
  · have ha' : n - a ≤ n / 2 := by omega
    have hb' : n - b ≤ n / 2 := by omega
    let g := fun x y ↦ f (bitNot x) (bitNot y)
    have hg : IsPermInvariantTotal g := by
      have h1' := isPermInvariantTotal_flip_left hf
      have h2' := isPermInvariantTotal_swap h1'
      have h3' := isPermInvariantTotal_flip_left h2'
      exact isPermInvariantTotal_swap h3'
    have hnc_g : SliceNonConstant (ofTotal g) (n - a) (n - b) := by
      have h1' := sliceNonConstant_flip_left hf ha hb hnc
      have h2' := sliceNonConstant_swap (isPermInvariantTotal_flip_left hf) (by omega) hb h1'
      have h3' := sliceNonConstant_flip_left
        (isPermInvariantTotal_swap (isPermInvariantTotal_flip_left hf)) hb (by omega) h2'
      exact sliceNonConstant_swap
        (isPermInvariantTotal_flip_left
          (isPermInvariantTotal_swap (isPermInvariantTotal_flip_left hf)))
        (by omega) (by omega) h3'
    have hrank_g : (signMatrix ℝ g).rank ≤ (signMatrix ℝ f).rank :=
      rank_signMatrix_comap_le f bitNot bitNot
    exact h1 (n - a) (n - b) g hg (by omega) (by omega) hnc_g hrank_g ha' hb' (min_le_right _ _)

/-! ### Lemma 25: Deterministic Upper Bound & Theorem 6 -/

/-- Alice sends a `k`-bit message to Bob, returning it as a protocol output. -/
private def sendBitsAlice {X Y : Type*} :
    (k : ℕ) → (X → BitString k) → Protocol X Y (BitString k)
  | 0, _ => Protocol.output Fin.elim0
  | k + 1, m => Protocol.alice (fun x ↦ m x 0)
      ((sendBitsAlice k (fun x i ↦ m x i.succ)).map fun bs ↦ Fin.cons false bs)
      ((sendBitsAlice k (fun x i ↦ m x i.succ)).map fun bs ↦ Fin.cons true bs)

private theorem depth_sendBitsAlice {X Y : Type*} (k : ℕ) (m : X → BitString k) :
    (sendBitsAlice (Y := Y) k m).depth = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sendBitsAlice, ih]

private theorem run_sendBitsAlice {X Y : Type*} (k : ℕ) (m : X → BitString k) (x : X) (y : Y) :
    (sendBitsAlice k m).run x y = m x := by
  induction k with
  | zero =>
    ext i; exact i.elim0
  | succ k ih =>
    simp only [sendBitsAlice]
    cases hm : m x 0
    · simp only [Protocol.run_alice, hm, Protocol.run_map, ih]
      ext i
      induction i using Fin.cases with
      | zero => simp [hm]
      | succ j => simp
    · simp only [Protocol.run_alice, hm, Protocol.run_map, ih]
      ext i
      induction i using Fin.cases with
      | zero => simp [hm]
      | succ j => simp

/-- Bob sends a `k`-bit message to Alice, returning it as a protocol output. -/
private def sendBitsBob {X Y : Type*} (k : ℕ) (m : Y → BitString k) : Protocol X Y (BitString k) :=
  (sendBitsAlice k m).swapPlayers

private theorem depth_sendBitsBob {X Y : Type*} (k : ℕ) (m : Y → BitString k) :
    (sendBitsBob (X := X) k m).depth = k := by
  simp [sendBitsBob, depth_sendBitsAlice]

private theorem run_sendBitsBob {X Y : Type*} (k : ℕ) (m : Y → BitString k) (x : X) (y : Y) :
    (sendBitsBob k m).run x y = m y := by
  simp [sendBitsBob, run_sendBitsAlice]

/-- Bound on `choose n a` by `n ^ a` via ordered injection into `Fin a → Fin n`. -/
private theorem choose_le_pow_self (n a : ℕ) : Nat.choose n a ≤ n ^ a := by
  classical
  by_cases han : a ≤ n
  · have h1 : Fintype.card {S : Finset (Fin n) // S.card = a} = Nat.choose n a := by
      have h : (univ.filter fun S : Finset (Fin n) ↦ S.card = a) =
          (univ : Finset (Fin n)).powersetCard a := by
        ext S; simp [mem_powersetCard]
      rw [Fintype.card_subtype, h, card_powersetCard, card_univ, Fintype.card_fin]
    have h2 : Fintype.card (Fin a → Fin n) = n ^ a := by simp
    rw [← h1, ← h2]
    refine Fintype.card_le_of_injective (fun S i ↦ (S.1.orderIsoOfFin S.2 i).1) ?_
    intro S₁ S₂ h
    apply Subtype.ext
    ext x
    have hmap : ∀ (S : {S : Finset (Fin n) // S.card = a}),
        x ∈ S.1 ↔ ∃ i : Fin a, (S.1.orderIsoOfFin S.2 i).1 = x := by
      intro S
      constructor
      · intro hx
        let y : S.1 := ⟨x, hx⟩
        exact ⟨(S.1.orderIsoOfFin S.2).symm y, by simp [y]⟩
      · rintro ⟨i, rfl⟩
        exact (S.1.orderIsoOfFin S.2 i).2
    rw [hmap S₁, hmap S₂]
    simp [congrFun h]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Maximum weight cost `max_{f_{a,b} non-const} min(a, b, n - a, n - b)` of a permutation-invariant
function `f`. -/
noncomputable def maxNonConstWeight {n : ℕ} (f : BitString n → BitString n → Bool) : ℕ := by
  classical
  exact ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).fold max 0 fun ab ↦
    if SliceNonConstant (ofTotal f) ab.1 ab.2 then
      min (min ab.1 ab.2) (min (n - ab.1) (n - ab.2))
    else 0

theorem sliceNonConstant_weight_le_maxNonConstWeight {n a b : ℕ}
    {f : BitString n → BitString n → Bool} (ha : a ≤ n) (hb : b ≤ n)
    (hnc : SliceNonConstant (ofTotal f) a b) :
    min (min a b) (min (n - a) (n - b)) ≤ maxNonConstWeight f := by
  classical
  unfold maxNonConstWeight
  have hmem : (a, b) ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) :=
    mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  exact (Finset.le_fold_max (min (min a b) (min (n - a) (n - b)))).mpr
    (Or.inr ⟨(a, b), hmem, by simp [hnc]⟩)

theorem one_le_maxNonConstWeight_of_isNonTrivial {n : ℕ} {f : BitString n → BitString n → Bool}
    (hnt : IsNonTrivial (ofTotal f)) : 1 ≤ maxNonConstWeight f := by
  obtain ⟨a, ha, b, hb, z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnt
  have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) a b z = some v) :
      z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z := by
    rw [sliceFun_eq_ite] at hz
    split_ifs at hz with hf_ok
    exact hf_ok.2.2
  have h1 := hfeas z₁ v₁ hz1
  have h2 := hfeas z₂ v₂ hz2
  have hzne : z₁ ≠ z₂ := by rintro rfl; exact hne (Option.some.inj (hz1.symm.trans hz2))
  have hmin1 : 1 ≤ min (min a b) (min (n - a) (n - b)) := by omega
  exact hmin1.trans (sliceNonConstant_weight_le_maxNonConstWeight ha hb ⟨z₁, z₂, v₁, v₂, hz1, hz2,
    hne⟩)

/-- **Lemma 25**: For any non-trivial total permutation-invariant function `f`,
`D(f) ≤ 6 * maxNonConstWeight f * Nat.clog 2 n` (hence `O(maxNonConstWeight f * log n)`). -/
theorem lemma25_det_upper {n : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (hnt : IsNonTrivial (ofTotal f)) :
    detComplexity (ofTotal f) ≤ ((6 * maxNonConstWeight f * Nat.clog 2 n : ℕ) : ℕ∞) := by
  classical
  have hfeas_slice (a₀ b₀ z : ℕ) (v : Bool) (ha₀ : a₀ ≤ n) (hb₀ : b₀ ≤ n)
      (hz : sliceFun (ofTotal f) a₀ b₀ z = some v) :
      z ≤ a₀ ∧ z ≤ b₀ ∧ a₀ + b₀ ≤ n + z := by
    rw [sliceFun_eq_ite] at hz
    split_ifs at hz with hf_ok
    · exact hf_ok.2.2
  have hmw : 1 ≤ maxNonConstWeight f := one_le_maxNonConstWeight_of_isNonTrivial hnt
  have hn2 : 2 ≤ n := by
    obtain ⟨a, ha, b, hb, z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnt
    have h1 := hfeas_slice a b z₁ v₁ ha hb hz1
    have h2 := hfeas_slice a b z₂ v₂ ha hb hz2
    have : z₁ ≠ z₂ := by rintro rfl; exact hne (Option.some.inj (hz1.symm.trans hz2))
    omega
  have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  let M := maxNonConstWeight f
  let kn := Nat.clog 2 (n + 1)
  let kw := Nat.clog 2 n
  have hkn_le : kn ≤ 2 * kw := by
    have : n + 1 ≤ n * n := by nlinarith
    calc Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n * n) := Nat.clog_mono_right 2 this
      _ ≤ Nat.clog 2 (2 ^ kw * 2 ^ kw) :=
          Nat.clog_mono_right 2 (Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) n)
            (Nat.le_pow_clog (by norm_num) n))
      _ = 2 * kw := by rw [← pow_add, ← two_mul, Nat.clog_pow _ _ (by norm_num)]
  -- Embed `Fin (n + 1)` into `BitString kn`
  obtain ⟨eW⟩ : Nonempty (Fin (n + 1) ↪ BitString kn) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, BitString.card]
      exact Nat.le_pow_clog (by norm_num) (n + 1))
  let dW (c : BitString kn) : Fin (n + 1) :=
    if h : ∃ w : Fin (n + 1), eW w = c then Classical.choose h else 0
  have hdW_inv (w : Fin (n + 1)) : dW (eW w) = w := by
    change (if h : ∃ u : Fin (n + 1), eW u = eW w then Classical.choose h else 0) = w
    split_ifs with h
    · exact eW.injective (Classical.choose_spec h)
    · exact absurd ⟨w, rfl⟩ h
  -- For each weight `w ≤ M`, embed `{x : BitString n // weight x = w}` into `BitString (M * kw)`
  have hex_enc (w : ℕ) (hw : w ≤ M) :
      Nonempty ({x : BitString n // weight x = w} ↪ BitString (M * kw)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [BitString.card, card_bitString_weight_eq]
    calc Nat.choose n w ≤ n ^ w := choose_le_pow_self n w
      _ ≤ n ^ M := Nat.pow_le_pow_right (by omega) hw
      _ ≤ (2 ^ kw) ^ M := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) M
      _ = 2 ^ (M * kw) := by rw [← pow_mul, mul_comm]
  let encW (w : ℕ) (hw : w ≤ M) : {x : BitString n // weight x = w} ↪ BitString (M * kw) :=
    Classical.choice (hex_enc w hw)
  let decW (w : ℕ) (hw : w ≤ M) (c : BitString (M * kw)) : BitString n :=
    if h : ∃ z : {x : BitString n // weight x = w}, encW w hw z = c then
      (Classical.choose h).1
    else 0
  have hdecW_inv (w : ℕ) (hw : w ≤ M) (x : BitString n) (hx : weight x = w) :
      decW w hw (encW w hw ⟨x, hx⟩) = x := by
    change (if h : ∃ z : {x' : BitString n // weight x' = w}, encW w hw z = encW w hw ⟨x, hx⟩
      then (Classical.choose h).1 else 0) = x
    split_ifs with h
    · exact congrArg Subtype.val ((encW w hw).injective (Classical.choose_spec h))
    · exact absurd ⟨⟨x, hx⟩, rfl⟩ h
  let sendWeightA : Protocol (BitString n) (BitString n) (Fin (n + 1)) :=
    (sendBitsAlice kn fun x ↦ eW ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩).map dW
  let sendWeightB : Protocol (BitString n) (BitString n) (Fin (n + 1)) :=
    (sendBitsBob kn fun y ↦ eW ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩).map dW
  let p : Protocol (BitString n) (BitString n) Bool :=
    sendWeightA.bind fun aFin ↦ sendWeightB.bind fun bFin ↦
      let a := aFin.val
      let b := bFin.val
      if hnc_ab : SliceNonConstant (ofTotal f) a b then
        have hmin_le : min (min a b) (min (n - a) (n - b)) ≤ M :=
          sliceNonConstant_weight_le_maxNonConstWeight (Nat.lt_succ_iff.mp aFin.isLt)
            (Nat.lt_succ_iff.mp bFin.isLt) hnc_ab
        if haM : a ≤ M then
          (sendBitsAlice (M * kw) fun x ↦
            if hx : weight x = a then encW a haM ⟨x, hx⟩ else 0).bind fun code ↦
              Protocol.bob (fun y ↦ f (decW a haM code) y)
                (Protocol.output false) (Protocol.output true)
        else if hnaM : n - a ≤ M then
          (sendBitsAlice (M * kw) fun x ↦
            if hx : weight (bitNot x) = n - a then encW (n - a) hnaM ⟨bitNot x, hx⟩ else 0).bind
            fun code ↦
              Protocol.bob (fun y ↦ f (bitNot (decW (n - a) hnaM code)) y)
                (Protocol.output false) (Protocol.output true)
        else if hbM : b ≤ M then
          (sendBitsBob (M * kw) fun y ↦
            if hy : weight y = b then encW b hbM ⟨y, hy⟩ else 0).bind fun code ↦
              Protocol.alice (fun x ↦ f x (decW b hbM code))
                (Protocol.output false) (Protocol.output true)
        else
          have hnbM : n - b ≤ M := by omega
          (sendBitsBob (M * kw) fun y ↦
            if hy : weight (bitNot y) = n - b then encW (n - b) hnbM ⟨bitNot y, hy⟩ else 0).bind
            fun code ↦
              Protocol.alice (fun x ↦ f x (bitNot (decW (n - b) hnbM code)))
                (Protocol.output false) (Protocol.output true)
      else
        let z₀ := a + b - n
        Protocol.output (f (canonicalPair n a b z₀).1 (canonicalPair n a b z₀).2)
  have hrun : ∀ x y : BitString n, p.run x y = f x y := by
    intro x y
    have hwa : sendWeightA.run x y = ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ := by
      simp only [sendWeightA, Protocol.run_map, run_sendBitsAlice]
      exact hdW_inv _
    have hwb : sendWeightB.run x y = ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩ := by
      simp only [sendWeightB, Protocol.run_map, run_sendBitsBob]
      exact hdW_inv _
    dsimp only [p]
    rw [Protocol.run_bind, hwa, Protocol.run_bind, hwb]
    dsimp only
    split_ifs with hnc_ab haM hnaM hbM
    · rw [Protocol.run_bind, run_sendBitsAlice]
      split_ifs with hw
      · rw [hdecW_inv (weight x) haM x hw]
        cases hfx : f x y <;> simp [hfx]
      · exact absurd rfl hw
    · rw [Protocol.run_bind, run_sendBitsAlice]
      split_ifs with hw
      · rw [hdecW_inv (n - weight x) hnaM (bitNot x) hw]
        have hnot2 : bitNot (bitNot x) = x := funext fun i ↦ Bool.not_not (x i)
        rw [hnot2]
        cases hfx : f x y <;> simp [hfx]
      · exact absurd (bitNot_weight x) hw
    · rw [Protocol.run_bind, run_sendBitsBob]
      split_ifs with hw
      · rw [hdecW_inv (weight y) hbM y hw]
        cases hfx : f x y <;> simp [hfx]
      · exact absurd rfl hw
    · have hnbM : n - weight y ≤ M := by
        have hmin' := sliceNonConstant_weight_le_maxNonConstWeight (weight_le_length x)
          (weight_le_length y) hnc_ab
        omega
      rw [Protocol.run_bind, run_sendBitsBob]
      split_ifs with hw
      · rw [hdecW_inv (n - weight y) hnbM (bitNot y) hw]
        have hnot2 : bitNot (bitNot y) = y := funext fun i ↦ Bool.not_not (y i)
        rw [hnot2]
        cases hfx : f x y <;> simp [hfx]
      · exact absurd (bitNot_weight y) hw
    · -- Constant slice: all feasible intersection weights give the same value as `z₀ = a + b - n`
      simp only [Protocol.run_output]
      have heq_f := eq_sliceFun_of_isPermInvariant hf x y
      have hza : weight (bitAnd x y) ≤ weight x := by
        refine card_le_card fun i hi ↦ ?_
        simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
        exact hi.1
      have hzb : weight (bitAnd x y) ≤ weight y := by
        refine card_le_card fun i hi ↦ ?_
        simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
        exact hi.2
      have hab_n : weight x + weight y ≤ n + weight (bitAnd x y) := by
        have hcu := card_union_add_card_inter
          (univ.filter fun i : Fin n ↦ x i = true) (univ.filter fun i : Fin n ↦ y i = true)
        have hle_n : #(univ.filter fun i : Fin n ↦ x i = true ∨ y i = true) ≤ n := by
          simpa using card_filter_le (univ : Finset (Fin n)) (fun i ↦ x i = true ∨ y i = true)
        have hu : (univ.filter fun i : Fin n ↦ x i = true) ∪
            (univ.filter fun i : Fin n ↦ y i = true) =
            univ.filter fun i : Fin n ↦ x i = true ∨ y i = true := by ext i; simp
        have hi : (univ.filter fun i : Fin n ↦ x i = true) ∩
            (univ.filter fun i : Fin n ↦ y i = true) =
            univ.filter fun i : Fin n ↦ bitAnd x y i = true := by
          ext i; simp [bitAnd_apply, Bool.and_eq_true]
        rw [hu, hi] at hcu
        have hwx : weight x = #(univ.filter fun i : Fin n ↦ x i = true) := rfl
        have hwy : weight y = #(univ.filter fun i : Fin n ↦ y i = true) := rfl
        have hwa' : weight (bitAnd x y) = #(univ.filter fun i : Fin n ↦ bitAnd x y i = true) := rfl
        omega
      let z₀ := weight x + weight y - n
      have hfeas0 : weight x ≤ n ∧ weight y ≤ n ∧ z₀ ≤ weight x ∧ z₀ ≤ weight y ∧
          weight x + weight y ≤ n + z₀ := by
        have := weight_le_length x
        have := weight_le_length y
        omega
      have hslice0 : sliceFun (ofTotal f) (weight x) (weight y) z₀ =
          some (f (canonicalPair n (weight x) (weight y) z₀).1
            (canonicalPair n (weight x) (weight y) z₀).2) := by
        simp [sliceFun_eq_ite, hfeas0, ofTotal_apply]
      have hslice_xy : sliceFun (ofTotal f) (weight x) (weight y) (weight (bitAnd x y)) =
          some (f x y) := by
        simpa [ofTotal_apply] using heq_f.symm
      by_contra hne
      exact hnc_ab ⟨weight (bitAnd x y), z₀, f x y,
        f (canonicalPair n (weight x) (weight y) z₀).1
          (canonicalPair n (weight x) (weight y) z₀).2,
        hslice_xy, hslice0, Ne.symm hne⟩
  have hdepth : p.depth ≤ 6 * M * kw := by
    refine (Protocol.depth_bind_le (d := kn + (M * kw + 1)) fun _ ↦
      (Protocol.depth_bind_le (d := M * kw + 1) fun _ ↦ ?_).trans (by
        simp only [sendWeightB, Protocol.depth_map, depth_sendBitsBob, le_refl])).trans ?_
    · dsimp only
      split_ifs
      · exact (Protocol.depth_bind_le (d := 1) fun _ ↦ by simp).trans (by
          rw [depth_sendBitsAlice])
      · exact (Protocol.depth_bind_le (d := 1) fun _ ↦ by simp).trans (by
          rw [depth_sendBitsAlice])
      · exact (Protocol.depth_bind_le (d := 1) fun _ ↦ by simp).trans (by
          rw [depth_sendBitsBob])
      · exact (Protocol.depth_bind_le (d := 1) fun _ ↦ by simp).trans (by
          rw [depth_sendBitsBob])
      · simp
    · simp only [sendWeightA, Protocol.depth_map, depth_sendBitsAlice]
      have hadd1 : 1 ≤ M * kw := by nlinarith
      have hkw_le : kw ≤ M * kw := Nat.le_mul_of_pos_left kw hmw
      nlinarith
  have hsolves : p.Solves (PartialRel (ofTotal f)) Set.univ Set.univ := by
    intro x _ y _ v hv
    simp only [ofTotal_apply, Option.some.injEq] at hv
    rw [hrun, hv]
  exact (Protocol.ecomplexity_le_depth hsolves).trans (Nat.cast_le.mpr hdepth)

/-- **Theorem 6** (Log-Rank Conjecture for permutation-invariant functions):
For every non-trivial total permutation-invariant function `f : BitString n → BitString n → Bool`,
`D(f) = O((log rank(M_f))²)`. -/
theorem theorem6_log_rank {n : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (hnt : IsNonTrivial (ofTotal f)) :
    ∃ r : ℕ, detComplexity (ofTotal f) ≤ (r : ℕ∞) ∧
      (r : ℝ) ≤ 4 * 10 ^ 7 * (Real.logb 2 ((signMatrix ℝ f).rank : ℝ)) ^ 2 := by
  have hrank2 : 2 ≤ (signMatrix ℝ f).rank := two_le_rank_of_isNonTrivial hf hnt
  have hrank_pos : (0 : ℝ) < (signMatrix ℝ f).rank := by
    exact_mod_cast (by omega : 0 < (signMatrix ℝ f).rank)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_ge1 : 1 ≤ Real.logb 2 ((signMatrix ℝ f).rank : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hrank2)
  have hM_bound : (maxNonConstWeight f : ℝ) ≤ 1200 * Real.log ((signMatrix ℝ f).rank : ℝ) := by
    classical
    let g : ℕ × ℕ → ℕ := fun ab ↦
      if SliceNonConstant (ofTotal f) ab.1 ab.2 then
        min (min ab.1 ab.2) (min (n - ab.1) (n - ab.2))
      else 0
    have hfold_gen : ∀ (t : Finset (ℕ × ℕ)),
        t.fold max 0 g = 0 ∨
          ∃ ab ∈ t, SliceNonConstant (ofTotal f) ab.1 ab.2 ∧ t.fold max 0 g ≤ g ab := by
      intro t
      induction t using Finset.induction_on with
      | empty => left; simp
      | insert ab t hab ih =>
        rw [Finset.fold_insert hab]
        by_cases hcond : SliceNonConstant (ofTotal f) ab.1 ab.2
        · rcases le_total (g ab) (t.fold max 0 g) with hle | hle
          · rw [max_eq_right hle]
            rcases ih with h0 | ⟨p, hp, hpnc, hple⟩
            · left; exact h0
            · right; exact ⟨p, mem_insert_of_mem hp, hpnc, hple⟩
          · rw [max_eq_left hle]
            right; exact ⟨ab, mem_insert_self _ _, hcond, le_rfl⟩
        · have hgab : g ab = 0 := ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond
          rw [hgab, zero_max]
          rcases ih with h0 | ⟨p, hp, hpnc, hple⟩
          · left; exact h0
          · right; exact ⟨p, mem_insert_of_mem hp, hpnc, hple⟩
    have hfold_eq : maxNonConstWeight f = 0 ∨
        ∃ ab ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
          SliceNonConstant (ofTotal f) ab.1 ab.2 ∧ maxNonConstWeight f ≤ g ab := by
      unfold maxNonConstWeight
      exact hfold_gen _
    rcases hfold_eq with h0 | ⟨⟨a, b⟩, hab_mem, hnc_ab, hle⟩
    · rw [h0, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega :
        1 ≤ (signMatrix ℝ f).rank)))
    · obtain ⟨ha, hb⟩ := mem_product.mp hab_mem
      have ha' : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
      have hb' : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
      have h24 := lemma24_rank_lower hf ha' hb' hnc_ab
      have hleR : (maxNonConstWeight f : ℝ) ≤ (min (min a b) (min (n - a) (n - b)) : ℝ) := by
        have hle' : maxNonConstWeight f ≤ min (min a b) (min (n - a) (n - b)) := by
          simpa only [g, hnc_ab, ↓reduceIte] using hle
        exact_mod_cast hle'
      linarith [le_max_right (Real.log n) (min (min a b) (min (n - a) (n - b)) : ℝ)]
  have hn_bound : Real.log n ≤ 1200 * Real.log ((signMatrix ℝ f).rank : ℝ) := by
    obtain ⟨a₀, ha₀, b₀, hb₀, hnc₀⟩ := hnt
    have h24 := lemma24_rank_lower hf ha₀ hb₀ hnc₀
    linarith [le_max_left (Real.log n) (min (min a₀ b₀) (min (n - a₀) (n - b₀)) : ℝ)]
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
    by_cases hn2 : n < 2
    · obtain ⟨a₀, ha₀, b₀, hb₀, z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnt
      have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) a₀ b₀ z = some v) :
          z ≤ a₀ ∧ z ≤ b₀ ∧ a₀ + b₀ ≤ n + z := by
        rw [sliceFun_eq_ite] at hz
        split_ifs at hz with hf_ok
        exact hf_ok.2.2
      have h1 := hfeas z₁ v₁ hz1
      have h2 := hfeas z₂ v₂ hz2
      have : z₁ ≠ z₂ := by rintro rfl; exact hne (Option.some.inj (hz1.symm.trans hz2))
      omega
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with hc0 | hcpos
      · rw [hc0, Nat.cast_zero]
        have h0n : 0 ≤ Real.logb 2 n :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
        linarith
      · have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
          Nat.pow_pred_clog_lt_self 2 (by omega)
        have hltR : (2 : ℝ) ^ ((Nat.clog 2 n : ℝ) - 1) < n := by
          have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hcpos
          rw [← hcast, Real.rpow_natCast]
          exact_mod_cast hlt
        have hloglt : (Nat.clog 2 n : ℝ) - 1 < Real.logb 2 n := by
          rw [← Real.logb_rpow (b := 2) (x := (Nat.clog 2 n : ℝ) - 1) (by norm_num) (by norm_num)]
          exact Real.logb_lt_logb (by norm_num) (by positivity) hltR
        linarith
  have hdet := lemma25_det_upper hf hnt
  refine ⟨6 * maxNonConstWeight f * Nat.clog 2 n, hdet, ?_⟩
  have hM_logb : (maxNonConstWeight f : ℝ) ≤
    1200 * Real.log 2 * Real.logb 2 ((signMatrix ℝ f).rank : ℝ) := by
    rw [Real.logb]; field_simp; exact hM_bound
  have hn_logb : Real.logb 2 n ≤ 1200 * Real.logb 2 ((signMatrix ℝ f).rank : ℝ) := by
    rw [Real.logb, Real.logb, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog2_pos]
    exact hn_bound
  have hlog2_lt : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) :=
      Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
  have hM_le : (maxNonConstWeight f : ℝ) ≤ 1200 * Real.logb 2 ((signMatrix ℝ f).rank : ℝ) := by
    have : 0 ≤ Real.logb 2 ((signMatrix ℝ f).rank : ℝ) := by positivity
    nlinarith
  have hclog_le2 : (Nat.clog 2 n : ℝ) ≤ 1201 * Real.logb 2 ((signMatrix ℝ f).rank : ℝ) := by
    linarith
  have hprod : ((6 * maxNonConstWeight f * Nat.clog 2 n : ℕ) : ℝ) =
      6 * (maxNonConstWeight f : ℝ) * (Nat.clog 2 n : ℝ) := by push_cast; ring
  rw [hprod]
  have h1 : 6 * (maxNonConstWeight f : ℝ) * (Nat.clog 2 n : ℝ) ≤
      6 * (1200 * Real.logb 2 ((signMatrix ℝ f).rank : ℝ)) *
        (1201 * Real.logb 2 ((signMatrix ℝ f).rank : ℝ)) := by
    have hnn1 : 0 ≤ (maxNonConstWeight f : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  nlinarith

end Papers.lipics_stacs_2024_39
