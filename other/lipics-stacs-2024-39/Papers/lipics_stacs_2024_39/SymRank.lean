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
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.lipics_stacs_2024_39.Defs

import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank Lower Bounds for Fixed-Weight and Symmetric-Intersection Functions

This module proves **Fact 27**, **Fact 26**, and `two_le_rank_of_isNonTrivial` for Section 4
of `lipics-stacs-2024-39`:
- **Fact 27** (`rank_eqWeight_ge`, `rank_disjWeight_ge`): `rank(EQ_n^k) ≥ choose n k - 1` and
  `rank(DISJ_n^k) ≥ choose n k - 1` for `2 * k ≤ n`.
- `two_le_rank_of_isNonTrivial`: every non-trivial total permutation-invariant function has
  `rank(M_f) ≥ 2`.
- **Fact 26** (`log_rank_and_symmetric_ge`): for `f(x, y) = D(|x ∧ y|)` with smallest transition
  index `t ≥ 1`, `1/20 * log(∑_{i=t}^n choose n i) ≤ log rank(M_f)`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Finset Matrix Polynomial

/-! ### Fact 27: Rank of Fixed-Weight Disjointness and Equality -/

/-- Fixed-weight disjointness `DISJ_n^k` on weight-`k` `n`-bit strings: `true` (`-1`) iff
`|x ∧ y| = 0`, `false` (`+1`) otherwise. -/
@[expose] noncomputable def disjWeightFun (n k : ℕ) :
    {x : BitString n // weight x = k} → {y : BitString n // weight y = k} → Bool :=
  fun x y ↦ decide (weight (bitAnd x.1 y.1) = 0)

theorem disjWeightFun_apply (n k : ℕ) (x : {x : BitString n // weight x = k})
    (y : {y : BitString n // weight y = k}) :
    disjWeightFun n k x y = decide (weight (bitAnd x.1 y.1) = 0) := rfl

/-- Fixed-weight equality `EQ_n^k` on weight-`k` `n`-bit strings: `true` (`-1`) iff `x = y`,
`false` (`+1`) otherwise. -/
@[expose] noncomputable def eqWeightFun (n k : ℕ) :
    {x : BitString n // weight x = k} → {y : BitString n // weight y = k} → Bool :=
  fun x y ↦ decide (x = y)

theorem eqWeightFun_apply (n k : ℕ) (x : {x : BitString n // weight x = k})
    (y : {y : BitString n // weight y = k}) :
    eqWeightFun n k x y = decide (x = y) := rfl

private noncomputable def bitStringWeightEquivFinset (n k : ℕ) :
    {x : BitString n // weight x = k} ≃ {S : Finset (Fin n) // S.card = k} where
  toFun x := ⟨univ.filter fun i ↦ x.1 i = true, x.2⟩
  invFun S := ⟨fun i ↦ decide (i ∈ S.1), by
    classical
    simp only [weight, decide_eq_true_eq]
    convert S.2 using 2
    ext i; simp⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    cases hx : x.1 i <;> simp [hx]
  right_inv S := Subtype.ext <| Finset.ext fun i ↦ by
    simp

theorem card_bitString_weight_eq (n k : ℕ) :
    Fintype.card {x : BitString n // weight x = k} = Nat.choose n k := by
  classical
  rw [Fintype.card_congr (bitStringWeightEquivFinset n k)]
  have h : (univ.filter fun S : Finset (Fin n) ↦ S.card = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext S; simp [mem_powersetCard]
  rw [Fintype.card_subtype, h, card_powersetCard, card_univ, Fintype.card_fin]

/-- Rank bound for fixed-weight equality `EQ_n^k` (Fact 27): `rank(EQ_n^k) ≥ choose n k - 1`. -/
theorem rank_eqWeight_ge (n k : ℕ) :
    Nat.choose n k - 1 ≤ (signMatrix ℝ (eqWeightFun n k)).rank := by
  classical
  let M := signMatrix ℝ (eqWeightFun n k)
  let J : Matrix {x : BitString n // weight x = k} {y : BitString n // weight y = k} ℝ :=
    Matrix.of fun _ _ ↦ 1
  have hJM : J - M = (2 : ℝ) • (1 : Matrix {x : BitString n // weight x = k}
      {y : BitString n // weight y = k} ℝ) := by
    ext x y
    by_cases hxy : x = y <;> simp [J, M, eqWeightFun, hxy]; norm_num
  have hrank2I : ((2 : ℝ) • (1 : Matrix {x : BitString n // weight x = k}
      {y : BitString n // weight y = k} ℝ)).rank = Nat.choose n k := by
    have hunit : IsUnit ((2 : ℝ) : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hunit.mem_nonZeroDivisors,
      Matrix.rank_one, card_bitString_weight_eq]
  have hJrank : J.rank ≤ 1 := by
    simpa [J, Matrix.vecMulVec] using
      Matrix.rank_vecMulVec_le (fun _ : {x : BitString n // weight x = k} ↦ (1 : ℝ))
        (fun _ : {y : BitString n // weight y = k} ↦ (1 : ℝ))
  have hsub := Matrix.rank_sub_le J M
  rw [hJM, hrank2I] at hsub
  change Nat.choose n k - 1 ≤ M.rank
  omega

/-- Invertibility of the `k`-vs-`k` disjointness `0/1` matrix for `2 * k ≤ n`: if a vector `c` is
in the kernel of the disjointness matrix, then `c = 0`. -/
private theorem eq_zero_of_sum_disjoint_eq_zero {n k : ℕ} (hk : 2 * k ≤ n)
    (c : {B : Finset (Fin n) // B.card = k} → ℝ)
    (hc : ∀ A : {A : Finset (Fin n) // A.card = k},
      (∑ B : {B : Finset (Fin n) // B.card = k},
        if Disjoint A.1 B.1 then c B else 0) = 0) :
    c = 0 := by
  classical
  have hsmall : ∀ (S : Finset (Fin n)), S.card ≤ k →
      (∑ B : {B : Finset (Fin n) // B.card = k},
        if Disjoint S B.1 then c B else 0) = 0 := by
    intro S hSk
    let As := (univ : Finset {A : Finset (Fin n) // A.card = k}).filter fun A ↦ S ⊆ A.1
    have h0 : ∑ A ∈ As, ∑ B : {B : Finset (Fin n) // B.card = k},
        (if Disjoint A.1 B.1 then c B else 0) = 0 :=
      Finset.sum_eq_zero fun A _ ↦ hc A
    rw [Finset.sum_comm] at h0
    have hfactor : ∀ B : {B : Finset (Fin n) // B.card = k},
        (∑ A ∈ As, if Disjoint A.1 B.1 then c B else 0) =
          (Nat.choose (n - k - S.card) (k - S.card) : ℝ) *
            (if Disjoint S B.1 then c B else 0) := by
      intro B
      by_cases hSB : Disjoint S B.1
      · simp only [hSB, ↓reduceIte]
        have hcount : #(As.filter fun A ↦ Disjoint A.1 B.1) =
            Nat.choose (n - k - S.card) (k - S.card) := by
          let rem := (univ : Finset (Fin n)) \ (S ∪ B.1)
          have hrem : rem.card = n - k - S.card := by
            have hd1 : Disjoint S B.1 := hSB
            have hsub : S ∪ B.1 ⊆ univ := subset_univ _
            rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin,
              card_union_of_disjoint hd1, B.2]
            omega
          rw [← hrem, ← card_powersetCard (k - S.card) rem]
          refine card_bij (fun A _ ↦ A.1 \ S) ?_ ?_ ?_
          · intro A hA
            simp only [mem_filter, As, mem_univ, true_and] at hA
            refine mem_powersetCard.mpr ⟨fun i hi ↦ ?_, ?_⟩
            · rw [mem_sdiff] at hi
              refine mem_sdiff.mpr ⟨mem_univ _, fun huni ↦ ?_⟩
              rcases mem_union.mp huni with hiS | hiB
              · exact hi.2 hiS
              · exact disjoint_left.mp hA.2 hi.1 hiB
            · rw [card_sdiff_of_subset hA.1, A.2]
          · intro A₁ hA₁ A₂ hA₂ heq
            simp only [mem_filter, As, mem_univ, true_and] at hA₁ hA₂
            apply Subtype.ext
            have hs1 : A₁.1 = (A₁.1 \ S) ∪ S := (sdiff_union_of_subset hA₁.1).symm
            have hs2 : A₂.1 = (A₂.1 \ S) ∪ S := (sdiff_union_of_subset hA₂.1).symm
            rw [hs1, hs2, heq]
          · intro R hR
            obtain ⟨hRsub, hRcard⟩ := mem_powersetCard.mp hR
            have hdisjRS : Disjoint R S := disjoint_left.mpr fun i hiR hiS ↦
              (mem_sdiff.mp (hRsub hiR)).2 (mem_union_left B.1 hiS)
            have hdisjRB : Disjoint R B.1 := disjoint_left.mpr fun i hiR hiB ↦
              (mem_sdiff.mp (hRsub hiR)).2 (mem_union_right S hiB)
            refine ⟨⟨R ∪ S, by rw [card_union_of_disjoint hdisjRS, hRcard]; omega⟩, ?_, ?_⟩
            · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, subset_union_right⟩, ?_⟩
              exact disjoint_union_left.mpr ⟨hdisjRB, hSB⟩
            · exact union_sdiff_cancel_right hdisjRS
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          hcount]
      · simp only [hSB, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun A hA ↦ ?_
        have hSA : S ⊆ A.1 := (mem_filter.mp hA).2
        have hnot : ¬ Disjoint A.1 B.1 := fun hAB ↦ hSB (hAB.mono_left hSA)
        simp [hnot]
    simp_rw [hfactor, ← Finset.mul_sum] at h0
    have hpos : (Nat.choose (n - k - S.card) (k - S.card) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact (mul_eq_zero.mp h0).resolve_left hpos
  funext T
  have hT : T.1.card ≤ k := T.2.le
  have hIE : ∀ B : {B : Finset (Fin n) // B.card = k},
      (∑ S ∈ T.1.powerset, (-1 : ℝ) ^ S.card * (if Disjoint S B.1 then 1 else 0)) =
        if B = T then 1 else 0 := by
    intro B
    have hfilt : T.1.powerset.filter (fun S ↦ Disjoint S B.1) = (T.1 \ B.1).powerset := by
      ext S
      simp only [mem_filter, mem_powerset, disjoint_left]
      constructor
      · rintro ⟨hST, hdisj⟩ i hi
        exact mem_sdiff.mpr ⟨hST hi, hdisj hi⟩
      · intro hS
        exact ⟨fun i hi ↦ (mem_sdiff.mp (hS hi)).1, fun i hi ↦ (mem_sdiff.mp (hS hi)).2⟩
    have hsum : (∑ S ∈ T.1.powerset, (-1 : ℝ) ^ S.card * (if Disjoint S B.1 then 1 else 0)) =
        ∑ S ∈ (T.1 \ B.1).powerset, (-1 : ℝ) ^ S.card := by
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    rw [hsum]
    by_cases hBT : B = T
    · subst hBT
      simp
    · have hne : T.1 \ B.1 ≠ ∅ := by
        intro hemp
        rw [sdiff_eq_empty_iff_subset] at hemp
        exact hBT (Subtype.ext (Finset.eq_of_subset_of_card_le hemp (by rw [B.2, T.2])).symm)
      have hz := congrArg (Int.cast : ℤ → ℝ)
        (Finset.sum_powerset_neg_one_pow_card (x := T.1 \ B.1))
      simpa [hne, hBT] using hz
  calc c T = ∑ B : {B : Finset (Fin n) // B.card = k}, c B * (if B = T then 1 else 0) := by
        simp [Finset.sum_ite_eq']
    _ = ∑ B : {B : Finset (Fin n) // B.card = k},
          c B * ∑ S ∈ T.1.powerset, (-1 : ℝ) ^ S.card * (if Disjoint S B.1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun B _ ↦ by rw [hIE B]
    _ = ∑ S ∈ T.1.powerset, (-1 : ℝ) ^ S.card *
          ∑ B : {B : Finset (Fin n) // B.card = k}, (if Disjoint S B.1 then c B else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun B _ ↦ by
          split_ifs <;> ring
    _ = 0 := Finset.sum_eq_zero fun S hS ↦ by
        rw [hsmall S ((card_le_card (mem_powerset.mp hS)).trans hT), mul_zero]
    _ = (0 : {B : Finset (Fin n) // B.card = k} → ℝ) T := rfl

/-- Rank bound for fixed-weight disjointness `DISJ_n^k` when `2 * k ≤ n` (Fact 27):
`rank(DISJ_n^k) ≥ choose n k - 1`. -/
theorem rank_disjWeight_ge {n k : ℕ} (hk : 2 * k ≤ n) :
    Nat.choose n k - 1 ≤ (signMatrix ℝ (disjWeightFun n k)).rank := by
  classical
  let D₀ : Matrix {x : BitString n // weight x = k} {y : BitString n // weight y = k} ℝ :=
    Matrix.of fun x y ↦ if weight (bitAnd x.1 y.1) = 0 then 1 else 0
  let D : Matrix {S : Finset (Fin n) // S.card = k} {T : Finset (Fin n) // T.card = k} ℝ :=
    Matrix.of fun S T ↦ if Disjoint S.1 T.1 then 1 else 0
  have hker : LinearMap.ker D.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    refine eq_zero_of_sum_disjoint_eq_zero hk c fun A ↦ ?_
    have := congrFun hc A
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, D] using this
  have hDrank : D.rank = Nat.choose n k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    rw [hker, finrank_bot, add_zero] at hrn
    change D.rank = Module.finrank ℝ ({T : Finset (Fin n) // T.card = k} → ℝ) at hrn
    rw [hrn, Module.finrank_pi, ← card_bitString_weight_eq n k]
    exact Fintype.card_congr (bitStringWeightEquivFinset n k).symm
  have hD0_eq : D₀ = D.submatrix (bitStringWeightEquivFinset n k)
      (bitStringWeightEquivFinset n k) := by
    ext x y
    simp only [D₀, D, Matrix.submatrix_apply, Matrix.of_apply, bitStringWeightEquivFinset]
    have hdisj : Disjoint (univ.filter fun i : Fin n ↦ x.1 i = true)
        (univ.filter fun i : Fin n ↦ y.1 i = true) ↔ weight (bitAnd x.1 y.1) = 0 := by
      rw [disjoint_filter, weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp [bitAnd_apply]
    simp [hdisj]
  have hD_eq : D = D₀.submatrix (bitStringWeightEquivFinset n k).symm
      (bitStringWeightEquivFinset n k).symm := by
    ext S T
    simp [hD0_eq]
  have hD0rank : D₀.rank = Nat.choose n k := by
    refine le_antisymm ?_ ?_
    · rw [hD0_eq]; exact (Matrix.rank_submatrix_le _ _ _).trans hDrank.le
    · rw [← hDrank, hD_eq]; exact Matrix.rank_submatrix_le _ _ _
  let J : Matrix {x : BitString n // weight x = k} {y : BitString n // weight y = k} ℝ :=
    Matrix.of fun _ _ ↦ 1
  have hJrank : J.rank ≤ 1 := by
    simpa [J, Matrix.vecMulVec] using
      Matrix.rank_vecMulVec_le (fun _ : {x : BitString n // weight x = k} ↦ (1 : ℝ))
        (fun _ : {y : BitString n // weight y = k} ↦ (1 : ℝ))
  have h2D0 : J - signMatrix ℝ (disjWeightFun n k) = (2 : ℝ) • D₀ := by
    ext x y
    by_cases h : weight (bitAnd x.1 y.1) = 0
    · simp [J, D₀, disjWeightFun, h]; norm_num
    · simp [J, D₀, disjWeightFun, h]
  have hsub := Matrix.rank_sub_le J (signMatrix ℝ (disjWeightFun n k))
  have h2 : ((2 : ℝ) • D₀).rank = D₀.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors D₀
      (isUnit_iff_ne_zero.mpr two_ne_zero).mem_nonZeroDivisors
  rw [h2D0, h2, hD0rank] at hsub
  omega

/-! ### Non-triviality Implies Rank ≥ 2 -/

/-- Every non-trivial total permutation-invariant function has sign-matrix rank at least `2`. -/
theorem two_le_rank_of_isNonTrivial {n : ℕ} {f : BitString n → BitString n → Bool}
    (hf : IsPermInvariantTotal f) (hnt : IsNonTrivial (ofTotal f)) :
    2 ≤ (signMatrix ℝ f).rank := by
  obtain ⟨a, ha, b, hb, z₁, z₂, v₁, v₂, hz1, hz2, hne⟩ := hnt
  have hfeas (z : ℕ) (v : Bool) (hz : sliceFun (ofTotal f) a b z = some v) :
      a ≤ n ∧ b ≤ n ∧ z ≤ a ∧ z ≤ b ∧ a + b ≤ n + z := by
    by_contra h
    simp [sliceFun_eq_ite, h] at hz
  have h1 := hfeas z₁ v₁ hz1
  have h2 := hfeas z₂ v₂ hz2
  have hz1_val : f (canonicalPair n a b z₁).1 (canonicalPair n a b z₁).2 = v₁ := by
    simpa [sliceFun_eq_ite, h1, ofTotal_apply] using hz1
  have hz2_val : f (canonicalPair n a b z₂).1 (canonicalPair n a b z₂).2 = v₂ := by
    simpa [sliceFun_eq_ite, h2, ofTotal_apply] using hz2
  let x₀ : BitString n := fun _ ↦ false
  let x₁ : BitString n := (canonicalPair n a b z₁).1
  let y₁ : BitString n := (canonicalPair n a b z₁).2
  let y₂ : BitString n := (canonicalPair n a b z₂).2
  have hy12 : f x₀ y₁ = f x₀ y₂ := by
    have hwy : weight y₁ = weight y₂ := by
      simp only [y₁, y₂]
      rw [weight_canonicalPair_snd h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2,
        weight_canonicalPair_snd h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2]
    have hwand : weight (bitAnd x₀ y₁) = weight (bitAnd x₀ y₂) := by
      simp [x₀, bitAnd_apply, weight]
    obtain ⟨π, hπx, hπy⟩ := exists_perm_of_weights_eq (x := x₀) (y := y₁) (x' := x₀) (y' := y₂)
      rfl hwy hwand
    have hp := hf x₀ y₂ π
    simp only [ofTotal_apply, Option.some.injEq] at hp
    rw [hπx, hπy] at hp
    exact hp
  have hx1y2 : f x₁ y₂ = v₂ := by
    have hx1eq : x₁ = (canonicalPair n a b z₂).1 := rfl
    rw [hx1eq]
    exact hz2_val
  have hx1y1 : f x₁ y₁ = v₁ := hz1_val
  let S := (signMatrix ℝ f).submatrix ![x₀, x₁] ![y₁, y₂]
  have hSrank : S.rank ≤ (signMatrix ℝ f).rank := Matrix.rank_submatrix_le _ _ _
  have hSunit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_fin_two]
    simp only [S, Matrix.submatrix_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, signMatrix_apply, hy12, hx1y1, hx1y2]
    cases h0 : f x₀ y₂ <;> cases hv1 : v₁ <;> cases hv2 : v₂ <;> simp_all <;> norm_num
  have hS2 : S.rank = 2 := by
    rw [Matrix.rank_of_isUnit S hSunit, Fintype.card_fin]
  omega

/-! ### Fact 26: Log-Rank Lower Bound for Symmetric-Intersection Functions -/

/-- Newton-series representation on `{0, ..., n}`:
`g z = ∑ k ∈ range (n + 1), Δ^k g(0) * choose z k`. -/
private theorem newton_eval_eq (n : ℕ) (g : ℕ → ℝ) :
    let c : ℕ → ℝ := fun k ↦ ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * g j
    ∀ z ≤ n, ∑ k ∈ range (n + 1), c k * (Nat.choose z k : ℝ) = g z := by
  intro c z hz
  have hzero : ∀ k ∈ range (n + 1), z < k → c k * (Nat.choose z k : ℝ) = 0 := by
    intro k _ hzk
    rw [Nat.choose_eq_zero_of_lt hzk, Nat.cast_zero, mul_zero]
  rw [← Finset.sum_subset (range_mono (by omega : z + 1 ≤ n + 1)) (fun k hk hnk ↦ by
    simp only [mem_range] at hk hnk
    exact hzero k (mem_range.mpr hk) (by omega))]
  dsimp only [c]
  simp_rw [Finset.sum_mul]
  have hpair1 : (∑ x ∈ range (z + 1), ∑ y ∈ range (x + 1),
      (-1 : ℝ) ^ (x - y) * (Nat.choose x y : ℝ) * g y * (Nat.choose z x : ℝ)) =
      ∑ p ∈ (range (z + 1) ×ˢ range (z + 1)).filter (fun p ↦ p.2 ≤ p.1),
        (-1 : ℝ) ^ (p.1 - p.2) * (Nat.choose p.1 p.2 : ℝ) * g p.2 * (Nat.choose z p.1 : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxle : x ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have hsub : range (x + 1) ⊆ range (z + 1) := range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun y hy hny ↦ by
      simp only [mem_range] at hy hny
      simp [show ¬ y ≤ x by omega])]
    refine Finset.sum_congr rfl fun y hy ↦ by
      have hyx : y ≤ x := Nat.lt_succ_iff.mp (mem_range.mp hy)
      simp [hyx]
  have hpair2 : (∑ y ∈ range (z + 1), g y * (Nat.choose z y : ℝ) *
      ∑ r ∈ range (z - y + 1), (-1 : ℝ) ^ r * (Nat.choose (z - y) r : ℝ)) =
      ∑ p ∈ (range (z + 1) ×ˢ range (z + 1)).filter (fun p ↦ p.2 ≤ p.1),
        g p.2 * (Nat.choose z p.2 : ℝ) *
          ((-1 : ℝ) ^ (p.1 - p.2) * (Nat.choose (z - p.2) (p.1 - p.2) : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun y _ ↦ Finset.mul_sum _ _ _]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyle : y ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hy)
    trans ∑ x ∈ (range (z + 1)).filter (fun x ↦ y ≤ x),
        g y * (Nat.choose z y : ℝ) *
          ((-1 : ℝ) ^ (x - y) * (Nat.choose (z - y) (x - y) : ℝ))
    · refine Finset.sum_bij (fun r _ ↦ y + r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [mem_range] at hr
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
      · intro r₁ _ r₂ _ h; omega
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        have hxz : x ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hx1)
        exact ⟨x - y, mem_range.mpr (by omega), by omega⟩
      · intro r _; simp
    · rw [Finset.sum_filter]
  have hswap : (∑ x ∈ range (z + 1), ∑ y ∈ range (x + 1),
      (-1 : ℝ) ^ (x - y) * (Nat.choose x y : ℝ) * g y * (Nat.choose z x : ℝ)) =
      ∑ y ∈ range (z + 1), g y * (Nat.choose z y : ℝ) *
        ∑ r ∈ range (z - y + 1), (-1 : ℝ) ^ r * (Nat.choose (z - y) r : ℝ) := by
    rw [hpair1, hpair2]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨_, hle⟩ := mem_filter.mp hp
    have hchoose := Nat.choose_mul (n := z) hle
    have hchooseR : (Nat.choose z p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ) =
        (Nat.choose z p.2 : ℝ) * (Nat.choose (z - p.2) (p.1 - p.2) : ℝ) := by
      exact_mod_cast hchoose
    calc (-1 : ℝ) ^ (p.1 - p.2) * (Nat.choose p.1 p.2 : ℝ) * g p.2 * (Nat.choose z p.1 : ℝ)
        = g p.2 * (-1 : ℝ) ^ (p.1 - p.2) *
            ((Nat.choose z p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ)) := by ring
      _ = g p.2 * (-1 : ℝ) ^ (p.1 - p.2) *
            ((Nat.choose z p.2 : ℝ) * (Nat.choose (z - p.2) (p.1 - p.2) : ℝ)) := by rw [hchooseR]
      _ = g p.2 * (Nat.choose z p.2 : ℝ) *
            ((-1 : ℝ) ^ (p.1 - p.2) * (Nat.choose (z - p.2) (p.1 - p.2) : ℝ)) := by ring
  rw [hswap]
  have hid (m : ℕ) : (∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (Nat.choose m r : ℝ)) =
      if m = 0 then 1 else 0 := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) m
    simp only [one_pow, mul_one] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [hm.ne', ↓reduceIte, neg_add_cancel, zero_pow hm.ne'] at h ⊢
      exact h.symm
  have hfin : ∑ y ∈ range (z + 1), g y * (Nat.choose z y : ℝ) *
      (if z - y = 0 then 1 else 0) = g z := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro y hy hne
      have hyz : y ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hy)
      have hsub : z - y ≠ 0 := by omega
      simp [hsub]
    · intro hzmem; exact absurd (mem_range.mpr (Nat.lt_succ_self z)) hzmem
  calc ∑ y ∈ range (z + 1), g y * (Nat.choose z y : ℝ) *
          ∑ r ∈ range (z - y + 1), (-1 : ℝ) ^ r * (Nat.choose (z - y) r : ℝ)
      = ∑ y ∈ range (z + 1), g y * (Nat.choose z y : ℝ) * (if z - y = 0 then 1 else 0) :=
        Finset.sum_congr rfl fun y _ ↦ by rw [hid (z - y)]
    _ = g z := hfin

private theorem four_pow_le_choose {n m : ℕ} (hm : 5 * m ≤ n) : 4 ^ m ≤ Nat.choose n m := by
  have hdesc : ∀ k ≤ m, 4 ^ k * k.factorial ≤ Nat.descFactorial n k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.factorial_succ, pow_succ]
      have hih := ih (by omega)
      have hfac : 4 * (k + 1) ≤ n - k := by omega
      calc 4 ^ k * 4 * ((k + 1) * k.factorial)
          = (4 * (k + 1)) * (4 ^ k * k.factorial) := by ring
        _ ≤ (n - k) * Nat.descFactorial n k := Nat.mul_le_mul hfac hih
  have h1 := hdesc m le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm m.factorial] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos m)

private theorem two_pow_le_choose_two_mul {k : ℕ} : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpas : Nat.choose (2 * (k + 1)) (k + 1) =
        Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
      simpa [Nat.mul_add, Nat.add_assoc] using Nat.choose_succ_succ (2 * k + 1) k
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      simpa [show 2 * k + 1 - (k + 1) = k by omega] using
        (Nat.choose_symm (n := 2 * k + 1) (k := k + 1) (by omega)).symm
    have hmono : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k :=
      Nat.choose_le_choose k (by omega)
    calc 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
      _ ≤ Nat.choose (2 * k) k + Nat.choose (2 * k) k := Nat.add_le_add ih ih
      _ ≤ Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) k := Nat.add_le_add hmono hmono
      _ = Nat.choose (2 * (k + 1)) (k + 1) := by rw [hpas, hsym]

theorem two_pow_le_choose_of_two_mul_le {m k : ℕ} (hmk : 2 * k ≤ m) :
    2 ^ k ≤ Nat.choose m k :=
  two_pow_le_choose_two_mul.trans (Nat.choose_le_choose k hmk)

private theorem choose_le_choose_right_of_le_half {n m k : ℕ} (hmk : m ≤ k) (hk : k ≤ n / 2) :
    Nat.choose n m ≤ Nat.choose n k := by
  induction hmk with
  | refl => rfl
  | @step k' hk' ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem choose_mono_mid {n m k : ℕ} (hm : 2 * m ≤ n) (hlo : m ≤ k) (hhi : k ≤ n - m) :
    Nat.choose n m ≤ Nat.choose n k := by
  by_cases hk : k ≤ n / 2
  · exact choose_le_choose_right_of_le_half hlo hk
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_le_choose_right_of_le_half (by omega) (by omega)

/-- **Fact 26** ([Buhrman–de Wolf 2002], Corollary 6 + Lemma 4):
For `f(x, y) = D(|x ∧ y|)` where `t ≥ 1` is the smallest index with `D(t) ≠ D(0)`,
`log rank(M_f) = Ω(log (∑_{i=t}^n choose n i))`. -/
theorem log_rank_and_symmetric_ge {n t : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (D : ℕ → Bool) (hconst : ∀ i < t, D i = D 0) (hjump : D t ≠ D 0) :
    1 / 20 * Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) ≤
      Real.log ((signMatrix ℝ fun x y : BitString n ↦ D (weight (bitAnd x y))).rank : ℝ) ∧
    2 ≤ (signMatrix ℝ fun x y : BitString n ↦ D (weight (bitAnd x y))).rank := by
  classical
  let f : BitString n → BitString n → Bool := fun x y ↦ D (weight (bitAnd x y))
  -- Step 1: 2 ≤ rank(signMatrix ℝ f) via a 2×2 submatrix of determinant ±2.
  have hrank2 : 2 ≤ (signMatrix ℝ f).rank := by
    let x₀ : BitString n := fun _ ↦ false
    let x₁ : BitString n := (canonicalPair n t t t).1
    let y₁ : BitString n := (canonicalPair n t (t - 1) (t - 1)).2
    let y₂ : BitString n := (canonicalPair n t t t).2
    have h01 : weight (bitAnd x₀ y₁) = 0 := by simp [x₀, bitAnd_apply, weight]
    have h02 : weight (bitAnd x₀ y₂) = 0 := by simp [x₀, bitAnd_apply, weight]
    have h11 : weight (bitAnd x₁ y₁) = t - 1 := by
      have : (univ.filter fun i : Fin n ↦ bitAnd x₁ y₁ i = true) =
          (univ.filter fun i : Fin n ↦ i.val < t - 1) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, bitAnd_apply, x₁, y₁,
          canonicalPair_fst_apply, canonicalPair_snd_apply, Bool.and_eq_true, decide_eq_true_eq]
        have hi : i.val < n := i.isLt
        omega
      rw [weight, this]
      trans #(Finset.range (t - 1))
      · refine card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ mem_range.mpr ((mem_filter.mp hi).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := mem_range.mp hk; omega⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
      · exact card_range (t - 1)
    have h12 : weight (bitAnd x₁ y₂) = t := by
      simpa [x₁, y₂] using weight_bitAnd_canonicalPair (n := n) (a := t) (b := t) (z := t)
        le_rfl le_rfl (by omega)
    let S := (signMatrix ℝ f).submatrix ![x₀, x₁] ![y₁, y₂]
    have hSunit : IsUnit S := by
      rw [Matrix.isUnit_iff_isUnit_det]
      apply isUnit_iff_ne_zero.mpr
      rw [Matrix.det_fin_two]
      simp only [S, Matrix.submatrix_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, signMatrix_apply, f, h01, h02, h11, h12]
      have hDt1 : D (t - 1) = D 0 := hconst (t - 1) (by omega)
      rw [hDt1]
      cases hD0 : D 0 <;> cases hDt : D t <;> simp_all <;> norm_num
    have hS2 : S.rank = 2 := by rw [Matrix.rank_of_isUnit S hSunit, Fintype.card_fin]
    exact hS2 ▸ Matrix.rank_submatrix_le _ _ _
  refine ⟨?_, hrank2⟩
  -- Step 2: Rank formula via Newton differences and Möbius inversion.
  let g : ℕ → ℝ := fun z ↦ if D z = D 0 then 0 else 1
  have hg_zero : ∀ z < t, g z = 0 := fun z hz ↦ by simp [g, hconst z hz]
  have hg_t : g t = 1 := by simp [g, hjump]
  let c : ℕ → ℝ := fun k ↦ ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * g j
  have hc_lt : ∀ k < t, c k = 0 := fun k hk ↦ by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [hg_zero j (lt_of_le_of_lt hjle hk), mul_zero]
  have hc_t : c t = 1 := by
    rw [show c t = ∑ j ∈ range (t + 1), (-1 : ℝ) ^ (t - j) * (Nat.choose t j : ℝ) * g j from rfl,
      Finset.sum_eq_single t]
    · simp [hg_t]
    · intro j hj hne
      have hjt : j < t := by have := mem_range.mp hj; omega
      rw [hg_zero j hjt, mul_zero]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self t)) h
  have hgeval : ∀ z ≤ n, ∑ k ∈ range (n + 1), c k * (Nat.choose z k : ℝ) = g z :=
    newton_eval_eq n g
  let G : Matrix (BitString n) (BitString n) ℝ := Matrix.of fun x y ↦ g (weight (bitAnd x y))
  have hG_le : G.rank ≤ (signMatrix ℝ f).rank + 1 := by
    let J : Matrix (BitString n) (BitString n) ℝ := Matrix.of fun _ _ ↦ 1
    let s₀ : ℝ := if D 0 then -1 else 1
    have hGs : G = (2 : ℝ)⁻¹ • (J - s₀ • signMatrix ℝ f) := by
      ext x y
      simp only [G, J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, signMatrix_apply, f,
        smul_eq_mul, g]
      cases hD0 : D 0 <;> cases hDz : D (weight (bitAnd x y)) <;> simp [s₀, hD0] <;> norm_num
    rw [hGs]
    have hJ : J.rank ≤ 1 := by
      simpa [J, Matrix.vecMulVec] using
        Matrix.rank_vecMulVec_le (fun _ : BitString n ↦ (1 : ℝ)) (fun _ : BitString n ↦ (1 : ℝ))
    calc ((2 : ℝ)⁻¹ • (J - s₀ • signMatrix ℝ f)).rank
        ≤ (J - s₀ • signMatrix ℝ f).rank := Matrix.rank_smul_le _ _
      _ ≤ J.rank + (s₀ • signMatrix ℝ f).rank := Matrix.rank_sub_le _ _
      _ ≤ 1 + (signMatrix ℝ f).rank := Nat.add_le_add hJ (Matrix.rank_smul_le _ _)
      _ = (signMatrix ℝ f).rank + 1 := Nat.add_comm 1 _
  let supp (x : BitString n) : Finset (Fin n) := univ.filter fun i ↦ x i = true
  let hsupp_bij : BitString n ≃ Finset (Fin n) :=
    { toFun := supp
      invFun := fun S i ↦ decide (i ∈ S)
      left_inv := fun x ↦ funext fun i ↦ by cases h : x i <;> simp [supp, h]
      right_inv := fun S ↦ Finset.ext fun i ↦ by simp [supp] }
  have hsupp_and (x y : BitString n) : supp (bitAnd x y) = supp x ∩ supp y := by
    ext i; simp [supp, bitAnd_apply]
  let Z : Matrix (BitString n) (Finset (Fin n)) ℝ := Matrix.of fun x S ↦ if S ⊆ supp x then 1 else 0
  let W : Matrix (Finset (Fin n)) (BitString n) ℝ :=
    Matrix.of fun S x ↦ if supp x ⊆ S then (-1 : ℝ) ^ (S \ supp x).card else 0
  let Dc : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := Matrix.diagonal fun S ↦ c S.card
  have hG_fac : G = Z * Dc * Zᵀ := by
    ext x y
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Dc, Matrix.diagonal_apply,
      Z, Matrix.of_apply]
    have hsum1 : ∀ S : Finset (Fin n),
        (∑ S₁ : Finset (Fin n),
          (if S₁ ⊆ supp x then (1 : ℝ) else 0) * (if S₁ = S then c S₁.card else 0)) =
          if S ⊆ supp x then c S.card else 0 := by
      intro S
      rw [Finset.sum_eq_single S (fun S₁ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (mem_univ S) h)]
      simp
    simp_rw [hsum1]
    let A := supp x ∩ supp y
    have hsum2 : (∑ S : Finset (Fin n),
        (if S ⊆ supp x then c S.card else 0) * if S ⊆ supp y then 1 else 0) =
        ∑ S ∈ A.powerset, c S.card := by
      trans ∑ S : Finset (Fin n), if S ∈ A.powerset then c S.card else 0
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hx : S ⊆ supp x <;> by_cases hy : S ⊆ supp y <;>
          simp [A, mem_powerset, subset_inter_iff, hx, hy]
      · rw [← Finset.sum_filter]
        congr 1
        ext S
        simp
    rw [hsum2]
    have hAn : A.card ≤ n := by simpa using card_le_univ A
    have hcard_eq : A.card = weight (bitAnd x y) := by
      change (supp x ∩ supp y).card = weight (bitAnd x y)
      rw [← hsupp_and x y]
      rfl
    have hfib : ∑ S ∈ A.powerset, c S.card =
        ∑ k ∈ range (n + 1), c k * (Nat.choose A.card k : ℝ) := by
      have hpart : A.powerset = (range (n + 1)).biUnion (fun k ↦ A.powersetCard k) := by
        ext S
        simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
        constructor
        · intro hSA
          exact ⟨S.card, Nat.lt_succ_of_le ((card_le_card hSA).trans hAn), hSA, rfl⟩
        · rintro ⟨k, _, hSA, _⟩
          exact hSA
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2],
          Finset.sum_const, nsmul_eq_mul, card_powersetCard, mul_comm]
      · intro k₁ _ k₂ _ hne
        exact disjoint_left.mpr fun S h1 h2 ↦ hne
          ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    change g (weight (bitAnd x y)) = ∑ S ∈ A.powerset, c S.card
    rw [hfib, hcard_eq]
    exact (hgeval (weight (bitAnd x y)) (weight_le_length _)).symm
  have hWZ : W * Z = 1 := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.one_apply, W, Z, Matrix.of_apply]
    have hsupp_eq : ∀ x : BitString n, supp x = hsupp_bij x := fun _ ↦ rfl
    simp_rw [hsupp_eq]
    rw [Fintype.sum_equiv hsupp_bij _
      (fun A ↦ (if A ⊆ S then (-1 : ℝ) ^ (S \ A).card else 0) * if T ⊆ A then 1 else 0)
      (fun _ ↦ rfl)]
    by_cases hTS : T ⊆ S
    · have hsum : (∑ A : Finset (Fin n),
          (if A ⊆ S then (-1 : ℝ) ^ (S \ A).card else 0) * if T ⊆ A then 1 else 0) =
          ∑ R ∈ (S \ T).powerset, (-1 : ℝ) ^ R.card := by
        trans ∑ A ∈ univ.filter (fun A : Finset (Fin n) ↦ A ⊆ S ∧ T ⊆ A),
            (-1 : ℝ) ^ (S \ A).card
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          by_cases h1 : A ⊆ S <;> by_cases h2 : T ⊆ A <;> simp [h1, h2]
        · refine Finset.sum_bij (fun A _ ↦ S \ A) ?_ ?_ ?_ ?_
          · intro A hA
            obtain ⟨_, hTA⟩ := (mem_filter.mp hA).2
            exact mem_powerset.mpr (sdiff_subset_sdiff Subset.rfl hTA)
          · intro A₁ hA₁ A₂ hA₂ heq
            have h1 : A₁ ⊆ S := (mem_filter.mp hA₁).2.1
            have h2 : A₂ ⊆ S := (mem_filter.mp hA₂).2.1
            rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
          · intro R hR
            have hRsub : R ⊆ S \ T := mem_powerset.mp hR
            refine ⟨S \ R, mem_filter.mpr ⟨mem_univ _, sdiff_subset, fun i hiT ↦ ?_⟩, ?_⟩
            · refine mem_sdiff.mpr ⟨hTS hiT, fun hiR ↦ (mem_sdiff.mp (hRsub hiR)).2 hiT⟩
            · exact Finset.sdiff_sdiff_eq_self (hRsub.trans sdiff_subset)
          · intro A _; rfl
      rw [hsum]
      by_cases hST : S = T
      · subst hST; simp
      · have hne : S \ T ≠ ∅ := by
          intro hemp; rw [sdiff_eq_empty_iff_subset] at hemp
          exact hST (Subset.antisymm hemp hTS)
        have hz := congrArg (Int.cast : ℤ → ℝ) (Finset.sum_powerset_neg_one_pow_card (x := S \ T))
        simpa [hne, hST] using hz
    · have hne : S ≠ T := fun h ↦ hTS (h ▸ Subset.rfl)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun A _ ↦ ?_
      by_cases h1 : A ⊆ S
      · by_cases h2 : T ⊆ A
        · exact absurd (h2.trans h1) hTS
        · simp [h1, h2]
      · simp [h1]
  have hDc_le : Dc.rank ≤ G.rank := by
    have hZW_eq : (W * G * Wᵀ) = Dc := by
      calc W * G * Wᵀ = W * (Z * Dc * Zᵀ) * Wᵀ := by rw [hG_fac]
        _ = (W * Z) * Dc * (W * Z)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Dc := by rw [hWZ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [← hZW_eq]
    exact (Matrix.rank_mul_le_left (W * G) Wᵀ).trans (Matrix.rank_mul_le_right W G)
  have hDc_rank : ∀ k ≤ n, c k ≠ 0 → Nat.choose n k ≤ Dc.rank := by
    intro k hk hck
    let idx := {S : Finset (Fin n) // S.card = k}
    let Dsub : Matrix idx idx ℝ := Dc.submatrix Subtype.val Subtype.val
    have hsub_rank : Dsub.rank ≤ Dc.rank := Matrix.rank_submatrix_le _ _ _
    have hDsub_eq : Dsub = Matrix.diagonal (fun _ : idx ↦ c k) := by
      ext S T
      simp only [Dsub, Dc, Matrix.submatrix_apply, Matrix.diagonal_apply]
      by_cases h : S = T
      · subst h; simp [S.2]
      · simp [h, Subtype.coe_inj]
    have hunit : IsUnit Dsub := by
      rw [Matrix.isUnit_iff_isUnit_det, hDsub_eq, Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hck)
    have hcard : Fintype.card idx = Nat.choose n k := by
      rw [← card_bitString_weight_eq n k]
      exact (Fintype.card_congr (bitStringWeightEquivFinset n k)).symm
    have hrank_sub : Dsub.rank = Nat.choose n k := by
      rw [Matrix.rank_of_isUnit Dsub hunit, hcard]
    omega
  -- Step 3: Polynomial gap lemma — c_k cannot vanish on [L, 2L - 1] when t < L and 2L - 1 ≤ n.
  have hgap : ∀ L : ℕ, t < L → 2 * L - 1 ≤ n →
      ∃ k ∈ Finset.Icc L (2 * L - 1), c k ≠ 0 := by
    intro L htL h2Ln
    by_contra hvan
    push Not at hvan
    let P : ℝ[X] := ∑ k ∈ range L, C (c k / (k.factorial : ℝ)) * descPochhammer ℝ k
    have hPdeg : P.natDegree ≤ L - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      have hkL : k ≤ L - 1 := by have := mem_range.mp hk; omega
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((descPochhammer_natDegree ℝ k).le.trans hkL)
    have hPeval : ∀ z ≤ 2 * L - 1, P.eval (z : ℝ) = g z := by
      intro z hz
      rw [eval_finsetSum]
      have hterm : ∀ k ∈ range L, (C (c k / (k.factorial : ℝ)) * descPochhammer ℝ k).eval (z : ℝ) =
          c k * (Nat.choose z k : ℝ) := by
        intro k _
        rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
          Nat.descFactorial_eq_factorial_mul_choose]
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hterm, ← hgeval z (hz.trans h2Ln)]
      refine Finset.sum_subset (range_mono (by omega : L ≤ n + 1)) fun k hk hnL ↦ ?_
      simp only [mem_range] at hk hnL
      by_cases hkz : z < k
      · rw [Nat.choose_eq_zero_of_lt hkz, Nat.cast_zero, mul_zero]
      · have hk_mem : k ∈ Finset.Icc L (2 * L - 1) :=
          mem_Icc.mpr ⟨by omega, by omega⟩
        rw [hvan k hk_mem, zero_mul]
    have hP0 : P ≠ 0 := by
      intro h0
      have h1 := hPeval t (by omega)
      rw [h0, eval_zero, hg_t] at h1
      norm_num at h1
    have hP1 : P - 1 ≠ 0 := by
      intro h0
      have h1 := hPeval 0 (by omega)
      rw [sub_eq_zero.mp h0, eval_one, hg_zero 0 ht1] at h1
      norm_num at h1
    have hroots : ∀ z ∈ range (2 * L), (z : ℝ) ∈ P.roots ∨ (z : ℝ) ∈ (P - 1).roots := by
      intro z hz
      have hzle : z ≤ 2 * L - 1 := by have := mem_range.mp hz; omega
      have hv := hPeval z hzle
      by_cases hD : D z = D 0
      · left; rw [mem_roots hP0, IsRoot, hv]; simp [g, hD]
      · right; rw [mem_roots hP1, IsRoot, eval_sub, eval_one, hv]; simp [g, hD]
    let injNat : ℕ → ℝ := Nat.cast
    have hinj : Function.Injective injNat := Nat.cast_injective
    have hsub_roots : (range (2 * L)).image injNat ⊆ P.roots.toFinset ∪ (P - 1).roots.toFinset := by
      intro r hr
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
      rcases hroots z hz with h | h
      · exact mem_union_left _ (Multiset.mem_toFinset.mpr h)
      · exact mem_union_right _ (Multiset.mem_toFinset.mpr h)
    have hcard_le : 2 * L ≤ P.natDegree + (P - 1).natDegree := by
      calc 2 * L = ((range (2 * L)).image injNat).card := by
            rw [card_image_of_injective _ hinj, card_range]
        _ ≤ (P.roots.toFinset ∪ (P - 1).roots.toFinset).card := card_le_card hsub_roots
        _ ≤ P.roots.toFinset.card + (P - 1).roots.toFinset.card := card_union_le _ _
        _ ≤ P.roots.card + (P - 1).roots.card :=
            Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
        _ ≤ P.natDegree + (P - 1).natDegree :=
            Nat.add_le_add (Polynomial.card_roots' P) (Polynomial.card_roots' (P - 1))
    have hP1deg : (P - 1).natDegree ≤ L - 1 :=
      (Polynomial.natDegree_sub_C (p := P) (a := 1)).le.trans hPdeg
    omega
  -- Step 4: Combine bounds to prove 1/20 * log(∑_{i=t}^n choose n i) ≤ log(rank).
  have hct_ne : c t ≠ 0 := by rw [hc_t]; exact one_ne_zero
  have hchooset_le : Nat.choose n t ≤ (signMatrix ℝ f).rank + 1 :=
    (hDc_rank t htn hct_ne).trans (hDc_le.trans hG_le)
  have hsum_pos : (1 : ℝ) ≤ ∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ) := by
    have htmem : t ∈ Finset.Icc t n := mem_Icc.mpr ⟨le_rfl, htn⟩
    calc (1 : ℝ) ≤ (Nat.choose n t : ℝ) := by exact_mod_cast Nat.choose_pos htn
      _ ≤ ∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ) :=
          Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg _) htmem
  have hsum_le_pow : ∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ) ≤ (2 : ℝ) ^ n := by
    calc ∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)
        ≤ ∑ i ∈ range (n + 1), (Nat.choose n i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2))
            (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ n := by exact_mod_cast Nat.sum_range_choose n
  by_cases hn12 : n < 12
  · have hsum_le : ∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ) ≤ (2 : ℝ) ^ 11 :=
      hsum_le_pow.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hlog1 : Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) ≤ 11 * Real.log 2 := by
      calc Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ))
          ≤ Real.log ((2 : ℝ) ^ 11) := Real.log_le_log (by linarith) hsum_le
        _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog2 : Real.log 2 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hrank2)
    have hlog_nonneg : 0 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (signMatrix ℝ f).rank))
    nlinarith
  · push Not at hn12
    by_cases ht_half : n / 2 < t
    · -- For t > n / 2, choose n i is decreasing for i ≥ t.
      by_cases hteq : t = n
      · subst hteq
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
          Real.log_one, mul_zero]
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (signMatrix ℝ f).rank))
      · have htn1 : t ≤ n - 1 := by omega
        have hch_t : n ≤ Nat.choose n t := by
          have h1 : Nat.choose n 1 ≤ Nat.choose n t := by
            rw [← Nat.choose_symm htn]
            exact choose_le_choose_right_of_le_half (by omega) (by omega)
          simpa using h1
        have hdec : ∀ i ∈ Finset.Icc t n, Nat.choose n i ≤ Nat.choose n t := by
          intro i hi
          obtain ⟨hit, hin⟩ := mem_Icc.mp hi
          rw [← Nat.choose_symm htn, ← Nat.choose_symm hin]
          exact choose_le_choose_right_of_le_half (by omega) (by omega)
        have hsum_le_sq : ∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ) ≤
            ((Nat.choose n t : ℝ)) ^ 2 := by
          have hlen : (Finset.Icc t n).card ≤ Nat.choose n t := by
            rw [Nat.card_Icc]; omega
          calc ∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)
              ≤ ∑ _i ∈ Finset.Icc t n, (Nat.choose n t : ℝ) :=
                Finset.sum_le_sum fun i hi ↦ by exact_mod_cast hdec i hi
            _ = ((Finset.Icc t n).card : ℝ) * (Nat.choose n t : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Nat.choose n t : ℝ) * (Nat.choose n t : ℝ) := by
                gcongr
            _ = (Nat.choose n t : ℝ) ^ 2 := (sq _).symm
        have hrk_sq : (Nat.choose n t : ℝ) ≤ ((signMatrix ℝ f).rank : ℝ) ^ 2 := by
          have hn12' : 12 ≤ Nat.choose n t := hn12.trans hch_t
          have hr1 : Nat.choose n t ≤ (signMatrix ℝ f).rank + 1 := hchooset_le
          have hr2 : 11 ≤ (signMatrix ℝ f).rank := by omega
          have : Nat.choose n t ≤ (signMatrix ℝ f).rank * (signMatrix ℝ f).rank := by
            nlinarith
          exact_mod_cast (this.trans_eq (sq _).symm)
        have hrank_pos : (0 : ℝ) < (signMatrix ℝ f).rank := by
          exact_mod_cast (by omega : 0 < (signMatrix ℝ f).rank)
        have hlog_ch : Real.log (Nat.choose n t : ℝ) ≤
          2 * Real.log ((signMatrix ℝ f).rank : ℝ) := by
          calc Real.log (Nat.choose n t : ℝ)
              ≤ Real.log (((signMatrix ℝ f).rank : ℝ) ^ 2) :=
                Real.log_le_log (by exact_mod_cast Nat.choose_pos htn) hrk_sq
            _ = 2 * Real.log ((signMatrix ℝ f).rank : ℝ) := Real.log_pow _ _
        have hlog_sum : Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) ≤
            2 * Real.log (Nat.choose n t : ℝ) := by
          calc Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ))
              ≤ Real.log ((Nat.choose n t : ℝ) ^ 2) := Real.log_le_log (by linarith) hsum_le_sq
            _ = 2 * Real.log (Nat.choose n t : ℝ) := Real.log_pow _ _
        have hlog_sum_nn : 0 ≤ Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) :=
          Real.log_nonneg hsum_pos
        change 1 / 20 * Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) ≤
          Real.log ((signMatrix ℝ f).rank : ℝ)
        linarith
    · -- For t ≤ n / 2: either t > n / 3 (so choose n t ≥ 2^(n/3)) or use hgap at L = n/3 + 1.
      push Not at ht_half
      have hk_exists : ∃ k ≤ n, c k ≠ 0 ∧ 2 ^ (n / 3) ≤ Nat.choose n k := by
        let m := n / 5
        have hm5 : 5 * m ≤ n := by omega
        have h4m : 4 ^ m ≤ Nat.choose n m := four_pow_le_choose hm5
        have h2m : 2 ^ (n / 3) ≤ 4 ^ m := by
          have : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          rw [this]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        by_cases ht_third : n / 3 < t
        · refine ⟨t, htn, hct_ne,
          h2m.trans (h4m.trans (choose_mono_mid (by omega) (by omega) (by omega)))⟩
        · push Not at ht_third
          let L := n / 3 + 1
          obtain ⟨k, hkIcc, hck⟩ := hgap L (by omega) (by omega)
          obtain ⟨hklo, hkhi⟩ := mem_Icc.mp hkIcc
          have hkn : k ≤ n := hkhi.trans (by omega)
          have hk_mid : m ≤ k ∧ k ≤ n - m := by omega
          exact ⟨k, hkn, hck, h2m.trans (h4m.trans (choose_mono_mid (by omega) hk_mid.1 hk_mid.2))⟩
      obtain ⟨k, hkn, hck, hkpow⟩ := hk_exists
      have hrk_add : 2 ^ (n / 3) ≤ (signMatrix ℝ f).rank + 1 :=
        hkpow.trans ((hDc_rank k hkn hck).trans (hDc_le.trans hG_le))
      have h2_n4 : 2 ^ (n / 4) ≤ (signMatrix ℝ f).rank := by
        have h1 : 2 ^ (n / 4) + 1 ≤ 2 ^ (n / 3) := by
          have hpow1 : 2 ^ (n / 4) * 2 ≤ 2 ^ (n / 3) := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpos : 1 ≤ 2 ^ (n / 4) := Nat.one_le_two_pow
          omega
        omega
      have hlog_sum : Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) ≤ n * Real.log 2 := by
        calc Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ))
            ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log (by linarith) hsum_le_pow
          _ = n * Real.log 2 := Real.log_pow _ _
      have hlog_rank : ((n / 4 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((signMatrix ℝ f).rank : ℝ) := by
        calc ((n / 4 : ℕ) : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ (n / 4)) := (Real.log_pow 2 (n / 4)).symm
          _ ≤ Real.log ((signMatrix ℝ f).rank : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast h2_n4)
      have hn_le : (n : ℝ) ≤ 5 * ((n / 4 : ℕ) : ℝ) := by
        have : n ≤ 5 * (n / 4) := by omega
        exact_mod_cast this
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_sum_nn : 0 ≤ Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) :=
        Real.log_nonneg hsum_pos
      change 1 / 20 * Real.log (∑ i ∈ Finset.Icc t n, (Nat.choose n i : ℝ)) ≤
        Real.log ((signMatrix ℝ f).rank : ℝ)
      nlinarith


end Papers.lipics_stacs_2024_39
