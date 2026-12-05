module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Sokolovskii, Parv Agarwal, Luis
   Alberto Croquevielle, Zijian Zhou, Thomas Heinis, "Coding Over Coupon Collector Channels for
   Combinatorial Motif-Based DNA Storage", arXiv:2406.04141 (v1),
   https://arxiv.org/abs/2406.04141v1, DOI: https://doi.org/10.1109/TCOMM.2024.3506938. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Symmetric Discrete Memoryless Channels and Uniform Capacity Attainment

Formalizes Gallager's symmetry criterion (`\label{lemma:capacity-symmetric-channels}`, citing
Gallager, *Information Theory and Reliable Communication*, Theorem 4.5.2) on
`InformationTheory.DiscreteChannel`: if the output alphabet of a finite discrete memoryless channel
admits a partition into blocks on which every row of the transition matrix is a permutation of every
other row and every column is a permutation of every other column, then the uniform input
distribution `PMF.uniformFintype` achieves the single-letter information capacity `infoCapacity W`.

## Main declarations

- `Papers.arxiv_2406_04141.IsSymmetricBlock`: row and column permutation symmetry of a transition
  matrix restricted to an output subset `B : Finset Y`.
- `Papers.arxiv_2406_04141.isSymmetricBlock_of_twoValued`: sufficient criterion for two-valued
  (`{a, 0}`) transition blocks with constant row and column support cardinalities.
- `Papers.arxiv_2406_04141.IsSymmetricChannel`: existence of a finite block partition of the
  output alphabet into symmetric blocks.
- `Papers.arxiv_2406_04141.IsSymmetricChannel.channelMutualInfo_le_uniformFintype`: uniform input
  maximizes `channelMutualInfo p W`.
- `Papers.arxiv_2406_04141.IsSymmetricChannel.infoCapacity_eq_channelMutualInfo_uniformFintype`:
  Gallager Theorem 4.5.2 (`infoCapacity W = channelMutualInfo (PMF.uniformFintype X) W`).
- `Papers.arxiv_2406_04141.IsSymmetricChannel.uniformFintype_mem_optimalInputSet`:
  `PMF.uniformFintype X ∈ optimalInputSet W`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2406_04141

section SymmetricDMC

/-- A subset `B : Finset Y` of channel outputs is a **symmetric block** for
`W : DiscreteChannel X Y` if, on `X × B`, every row of the transition matrix is a permutation of
every other row and every column is a permutation of every other column (Gallager, Section 4.5). -/
def IsSymmetricBlock {X Y : Type*} (W : DiscreteChannel X Y) (B : Finset Y) : Prop :=
  (∀ x₁ x₂ : X, ∃ σ : Equiv.Perm B, ∀ y : B, W x₁ y.1 = W x₂ (σ y).1) ∧
    (∀ y₁ y₂ : B, ∃ τ : Equiv.Perm X, ∀ x : X, W x y₁.1 = W (τ x) y₂.1)

/-- Definitional unfolding of `IsSymmetricBlock`. -/
lemma isSymmetricBlock_def {X Y : Type*} (W : DiscreteChannel X Y) (B : Finset Y) :
    IsSymmetricBlock W B =
      ((∀ x₁ x₂ : X, ∃ σ : Equiv.Perm B, ∀ y : B, W x₁ y.1 = W x₂ (σ y).1) ∧
        (∀ y₁ y₂ : B, ∃ τ : Equiv.Perm X, ∀ x : X, W x y₁.1 = W (τ x) y₂.1)) :=
  rfl

/-- Sufficient condition for `IsSymmetricBlock W B`: if on `X × B` every transition entry equals
either `a` or `0`, every row has the same number of `a`-entries, and every column has the same
number of `a`-entries, then `B` is a symmetric block. -/
theorem isSymmetricBlock_of_twoValued {X Y : Type*} [Fintype X]
    (W : DiscreteChannel X Y) (B : Finset Y) (a : ℝ≥0∞)
    (htwo : ∀ x : X, ∀ y ∈ B, W x y = a ∨ W x y = 0)
    (hrow : ∀ x₁ x₂ : X, #{y ∈ B | W x₁ y = a} = #{y ∈ B | W x₂ y = a})
    (hcol : ∀ y₁ ∈ B, ∀ y₂ ∈ B, #{x : X | W x y₁ = a} = #{x : X | W x y₂ = a}) :
    IsSymmetricBlock W B := by
  classical
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ⟨fun x₁ x₂ ↦ ⟨Equiv.refl B, fun y ↦ ?_⟩, fun y₁ y₂ ↦ ⟨Equiv.refl X, fun x ↦ ?_⟩⟩
    · have h1 := htwo x₁ y.1 y.2
      have h2 := htwo x₂ y.1 y.2
      simp_all
    · have h1 := htwo x y₁.1 y₁.2
      have h2 := htwo x y₂.1 y₂.2
      simp_all
  · refine ⟨fun x₁ x₂ ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · let S₁ : Finset B := Finset.univ.filter fun y : B ↦ W x₁ y.1 = a
      let S₂ : Finset B := Finset.univ.filter fun y : B ↦ W x₂ y.1 = a
      have hcardS : #S₁ = #S₂ := by
        have h1 : #S₁ = #{y ∈ B | W x₁ y = a} := by
          refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
          · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact Finset.mem_filter.2 ⟨y.2, hy⟩
          · obtain ⟨hyB, hya⟩ := Finset.mem_filter.1 hy
            exact ⟨⟨y, hyB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hya⟩, rfl⟩
        have h2 : #S₂ = #{y ∈ B | W x₂ y = a} := by
          refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
          · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact Finset.mem_filter.2 ⟨y.2, hy⟩
          · obtain ⟨hyB, hya⟩ := Finset.mem_filter.1 hy
            exact ⟨⟨y, hyB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hya⟩, rfl⟩
        rw [h1, h2, hrow x₁ x₂]
      have hcardSc : #(Finset.univ \ S₁) = #(Finset.univ \ S₂) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardS]
      let e₁ : S₁ ≃ S₂ := Finset.equivOfCardEq hcardS
      let e₂ : {y : B // y ∉ S₁} ≃ {y : B // y ∉ S₂} :=
        (Equiv.subtypeEquivRight (fun y ↦ by simp)).symm.trans
          ((Finset.equivOfCardEq hcardSc).trans (Equiv.subtypeEquivRight (fun y ↦ by simp)))
      let σ : Equiv.Perm B :=
        (Equiv.sumCompl (fun y : B ↦ y ∈ S₁)).symm.trans
          ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun y : B ↦ y ∈ S₂)))
      refine ⟨σ, fun y ↦ ?_⟩
      by_cases hy : y ∈ S₁
      · have hσy : σ y = (e₁ ⟨y, hy⟩).1 := by
          simp [σ, hy]
        have hy1 : W x₁ y.1 = a := (Finset.mem_filter.1 hy).2
        have hy2 : W x₂ (e₁ ⟨y, hy⟩).1.1 = a := (Finset.mem_filter.1 (e₁ ⟨y, hy⟩).2).2
        rw [hσy, hy1, hy2]
      · have hσy : σ y = (e₂ ⟨y, hy⟩).1 := by
          simp [σ, hy]
        have hy1 : W x₁ y.1 = 0 := by
          rcases htwo x₁ y.1 y.2 with h | h
          · exact False.elim (hy (Finset.mem_filter.2 ⟨Finset.mem_univ y, h⟩))
          · exact h
        have hy2 : W x₂ (e₂ ⟨y, hy⟩).1.1 = 0 := by
          have hnot : (e₂ ⟨y, hy⟩).1 ∉ S₂ := (e₂ ⟨y, hy⟩).2
          rcases htwo x₂ (e₂ ⟨y, hy⟩).1.1 (e₂ ⟨y, hy⟩).1.2 with h | h
          · exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
          · exact h
        rw [hσy, hy1, hy2]
    · let T₁ : Finset X := Finset.univ.filter fun x : X ↦ W x y₁.1 = a
      let T₂ : Finset X := Finset.univ.filter fun x : X ↦ W x y₂.1 = a
      have hcardT : #T₁ = #T₂ := hcol y₁.1 y₁.2 y₂.1 y₂.2
      have hcardTc : #(Finset.univ \ T₁) = #(Finset.univ \ T₂) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardT]
      let e₁ : T₁ ≃ T₂ := Finset.equivOfCardEq hcardT
      let e₂ : {x : X // x ∉ T₁} ≃ {x : X // x ∉ T₂} :=
        (Equiv.subtypeEquivRight (fun x ↦ by simp)).symm.trans
          ((Finset.equivOfCardEq hcardTc).trans (Equiv.subtypeEquivRight (fun x ↦ by simp)))
      let τ : Equiv.Perm X :=
        (Equiv.sumCompl (fun x : X ↦ x ∈ T₁)).symm.trans
          ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun x : X ↦ x ∈ T₂)))
      refine ⟨τ, fun x ↦ ?_⟩
      by_cases hx : x ∈ T₁
      · have hτx : τ x = (e₁ ⟨x, hx⟩).1 := by simp [τ, hx]
        have hx1 : W x y₁.1 = a := (Finset.mem_filter.1 hx).2
        have hx2 : W (e₁ ⟨x, hx⟩).1 y₂.1 = a := (Finset.mem_filter.1 (e₁ ⟨x, hx⟩).2).2
        rw [hτx, hx1, hx2]
      · have hτx : τ x = (e₂ ⟨x, hx⟩).1 := by simp [τ, hx]
        have hx1 : W x y₁.1 = 0 := by
          rcases htwo x y₁.1 y₁.2 with h | h
          · exact False.elim (hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩))
          · exact h
        have hx2 : W (e₂ ⟨x, hx⟩).1 y₂.1 = 0 := by
          have hnot : (e₂ ⟨x, hx⟩).1 ∉ T₂ := (e₂ ⟨x, hx⟩).2
          rcases htwo (e₂ ⟨x, hx⟩).1 y₂.1 y₂.2 with h | h
          · exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
          · exact h
        rw [hτx, hx1, hx2]

/-- A discrete memoryless channel `W : DiscreteChannel X Y` is **symmetric** if there exists a
finite family `P : Finset (Finset Y)` of pairwise disjoint nonempty output subsets covering `Y`
such that every block `B ∈ P` is a symmetric block (`IsSymmetricBlock W B`). -/
def IsSymmetricChannel {X Y : Type*} (W : DiscreteChannel X Y) : Prop :=
  ∃ P : Finset (Finset Y),
    (∀ B ∈ P, B.Nonempty) ∧
    (P : Set (Finset Y)).PairwiseDisjoint id ∧
    (∀ y : Y, ∃ B ∈ P, y ∈ B) ∧
    (∀ B ∈ P, IsSymmetricBlock W B)

/-- Definitional unfolding of `IsSymmetricChannel`. -/
lemma isSymmetricChannel_def {X Y : Type*} (W : DiscreteChannel X Y) :
    IsSymmetricChannel W =
      ∃ P : Finset (Finset Y),
        (∀ B ∈ P, B.Nonempty) ∧
        (P : Set (Finset Y)).PairwiseDisjoint id ∧
        (∀ y : Y, ∃ B ∈ P, y ∈ B) ∧
        (∀ B ∈ P, IsSymmetricBlock W B) :=
  rfl

private lemma sum_block_eq_of_isSymmetricBlock {X Y : Type*} {W : DiscreteChannel X Y}
    {B : Finset Y} (hB : IsSymmetricBlock W B) (f : ℝ → ℝ) (x₁ x₂ : X) :
    ∑ y ∈ B, f (W x₁ y).toReal = ∑ y ∈ B, f (W x₂ y).toReal := by
  obtain ⟨σ, hσ⟩ := hB.1 x₁ x₂
  rw [← Finset.sum_coe_sort B (fun y ↦ f (W x₁ y).toReal),
    ← Finset.sum_coe_sort B (fun y ↦ f (W x₂ y).toReal)]
  refine Fintype.sum_equiv σ _ _ fun y ↦ ?_
  rw [hσ y]

private lemma sum_col_eq_of_isSymmetricBlock {X Y : Type*} [Fintype X]
    {W : DiscreteChannel X Y} {B : Finset Y} (hB : IsSymmetricBlock W B)
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) :
    ∑ x : X, (W x y₁).toReal = ∑ x : X, (W x y₂).toReal := by
  obtain ⟨τ, hτ⟩ := hB.2 ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  refine Fintype.sum_equiv τ _ _ fun x ↦ ?_
  rw [hτ x]

private lemma sum_cover_univ {α : Type*} [Fintype α]
    (P : Finset (Finset α)) (hdisj : (P : Set (Finset α)).PairwiseDisjoint id)
    (hcov : ∀ a : α, ∃ B ∈ P, a ∈ B) (g : α → ℝ) :
    ∑ a : α, g a = ∑ B ∈ P, ∑ a ∈ B, g a := by
  classical
  have huniv : (Finset.univ : Finset α) = P.biUnion id := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact hcov a
  conv_lhs => rw [huniv]
  exact Finset.sum_biUnion hdisj

/-- In a symmetric channel `W`, the conditional output Shannon entropy `pmfShannonEntropyReal (W x)`
is independent of the input symbol `x`. -/
theorem IsSymmetricChannel.pmfShannonEntropyReal_const {X Y : Type*} [Fintype Y]
    {W : DiscreteChannel X Y} (hW : IsSymmetricChannel W) (x₁ x₂ : X) :
    pmfShannonEntropyReal (W x₁) = pmfShannonEntropyReal (W x₂) := by
  classical
  obtain ⟨P, _, hdisj, hcov, hP⟩ := hW
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    sum_cover_univ P hdisj hcov (fun y ↦ Real.negMulLog (W x₁ y).toReal),
    sum_cover_univ P hdisj hcov (fun y ↦ Real.negMulLog (W x₂ y).toReal)]
  exact Finset.sum_congr rfl fun B hB ↦
    sum_block_eq_of_isSymmetricBlock (hP B hB) Real.negMulLog x₁ x₂

/-- For any input distribution `p : PMF X` on a symmetric block `B`, the total output probability
of `B` equals that under `PMF.uniformFintype X`. -/
theorem IsSymmetricBlock.sum_channelOutputPMF_eq {X Y : Type*} [Fintype X] [Nonempty X]
    {W : DiscreteChannel X Y} {B : Finset Y} (hB : IsSymmetricBlock W B) (p : PMF X) :
    ∑ y ∈ B, (channelOutputPMF p W y).toReal =
      ∑ y ∈ B, (channelOutputPMF (PMF.uniformFintype X) W y).toReal := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hgen : ∀ q : PMF X,
      ∑ y ∈ B, (channelOutputPMF q W y).toReal = ∑ y ∈ B, (W x₀ y).toReal := fun q ↦ by
    simp_rw [toReal_channelOutputPMF_apply]
    rw [Finset.sum_comm]
    have hrow : ∀ x : X,
        ∑ y ∈ B, (q x).toReal * (W x y).toReal = (q x).toReal * ∑ y ∈ B, (W x₀ y).toReal :=
      fun x ↦ by
        rw [← Finset.mul_sum]
        congr 1
        exact sum_block_eq_of_isSymmetricBlock hB id x x₀
    simp_rw [hrow, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hgen p, hgen (PMF.uniformFintype X)]

/-- Under the uniform input distribution `PMF.uniformFintype X`, the output marginal of a symmetric
channel is constant on every symmetric block `B`. -/
theorem IsSymmetricBlock.channelOutputPMF_uniformFintype_eq_div {X Y : Type*}
    [Fintype X] [Nonempty X] {W : DiscreteChannel X Y} {B : Finset Y} (hB : IsSymmetricBlock W B)
    {y : Y} (hy : y ∈ B) :
    (channelOutputPMF (PMF.uniformFintype X) W y).toReal =
      (∑ y' ∈ B, (channelOutputPMF (PMF.uniformFintype X) W y').toReal) / (B.card : ℝ) := by
  have hconst : ∀ y' ∈ B,
      (channelOutputPMF (PMF.uniformFintype X) W y').toReal =
        (channelOutputPMF (PMF.uniformFintype X) W y).toReal := fun y' hy' ↦ by
    simp_rw [toReal_channelOutputPMF_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum]
    rw [sum_col_eq_of_isSymmetricBlock hB hy' hy]
  have hsum : ∑ y' ∈ B, (channelOutputPMF (PMF.uniformFintype X) W y').toReal =
      (B.card : ℝ) * (channelOutputPMF (PMF.uniformFintype X) W y).toReal := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨y, hy⟩).ne'
  rw [hsum, mul_div_cancel_left₀ _ hBpos]

private lemma sum_negMulLog_le_uniform_on_block {Y : Type*} {B : Finset Y} (q u : Y → ℝ)
    (hq_nonneg : ∀ y ∈ B, 0 ≤ q y)
    (hu_const : ∀ y ∈ B, u y = (∑ y' ∈ B, u y') / (B.card : ℝ))
    (hu_nonneg : ∀ y ∈ B, 0 ≤ u y) (hsum_eq : ∑ y ∈ B, q y = ∑ y ∈ B, u y) :
    ∑ y ∈ B, Real.negMulLog (q y) ≤ ∑ y ∈ B, Real.negMulLog (u y) := by
  set c : ℝ := ∑ y' ∈ B, u y'
  have hc_nonneg : 0 ≤ c := Finset.sum_nonneg hu_nonneg
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
  · have hq0 : ∀ y ∈ B, q y = 0 := fun y hy ↦
      le_antisymm
        (by
          have hle := Finset.single_le_sum hq_nonneg hy
          linarith [hsum_eq, hc0])
        (hq_nonneg y hy)
    have hu0 : ∀ y ∈ B, u y = 0 := fun y hy ↦ by
      rw [hu_const y hy, ← hc0, zero_div]
    calc ∑ y ∈ B, Real.negMulLog (q y)
        = ∑ _y ∈ B, (0 : ℝ) := Finset.sum_congr rfl fun y hy ↦ by rw [hq0 y hy, Real.negMulLog_zero]
      _ = ∑ y ∈ B, Real.negMulLog (u y) :=
          Finset.sum_congr rfl fun y hy ↦ by rw [hu0 y hy, Real.negMulLog_zero]
      _ ≤ ∑ y ∈ B, Real.negMulLog (u y) := le_rfl
  · have hB_ne : B.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [c, hempty] at hc_pos
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB_ne)
    have hu_pos : ∀ y ∈ B, 0 < u y := fun y hy ↦ by
      rw [hu_const y hy]
      exact div_pos hc_pos hB_pos
    have hpt : ∀ y ∈ B, q y - u y ≤ q y * Real.log (q y / u y) := fun y hy ↦ by
      rcases eq_or_lt_of_le (hq_nonneg y hy) with hq0 | hq_pos
      · rw [← hq0]
        simp [(hu_pos y hy).le]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (hu_pos y hy) hq_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
        have h1 : q y * Real.log (u y / q y) = -(q y * Real.log (q y / u y)) := by
          rw [Real.log_div (hu_pos y hy).ne' hq_pos.ne', Real.log_div hq_pos.ne' (hu_pos y hy).ne']
          ring
        have h2 : q y * (u y / q y - 1) = u y - q y := by
          field_simp [hq_pos.ne']
        linarith
    have hkl : 0 ≤ ∑ y ∈ B, q y * Real.log (q y / u y) := by
      have hsum_diff : ∑ y ∈ B, (q y - u y) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      linarith [Finset.sum_le_sum hpt]
    have hterm : ∀ y ∈ B,
        q y * Real.log (q y / u y) =
          -Real.negMulLog (q y) - q y * Real.log (c / (B.card : ℝ)) := fun y hy ↦ by
      rcases eq_or_lt_of_le (hq_nonneg y hy) with hq0 | hq_pos
      · simp [← hq0]
      · rw [Real.log_div hq_pos.ne' (hu_pos y hy).ne', hu_const y hy, Real.negMulLog_def]
        ring
    have hsum_kl : ∑ y ∈ B, q y * Real.log (q y / u y) =
        -(∑ y ∈ B, Real.negMulLog (q y)) - c * Real.log (c / (B.card : ℝ)) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_eq,
        Finset.sum_neg_distrib]
    have hu_ent : ∑ y ∈ B, Real.negMulLog (u y) = -c * Real.log (c / (B.card : ℝ)) := by
      have h1 : ∀ y ∈ B, Real.negMulLog (u y) = -(c / (B.card : ℝ)) * Real.log (c / (B.card : ℝ)) :=
        fun y hy ↦ by rw [hu_const y hy, Real.negMulLog_def]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      field_simp [hB_pos.ne']
    linarith

/-- **Gallager's Symmetric Channel Theorem (Lemma 2)**: on a symmetric discrete memoryless channel
`W : DiscreteChannel X Y`, every input distribution `p : PMF X` satisfies
`channelMutualInfo p W ≤ channelMutualInfo (PMF.uniformFintype X) W`. -/
theorem IsSymmetricChannel.channelMutualInfo_le_uniformFintype {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {W : DiscreteChannel X Y} (hW : IsSymmetricChannel W)
    (p : PMF X) :
    channelMutualInfo p W ≤ channelMutualInfo (PMF.uniformFintype X) W := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hW_copy := hW
  obtain ⟨P, _, hdisj, hcov, hP⟩ := hW
  have hcond_eq :
      (∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x)) =
        ∑ x : X, (PMF.uniformFintype X x).toReal * pmfShannonEntropyReal (W x) := by
    have h1 : ∀ q : PMF X,
        (∑ x : X, (q x).toReal * pmfShannonEntropyReal (W x)) =
          pmfShannonEntropyReal (W x₀) := fun q ↦ by
      simp_rw [fun x ↦ hW_copy.pmfShannonEntropyReal_const x x₀, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one, one_mul]
    rw [h1 p, h1 (PMF.uniformFintype X)]
  have hout_le :
      pmfShannonEntropyReal (channelOutputPMF p W) ≤
        pmfShannonEntropyReal (channelOutputPMF (PMF.uniformFintype X) W) := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      sum_cover_univ P hdisj hcov (fun y ↦ Real.negMulLog (channelOutputPMF p W y).toReal),
      sum_cover_univ P hdisj hcov
        (fun y ↦ Real.negMulLog (channelOutputPMF (PMF.uniformFintype X) W y).toReal)]
    refine Finset.sum_le_sum fun B hB ↦ ?_
    exact sum_negMulLog_le_uniform_on_block
      (fun y ↦ (channelOutputPMF p W y).toReal)
      (fun y ↦ (channelOutputPMF (PMF.uniformFintype X) W y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun _ hy ↦ (hP B hB).channelOutputPMF_uniformFintype_eq_div hy)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      ((hP B hB).sum_channelOutputPMF_eq p)
  rw [channelMutualInfo_def, channelMutualInfo_def, hcond_eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hout_le _) (Real.log_pos (by norm_num)).le

/-- **Gallager Theorem 4.5.2 (Lemma 2)**: the information capacity of a symmetric discrete
memoryless channel `W : DiscreteChannel X Y` equals the mutual information achieved by the
uniform input distribution `PMF.uniformFintype X`. -/
theorem IsSymmetricChannel.infoCapacity_eq_channelMutualInfo_uniformFintype {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {W : DiscreteChannel X Y} (hW : IsSymmetricChannel W) :
    infoCapacity W = channelMutualInfo (PMF.uniformFintype X) W := by
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]
    exact csSup_le ⟨_, ⟨PMF.uniformFintype X, rfl⟩⟩
      fun _ ⟨p, hp⟩ ↦ hp ▸ hW.channelMutualInfo_le_uniformFintype p
  · exact channelMutualInfo_le_infoCapacity (PMF.uniformFintype X) W

/-- The uniform input distribution `PMF.uniformFintype X` belongs to `optimalInputSet W` for
every symmetric discrete memoryless channel `W`. -/
theorem IsSymmetricChannel.uniformFintype_mem_optimalInputSet {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {W : DiscreteChannel X Y} (hW : IsSymmetricChannel W) :
    PMF.uniformFintype X ∈ optimalInputSet W := by
  rw [mem_optimalInputSet_iff, hW.infoCapacity_eq_channelMutualInfo_uniformFintype]

end SymmetricDMC

end Papers.arxiv_2406_04141

end
