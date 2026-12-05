module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Srivastava, "Improved List Size
   for Folded Reed-Solomon Codes", arXiv:2410.09031 (v1), https://arxiv.org/abs/2410.09031.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine-Subspace and Hamming-Ball Intersections for General Linear Codes

This module formalizes the fractional coding-theory preliminaries (Section 3) and the
alphabet-independent upper bounds on the intersection of low-dimensional affine subspaces with
Hamming list-decoding balls (Section 2 and Section 4) of Shashank Srivastava,
"Improved List Size for Folded Reed-Solomon Codes" (`arXiv:2410.09031v1`).

## Main declarations

* `Papers.arxiv_2410_09031.fractionalHammingDist`,
  `Papers.arxiv_2410_09031.fractionalHammingAgr`,
  `Papers.arxiv_2410_09031.listDecodingBall`,
  `Papers.arxiv_2410_09031.codeFractionalDist`,
  `Papers.arxiv_2410_09031.codeRate`: fractional Hamming distance and agreement, open
  fractional list-decoding ball, fractional minimum distance, and code rate over finite
  coordinate sets and alphabets, with `_def`, `@[simp, grind =]`, complementarity, radius
  monotonicity, non-positive radius emptiness, and minimum-distance lower bound lemmas.
* `Papers.arxiv_2410_09031.dimOne_affine_inter_listDecodingBall_le`: a 1-dimensional affine
  subspace contained in a linear code of fractional distance `Δ` intersects any open Hamming
  ball of radius `(k : ℝ) / (k + 1) * Δ` (`k ≥ 1`) in at most `k` codewords.
* `Papers.arxiv_2410_09031.dim_affine_inter_listDecodingBall_le`: by induction on the
  direction dimension `d ≥ 1` and coordinate-slice double counting, a `d`-dimensional affine
  subspace contained in a linear code of fractional distance `Δ` intersects any open Hamming
  ball of radius `(k : ℝ) / (k + 1) * Δ` (`k ≥ 1`) in at most `k * (k + 1) ^ (d - 1)`
  codewords.
* `Papers.arxiv_2410_09031.dimOne_affine_inter_listDecodingBall_le_codeFractionalDist`,
  `Papers.arxiv_2410_09031.dim_affine_inter_listDecodingBall_le_codeFractionalDist`:
  specializations taking `Δ = codeFractionalDist (C : Set _)`.
* `Papers.arxiv_2410_09031.linearCode_dim_affine_inter_listDecodingBall_le`,
  `Papers.arxiv_2410_09031.linearCode_dim_affine_inter_listDecodingBall_le_codeFractionalDist`:
  specializations to `TauCeti.LinearCode F (Fin n)` over alphabet `F`.
* `Papers.arxiv_2410_09031.reedSolomon_zmod_seven_codeFractionalDist`,
  `Papers.arxiv_2410_09031.reedSolomon_zmod_seven_codeRate`,
  `Papers.arxiv_2410_09031.reedSolomon_zmod_seven_dimOne_affine_inter_witness`,
  `Papers.arxiv_2410_09031.reedSolomon_zmod_seven_dimTwo_affine_inter_witness`:
  non-vacuity witnesses on a `[5, 2, 4]_7` Reed–Solomon code over `ZMod 7`.

## Source correspondence

* `arXiv:2410.09031v1`, Section 1.1 (`intro.tex`), Section 2 (`overview.tex`,
  Theorem 2.1), Section 3 (`prelims.tex`, Definitions of distance, agreement, code
  distance/rate, and list of codewords), and Section 4 (`main.tex`, Lemma 4.1, Lemma 4.3).
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2410_09031

/-! ### 1. Fractional Hamming distance, agreement, list-decoding balls, distance, and rate -/

section Preliminaries

/-- Fractional Hamming distance `(hammingDist f g : ℝ) / Fintype.card ι` between two words
`f g : ι → α` over a finite coordinate type `ι`. -/
def fractionalHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) : ℝ :=
  (hammingDist f g : ℝ) / Fintype.card ι

/-- Defining formula for `fractionalHammingDist`. -/
theorem fractionalHammingDist_def {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    fractionalHammingDist f g = (hammingDist f g : ℝ) / Fintype.card ι := (rfl)

/-- Unfolding equation for `fractionalHammingDist`. -/
@[simp, grind =]
theorem fractionalHammingDist_apply {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    fractionalHammingDist f g = (hammingDist f g : ℝ) / Fintype.card ι := (rfl)

/-- Fractional Hamming agreement `((Finset.univ.filter fun i ↦ f i = g i).card : ℝ) /
Fintype.card ι` between two words `f g : ι → α` over a finite coordinate type `ι`. -/
def fractionalHammingAgr {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) : ℝ :=
  ((Finset.univ.filter fun i : ι ↦ f i = g i).card : ℝ) / Fintype.card ι

/-- Defining formula for `fractionalHammingAgr`. -/
theorem fractionalHammingAgr_def {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    fractionalHammingAgr f g =
      ((Finset.univ.filter fun i : ι ↦ f i = g i).card : ℝ) / Fintype.card ι := (rfl)

/-- Unfolding equation for `fractionalHammingAgr`. -/
@[simp, grind =]
theorem fractionalHammingAgr_apply {ι α : Type*} [Fintype ι] [DecidableEq α] (f g : ι → α) :
    fractionalHammingAgr f g =
      ((Finset.univ.filter fun i : ι ↦ f i = g i).card : ℝ) / Fintype.card ι := (rfl)

/-- The open list-decoding Hamming ball `{h ∈ C | fractionalHammingDist g h < η}` of radius `η`
around received word `g` inside a code `C : Set (ι → α)`. -/
def listDecodingBall {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (g : ι → α) (η : ℝ) : Set (ι → α) :=
  {h ∈ C | fractionalHammingDist g h < η}

/-- Defining set expression for `listDecodingBall`. -/
theorem listDecodingBall_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (g : ι → α) (η : ℝ) :
    listDecodingBall C g η = {h ∈ C | fractionalHammingDist g h < η} := (rfl)

/-- Membership characterization for `listDecodingBall`. -/
@[simp, grind =]
theorem mem_listDecodingBall {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {g h : ι → α} {η : ℝ} :
    h ∈ listDecodingBall C g η ↔ h ∈ C ∧ fractionalHammingDist g h < η := Iff.rfl

/-- Fractional minimum Hamming distance `((C.hammingMinDist : ℕ) : ℝ) / Fintype.card ι` of a code
`C : Set (ι → α)`. -/
def codeFractionalDist {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) : ℝ :=
  ((C.hammingMinDist : ℕ) : ℝ) / Fintype.card ι

/-- Defining formula for `codeFractionalDist`. -/
theorem codeFractionalDist_def {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    codeFractionalDist C = ((C.hammingMinDist : ℕ) : ℝ) / Fintype.card ι := (rfl)

/-- Unfolding equation for `codeFractionalDist`. -/
@[simp, grind =]
theorem codeFractionalDist_apply {ι α : Type*} [Fintype ι] [DecidableEq α] (C : Set (ι → α)) :
    codeFractionalDist C = ((C.hammingMinDist : ℕ) : ℝ) / Fintype.card ι := (rfl)

/-- Rate `Real.logb (Fintype.card α) (Nat.card C) / Fintype.card ι` of a code `C : Set (ι → α)`
over finite coordinate type `ι` and finite alphabet `α`. -/
def codeRate {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) : ℝ :=
  Real.logb (Fintype.card α) (Nat.card C) / Fintype.card ι

/-- Defining formula for `codeRate`. -/
theorem codeRate_def {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) :
    codeRate C = Real.logb (Fintype.card α) (Nat.card C) / Fintype.card ι := (rfl)

/-- Unfolding equation for `codeRate`. -/
@[simp, grind =]
theorem codeRate_apply {ι α : Type*} [Fintype ι] [Fintype α] (C : Set (ι → α)) :
    codeRate C = Real.logb (Fintype.card α) (Nat.card C) / Fintype.card ι := (rfl)

/-- Fractional Hamming distance is always nonnegative. -/
theorem fractionalHammingDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f g : ι → α) : 0 ≤ fractionalHammingDist f g := by
  rw [fractionalHammingDist_def]
  positivity

/-- On any nonempty finite coordinate type `ι`, the fractional Hamming distance and fractional
Hamming agreement between two words sum to `1`. -/
theorem fractionalHammingDist_add_fractionalHammingAgr {ι α : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq α] (f g : ι → α) :
    fractionalHammingDist f g + fractionalHammingAgr f g = 1 := by
  rw [fractionalHammingDist_def, fractionalHammingAgr_def]
  have hpart := (Finset.univ : Finset ι).card_filter_add_card_filter_not (fun i ↦ f i = g i)
  rw [Finset.card_univ] at hpart
  have hdist : hammingDist f g = (Finset.univ.filter fun i : ι ↦ ¬ f i = g i).card := (rfl)
  have hsum : (hammingDist f g : ℝ) +
      ((Finset.univ.filter fun i : ι ↦ f i = g i).card : ℝ) = Fintype.card ι := by
    exact_mod_cast (add_comm (Finset.univ.filter fun i : ι ↦ f i = g i).card (hammingDist f g) ▸
      hdist ▸ hpart)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← add_div, hsum, div_self hcard]

/-- List-decoding balls are monotone in the radius parameter `η`. -/
@[gcongr]
theorem listDecodingBall_mono {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (g : ι → α) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    listDecodingBall C g η₁ ⊆ listDecodingBall C g η₂ := by
  intro h hh
  rw [mem_listDecodingBall] at hh ⊢
  exact ⟨hh.1, hh.2.trans_le hη⟩

/-- A list-decoding ball of non-positive radius `η ≤ 0` is empty. -/
theorem listDecodingBall_eq_empty_of_le_zero {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) (g : ι → α) {η : ℝ} (hη : η ≤ 0) :
    listDecodingBall C g η = ∅ := by
  ext h
  simp only [mem_listDecodingBall, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hlt
  linarith [fractionalHammingDist_nonneg g h]

/-- The fractional minimum distance of `C` bounds the fractional Hamming distance between any two
distinct codewords in `C` from below. -/
theorem codeFractionalDist_le_fractionalHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {h₁ h₂ : ι → α} (hh₁ : h₁ ∈ C) (hh₂ : h₂ ∈ C) (hne : h₁ ≠ h₂) :
    codeFractionalDist C ≤ fractionalHammingDist h₁ h₂ := by
  rw [codeFractionalDist_def, fractionalHammingDist_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.hammingMinDist_le hh₁ hh₂ hne)) (Nat.cast_nonneg _)

end Preliminaries

/-! ### 2. Affine-subspace and Hamming-ball intersection bounds -/

section AffineIntersection

/-- When `Δ ≤ 0`, any open list-decoding ball of radius `(k : ℝ) / (k + 1) * Δ` has empty
intersection with any affine subspace. -/
private lemma empty_and_natCard_of_nonpos
    {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ) (hΔ : Δ ≤ 0)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (g : Fin n → Fin m → F) (k : ℕ) :
    ((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)).Finite ∧
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) = 0 := by
  have hrad : (k : ℝ) / (k + 1) * Δ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ
  rw [listDecodingBall_eq_empty_of_le_zero (C : Set _) g hrad, Set.inter_empty]
  exact ⟨Set.finite_empty, by simp⟩

/-- Agreement-set lower bound on a coordinate subset `S` of size `≥ Δ * n`: any word `h` in the
open ball of radius `(k : ℝ) / (k + 1) * Δ` around `g` agrees with `g` on strictly more than
`(S.card : ℝ) / (k + 1)` coordinates of `S`. -/
private lemma card_div_lt_card_filter_agree
    {α : Type*} [DecidableEq α] {n : ℕ} [NeZero n]
    (Δ : ℝ) (g h : Fin n → α) (k : ℕ)
    (S : Finset (Fin n)) (hS : Δ * n ≤ S.card)
    (hh : fractionalHammingDist g h < (k : ℝ) / (k + 1) * Δ) :
    (S.card : ℝ) / (k + 1) < ((S.filter fun i ↦ h i = g i).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [fractionalHammingDist_def, Fintype.card_fin] at hh
  have hdist_lt : (hammingDist g h : ℝ) < (k : ℝ) / (k + 1) * (S.card : ℝ) := by
    have hmul : (hammingDist g h : ℝ) < (k : ℝ) / (k + 1) * (Δ * n) := by
      calc (hammingDist g h : ℝ)
          = ((hammingDist g h : ℝ) / n) * n := (div_mul_cancel₀ _ hn_pos.ne').symm
        _ < ((k : ℝ) / (k + 1) * Δ) * n := mul_lt_mul_of_pos_right hh hn_pos
        _ = (k : ℝ) / (k + 1) * (Δ * n) := mul_assoc _ _ _
    exact hmul.trans_le (mul_le_mul_of_nonneg_left hS (by positivity))
  have hsub_le : S.card - (S.filter fun i ↦ h i = g i).card ≤ hammingDist g h := by
    have hpart := S.card_filter_add_card_filter_not (fun i ↦ h i = g i)
    have hsub : S.filter (fun i ↦ ¬ h i = g i) ⊆ Finset.univ.filter (fun i ↦ g i ≠ h i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm] at hi ⊢
      exact hi.2
    have hcard_not : (S.filter fun i ↦ ¬ h i = g i).card ≤ hammingDist g h :=
      Finset.card_le_card hsub
    omega
  have hle_real : (S.card : ℝ) - ((S.filter fun i ↦ h i = g i).card : ℝ) ≤
      (hammingDist g h : ℝ) := by
    have hle_add : S.card ≤ (S.filter fun i ↦ h i = g i).card + hammingDist g h := by omega
    have hle_cast : (S.card : ℝ) ≤ ((S.filter fun i ↦ h i = g i).card : ℝ) +
        (hammingDist g h : ℝ) := by exact_mod_cast hle_add
    linarith
  have hsub_lt : (S.card : ℝ) - ((S.filter fun i ↦ h i = g i).card : ℝ) <
      (k : ℝ) / (k + 1) * (S.card : ℝ) := hle_real.trans_lt hdist_lt
  have hcoeff : (S.card : ℝ) / (k + 1) = (S.card : ℝ) - (k : ℝ) / (k + 1) * (S.card : ℝ) := by
    field_simp [hk1_pos.ne']
    ring
  linarith

/-- Rank-nullity bound for coordinate projection on a submodule: if some `v ∈ D` has `v i ≠ 0`,
then `Module.finrank F (D ⊓ LinearMap.ker (LinearMap.proj i)) ≤ Module.finrank F D - 1`. -/
private lemma finrank_inf_ker_proj_le
    {F : Type*} [Field F] {n m : ℕ}
    (D : Submodule F (Fin n → Fin m → F)) [FiniteDimensional F D]
    (i : Fin n) (hv : ∃ v ∈ D, v i ≠ 0) :
    Module.finrank F (D ⊓ LinearMap.ker (LinearMap.proj i) :
      Submodule F (Fin n → Fin m → F)) ≤ Module.finrank F D - 1 := by
  let φ : D →ₗ[F] (Fin m → F) := (LinearMap.proj i).comp D.subtype
  have hmap : (LinearMap.ker φ).map D.subtype = D ⊓ LinearMap.ker (LinearMap.proj i) := by
    ext x
    simp only [φ, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.proj_apply, Subtype.exists, exists_and_right,
      exists_eq_right, exists_prop, Submodule.mem_inf]
  have hker_eq : Module.finrank F (D ⊓ LinearMap.ker (LinearMap.proj i) :
      Submodule F (Fin n → Fin m → F)) = Module.finrank F (LinearMap.ker φ) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective D.subtype Subtype.val_injective
      (LinearMap.ker φ)).symm.finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  obtain ⟨v, hvD, hvi⟩ := hv
  have hrange_ne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    have hmem : φ ⟨v, hvD⟩ ∈ LinearMap.range φ := LinearMap.mem_range_self φ ⟨v, hvD⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hvi hmem
  have hrange_pos : 0 < Module.finrank F (LinearMap.range φ) :=
    Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hrange_ne)
  omega

/-- Combined finiteness and `1`-dimensional affine-subspace list-size bound. -/
private lemma finite_and_natCard_dimOne_affine_inter_listDecodingBall_le
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ) (hΔ : ∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ → Δ ≤ fractionalHammingDist h₁ h₂)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    (hHdim : Module.finrank F H.direction = 1)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    ((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)).Finite ∧
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) ≤ k := by
  classical
  by_cases hΔ0 : Δ ≤ 0
  · obtain ⟨hfin, h0⟩ := empty_and_natCard_of_nonpos C Δ hΔ0 H g k
    exact ⟨hfin, h0 ▸ Nat.zero_le k⟩
  · push Not at hΔ0
    have hdir_ne : H.direction ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hHdim
      omega
    have hH_nontriv : (H : Set (Fin n → Fin m → F)).Nontrivial :=
      Set.not_subsingleton_iff.mp (AffineSubspace.direction_eq_bot_iff.not.mp hdir_ne)
    obtain ⟨f₀, hf₀, _, _, _⟩ := hH_nontriv
    obtain ⟨f₁, hf₁_mem, hf₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ f₁ i ≠ 0
    have hf₀₁ : f₀ + f₁ ∈ H :=
      add_comm f₀ f₁ ▸ AffineSubspace.vadd_mem_of_mem_direction hf₁_mem hf₀
    have hdist_f₁ : Δ ≤ fractionalHammingDist (f₀ + f₁) f₀ :=
      hΔ (f₀ + f₁) (hHC hf₀₁) f₀ (hHC hf₀) (add_ne_left.mpr hf₁_ne)
    have hS_ge : Δ * n ≤ S.card := by
      rw [fractionalHammingDist_def, Fintype.card_fin] at hdist_f₁
      have hham_eq : hammingDist (f₀ + f₁) f₀ = S.card := by
        simp only [hammingDist, S, Pi.add_apply, add_ne_left]
      rw [hham_eq] at hdist_f₁
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      exact (le_div_iff₀ hn_pos).mp hdist_f₁
    have hS_pos : (0 : ℝ) < S.card := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have hprod : (0 : ℝ) < Δ * n := mul_pos hΔ0 hn_pos
      linarith
    let η : ℝ := (k : ℝ) / (k + 1) * Δ
    let L : Set (Fin n → Fin m → F) :=
      (H : Set (Fin n → Fin m → F)) ∩ listDecodingBall (C : Set (Fin n → Fin m → F)) g η
    let agree : (Fin n → Fin m → F) → Finset (Fin n) := fun h ↦ S.filter fun i ↦ h i = g i
    have hagree_ne : ∀ h ∈ L, (agree h).Nonempty := by
      intro h hh
      rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
      have hlt := card_div_lt_card_filter_agree Δ g h k S hS_ge hh.2.2
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact lt_of_le_of_lt (div_nonneg hS_pos.le hk1_pos.le) hlt
    have hdisj : L.PairwiseDisjoint agree := by
      intro h₁ hh₁ h₂ hh₂ hne
      have hsub_dir : h₁ - h₂ ∈ H.direction := AffineSubspace.vsub_mem_direction hh₁.1 hh₂.1
      have hspan : Submodule.span F ({f₁} : Set (Fin n → Fin m → F)) = H.direction := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₁_mem)) ?_
        rw [finrank_span_singleton hf₁_ne, hHdim]
      rw [← hspan, Submodule.mem_span_singleton] at hsub_dir
      obtain ⟨α, hα⟩ := hsub_dir
      have hα0 : α ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hα
        exact hne (sub_eq_zero.mp hα.symm)
      change Disjoint (agree h₁) (agree h₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [agree, Finset.mem_filter, S, Finset.mem_univ, true_and] at hi₁ hi₂
      have hcoord : (α • f₁) i = 0 := by
        rw [hα, Pi.sub_apply, hi₁.2, hi₂.2, sub_self]
      rw [Pi.smul_apply, smul_eq_zero] at hcoord
      exact hi₁.1 (hcoord.resolve_left hα0)
    have hL_fin : L.Finite := by
      let φ : ↥L → ↥S.powerset := fun h ↦
        ⟨agree h.1, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      have hφ_inj : Function.Injective φ := by
        rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ heq
        by_contra hne
        have hne_val : h₁ ≠ h₂ := fun h ↦ hne (Subtype.ext h)
        have hdj : Disjoint (agree h₁) (agree h₂) := hdisj hh₁ hh₂ hne_val
        have heq_set : agree h₁ = agree h₂ := Subtype.ext_iff.mp heq
        rw [heq_set, Finset.disjoint_self_iff_empty] at hdj
        exact (hagree_ne h₂ hh₂).ne_empty hdj
      exact Finite.of_injective φ hφ_inj
    refine ⟨hL_fin, ?_⟩
    let Lfin : Finset (Fin n → Fin m → F) := hL_fin.toFinset
    have hLfin_eq : Nat.card ↥L = Lfin.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card L hL_fin]
    rw [hLfin_eq]
    by_cases hL_empty : ¬ Lfin.Nonempty
    · rw [Finset.not_nonempty_iff_eq_empty.mp hL_empty, Finset.card_empty]
      exact Nat.zero_le k
    · push Not at hL_empty
      have hdisj_fin : Set.PairwiseDisjoint (Lfin : Set (Fin n → Fin m → F)) agree := by
        intro h₁ hh₁ h₂ hh₂ hne
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hh₁ hh₂
        exact hdisj hh₁ hh₂ hne
      have hsum_le : ∑ h ∈ Lfin, (agree h).card ≤ S.card := by
        rw [← Finset.card_biUnion hdisj_fin]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun h _ ↦ Finset.filter_subset _ _)
      have hterm_lt : ∀ h ∈ Lfin, (S.card : ℝ) / (k + 1) < ((agree h).card : ℝ) := by
        intro h hh
        rw [Set.Finite.mem_toFinset] at hh
        exact card_div_lt_card_filter_agree Δ g h k S hS_ge hh.2.2
      have hsum_lt : (Lfin.card : ℝ) * ((S.card : ℝ) / (k + 1)) < (S.card : ℝ) := by
        calc (Lfin.card : ℝ) * ((S.card : ℝ) / (k + 1))
            = ∑ _h ∈ Lfin, ((S.card : ℝ) / (k + 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ h ∈ Lfin, ((agree h).card : ℝ) :=
                Finset.sum_lt_sum_of_nonempty hL_empty hterm_lt
          _ ≤ (S.card : ℝ) := by exact_mod_cast hsum_le
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv_pos : (0 : ℝ) < (S.card : ℝ) / (k + 1) := div_pos hS_pos hk1_pos
      have hrhs_eq : (S.card : ℝ) = ((k : ℝ) + 1) * ((S.card : ℝ) / (k + 1)) := by
        field_simp
      have hcard_lt : (Lfin.card : ℝ) < (k : ℝ) + 1 :=
        lt_of_mul_lt_mul_right (hsum_lt.trans_eq hrhs_eq) hdiv_pos.le
      have hcard_nat : Lfin.card < k + 1 := by exact_mod_cast hcard_lt
      omega

/-- **1-dimensional affine-subspace list-size bound**:
Let `C` be a linear code of block length `n` over `F ^ m` whose distinct codewords have fractional
Hamming distance at least `Δ`, and let `H ⊆ C` be a `1`-dimensional affine subspace. Then for any
received word `g` and integer `k ≥ 1`, `H` contains at most `k` codewords at fractional Hamming
distance strictly less than `(k : ℝ) / (k + 1) * Δ` from `g`. -/
theorem dimOne_affine_inter_listDecodingBall_le
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ) (hΔ : ∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ → Δ ≤ fractionalHammingDist h₁ h₂)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    (hHdim : Module.finrank F H.direction = 1)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) ≤ k :=
  (finite_and_natCard_dimOne_affine_inter_listDecodingBall_le C Δ hΔ H hHC hHdim g hk).2

/-- Combined finiteness and `d`-dimensional affine-subspace list-size bound. -/
private lemma finite_and_natCard_dim_affine_inter_listDecodingBall_le
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ) (hΔ : ∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ → Δ ≤ fractionalHammingDist h₁ h₂)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    {d : ℕ} (hd : 1 ≤ d) (hHdim : Module.finrank F H.direction = d)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    ((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)).Finite ∧
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) ≤
      k * (k + 1) ^ (d - 1) := by
  classical
  induction d using Nat.strong_induction_on generalizing H with
  | ind d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simpa using finite_and_natCard_dimOne_affine_inter_listDecodingBall_le
        C Δ hΔ H hHC hHdim g hk
    · by_cases hΔ0 : Δ ≤ 0
      · obtain ⟨hfin, h0⟩ := empty_and_natCard_of_nonpos C Δ hΔ0 H g k
        exact ⟨hfin, h0 ▸ Nat.zero_le _⟩
      · push Not at hΔ0
        have hHdir_fin : FiniteDimensional F H.direction :=
          Module.finite_of_finrank_pos (hHdim ▸ by omega)
        have hdir_ne : H.direction ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hHdim
          omega
        have hH_nontriv : (H : Set (Fin n → Fin m → F)).Nontrivial :=
          Set.not_subsingleton_iff.mp (AffineSubspace.direction_eq_bot_iff.not.mp hdir_ne)
        obtain ⟨f₀, hf₀, _, _, _⟩ := hH_nontriv
        obtain ⟨f₁, hf₁_mem, hf₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
        let S : Finset (Fin n) := Finset.univ.filter fun i ↦ ∃ v ∈ H.direction, v i ≠ 0
        have hf₀₁ : f₀ + f₁ ∈ H :=
          add_comm f₀ f₁ ▸ AffineSubspace.vadd_mem_of_mem_direction hf₁_mem hf₀
        have hdist_f₁ : Δ ≤ fractionalHammingDist (f₀ + f₁) f₀ :=
          hΔ (f₀ + f₁) (hHC hf₀₁) f₀ (hHC hf₀) (add_ne_left.mpr hf₁_ne)
        have hS_ge : Δ * n ≤ S.card := by
          rw [fractionalHammingDist_def, Fintype.card_fin] at hdist_f₁
          have hsub : Finset.univ.filter (fun i : Fin n ↦ (f₀ + f₁) i ≠ f₀ i) ⊆ S := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
              add_ne_left] at hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, f₁, hf₁_mem, hi⟩
          have hham_le : (hammingDist (f₀ + f₁) f₀ : ℝ) ≤ S.card :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
          exact (le_div_iff₀ hn_pos).mp (hdist_f₁.trans (div_le_div_of_nonneg_right hham_le
            (Nat.cast_nonneg _)))
        have hS_pos : (0 : ℝ) < S.card := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
          have hprod : (0 : ℝ) < Δ * n := mul_pos hΔ0 hn_pos
          linarith
        let η : ℝ := (k : ℝ) / (k + 1) * Δ
        let L : Set (Fin n → Fin m → F) :=
          (H : Set (Fin n → Fin m → F)) ∩ listDecodingBall (C : Set (Fin n → Fin m → F)) g η
        let LiSet : Fin n → Set (Fin n → Fin m → F) := fun i ↦ {h ∈ L | h i = g i}
        have hslice_all : ∀ i ∈ S, (LiSet i).Finite ∧
            Nat.card ↥(LiSet i) ≤ k * (k + 1) ^ (d - 2) := by
          intro i hi
          by_cases hLi : ¬ (LiSet i).Nonempty
          · rw [Set.not_nonempty_iff_eq_empty] at hLi
            rw [hLi]
            exact ⟨Set.finite_empty, by simp⟩
          · push Not at hLi
            obtain ⟨p, hpL, hpi⟩ := hLi
            have hpH : p ∈ H := hpL.1
            let Hi : AffineSubspace F (Fin n → Fin m → F) :=
              AffineSubspace.mk' p (H.direction ⊓ LinearMap.ker (LinearMap.proj i))
            have hHi_mem : ∀ q, q ∈ Hi ↔ q ∈ H ∧ q i = g i := by
              intro q
              rw [AffineSubspace.mem_mk', Submodule.mem_inf, LinearMap.mem_ker,
                LinearMap.proj_apply, vsub_eq_sub, Pi.sub_apply, sub_eq_zero, hpi]
              refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun hqH ↦
                AffineSubspace.vsub_mem_direction hqH hpH⟩
              simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction h hpH
            have hHiC : (Hi : Set (Fin n → Fin m → F)) ⊆ C :=
              fun q hq ↦ hHC ((hHi_mem q).mp hq).1
            have hLi_set : LiSet i = (Hi : Set (Fin n → Fin m → F)) ∩
                listDecodingBall (C : Set (Fin n → Fin m → F)) g η := by
              ext q
              simp only [LiSet, L, Set.mem_inter_iff, SetLike.mem_coe,
                mem_listDecodingBall, hHi_mem]
              exact ⟨fun ⟨⟨hqH, hqC, hlt⟩, hqi⟩ ↦ ⟨⟨hqH, hqi⟩, hqC, hlt⟩,
                fun ⟨⟨hqH, hqi⟩, hqC, hlt⟩ ↦ ⟨⟨hqH, hqC, hlt⟩, hqi⟩⟩
            have hHi_dir_le : Module.finrank F Hi.direction ≤ d - 1 := by
              rw [AffineSubspace.direction_mk', ← hHdim]
              exact finrank_inf_ker_proj_le H.direction i (Finset.mem_filter.mp hi).2
            rw [hLi_set]
            by_cases hdim0 : Module.finrank F Hi.direction = 0
            · have hHi_fin : FiniteDimensional F Hi.direction := by
                rw [AffineSubspace.direction_mk']
                exact Submodule.finiteDimensional_of_le inf_le_left
              have hHi_bot : Hi.direction = ⊥ := Submodule.finrank_eq_zero.mp hdim0
              have hHi_sub : (Hi : Set (Fin n → Fin m → F)).Subsingleton :=
                AffineSubspace.direction_eq_bot_iff.mp hHi_bot
              have hInt_sub : ((Hi : Set (Fin n → Fin m → F)) ∩
                  listDecodingBall (C : Set (Fin n → Fin m → F)) g η).Subsingleton :=
                Set.Subsingleton.anti hHi_sub Set.inter_subset_left
              let _ : Finite ↥((Hi : Set (Fin n → Fin m → F)) ∩
                  listDecodingBall (C : Set (Fin n → Fin m → F)) g η) :=
                hInt_sub.finite.to_subtype
              have hcard_le1 : Nat.card ↥((Hi : Set (Fin n → Fin m → F)) ∩
                  listDecodingBall (C : Set (Fin n → Fin m → F)) g η) ≤ 1 :=
                Finite.card_le_one_iff_subsingleton.mpr hInt_sub.coe_sort
              have h1_le : 1 ≤ k * (k + 1) ^ (d - 2) := by
                have hpow : 1 ≤ (k + 1) ^ (d - 2) := Nat.one_le_pow _ _ (by omega)
                nlinarith
              exact ⟨hInt_sub.finite, hcard_le1.trans h1_le⟩
            · have hdim_pos : 1 ≤ Module.finrank F Hi.direction := by omega
              obtain ⟨hfin_i, hcard_i⟩ :=
                ih (Module.finrank F Hi.direction) (by omega) Hi hHiC hdim_pos rfl
              have hpow_le : (k + 1) ^ (Module.finrank F Hi.direction - 1) ≤
                  (k + 1) ^ (d - 2) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              exact ⟨hfin_i, hcard_i.trans (Nat.mul_le_mul_left k hpow_le)⟩
        let agree : (Fin n → Fin m → F) → Finset (Fin n) := fun h ↦ S.filter fun i ↦ h i = g i
        have hL_sub : L ⊆ ⋃ i ∈ S, LiSet i := by
          intro h hh
          have hlt := card_div_lt_card_filter_agree Δ g h k S hS_ge hh.2.2
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hcard_pos : 0 < (agree h).card := by
            rw [← Nat.cast_pos (α := ℝ)]
            exact lt_of_le_of_lt (div_nonneg hS_pos.le hk1_pos.le) hlt
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
          rw [Finset.mem_filter] at hi
          exact Set.mem_biUnion hi.1 ⟨hh, hi.2⟩
        have hL_fin : L.Finite :=
          (S.finite_toSet.biUnion fun i hi ↦ (hslice_all i hi).1).subset hL_sub
        refine ⟨hL_fin, ?_⟩
        let Lfin : Finset (Fin n → Fin m → F) := hL_fin.toFinset
        have hLfin_eq : Nat.card ↥L = Lfin.card := by
          rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card L hL_fin]
        rw [hLfin_eq]
        by_cases hL_empty : ¬ Lfin.Nonempty
        · rw [Finset.not_nonempty_iff_eq_empty.mp hL_empty, Finset.card_empty]
          exact Nat.zero_le _
        · push Not at hL_empty
          have hslice : ∀ i ∈ S, (Lfin.filter fun h ↦ h i = g i).card ≤
              k * (k + 1) ^ (d - 2) := by
            intro i hi
            have hLi_fin := (hslice_all i hi).1
            have hLi_card := (hslice_all i hi).2
            have hfilt_eq : (Lfin.filter fun h ↦ h i = g i) = hLi_fin.toFinset := by
              ext h
              simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Lfin, LiSet,
                Set.mem_sep_iff]
            rw [hfilt_eq, ← Set.ncard_eq_toFinset_card (LiSet i) hLi_fin,
              ← Nat.card_coe_set_eq]
            exact hLi_card
          have hdouble : ∑ h ∈ Lfin, (agree h).card =
              ∑ i ∈ S, (Lfin.filter fun h ↦ h i = g i).card := by
            simp only [agree, Finset.card_filter]
            exact Finset.sum_comm
          have hsum_le : ∑ h ∈ Lfin, (agree h).card ≤ S.card * (k * (k + 1) ^ (d - 2)) := by
            rw [hdouble]
            calc ∑ i ∈ S, (Lfin.filter fun h ↦ h i = g i).card
                ≤ ∑ _i ∈ S, k * (k + 1) ^ (d - 2) := Finset.sum_le_sum hslice
              _ = S.card * (k * (k + 1) ^ (d - 2)) := by rw [Finset.sum_const, smul_eq_mul]
          have hterm_lt : ∀ h ∈ Lfin, (S.card : ℝ) / (k + 1) < ((agree h).card : ℝ) := by
            intro h hh
            rw [Set.Finite.mem_toFinset] at hh
            exact card_div_lt_card_filter_agree Δ g h k S hS_ge hh.2.2
          have hsum_lt : (Lfin.card : ℝ) * ((S.card : ℝ) / (k + 1)) <
              (S.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) ^ (d - 2)) := by
            calc (Lfin.card : ℝ) * ((S.card : ℝ) / (k + 1))
                = ∑ _h ∈ Lfin, ((S.card : ℝ) / (k + 1)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ < ∑ h ∈ Lfin, ((agree h).card : ℝ) :=
                    Finset.sum_lt_sum_of_nonempty hL_empty hterm_lt
              _ ≤ (S.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) ^ (d - 2)) := by
                    exact_mod_cast hsum_le
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hdiv_pos : (0 : ℝ) < (S.card : ℝ) / (k + 1) := div_pos hS_pos hk1_pos
          have hd_sub : d - 1 = (d - 2) + 1 := by omega
          have hrhs_eq : (S.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) ^ (d - 2)) =
              ((k : ℝ) * ((k : ℝ) + 1) ^ (d - 1)) * ((S.card : ℝ) / (k + 1)) := by
            rw [hd_sub, pow_succ]
            field_simp [hk1_pos.ne']
          rw [hrhs_eq] at hsum_lt
          have hcard_lt : (Lfin.card : ℝ) < (k : ℝ) * ((k : ℝ) + 1) ^ (d - 1) :=
            lt_of_mul_lt_mul_right hsum_lt hdiv_pos.le
          have hcard_nat : Lfin.card < k * (k + 1) ^ (d - 1) := by exact_mod_cast hcard_lt
          omega

/-- **General `d`-dimensional affine-subspace list-size bound**:
Let `C` be a linear code of block length `n` over `F ^ m` whose distinct codewords have fractional
Hamming distance at least `Δ`, and let `H ⊆ C` be a `d`-dimensional affine subspace with `d ≥ 1`.
Then for any received word `g` and integer `k ≥ 1`, `H` contains at most `k * (k + 1) ^ (d - 1)`
codewords at fractional Hamming distance strictly less than `(k : ℝ) / (k + 1) * Δ` from `g`. -/
theorem dim_affine_inter_listDecodingBall_le
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ) (hΔ : ∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ → Δ ≤ fractionalHammingDist h₁ h₂)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    {d : ℕ} (hd : 1 ≤ d) (hHdim : Module.finrank F H.direction = d)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) ≤
      k * (k + 1) ^ (d - 1) :=
  (finite_and_natCard_dim_affine_inter_listDecodingBall_le C Δ hΔ H hHC hd hHdim g hk).2

/-- Internal `0`-dimensional helper: a `0`-dimensional affine subspace (empty or a singleton)
intersects any set in at most `1` element (and hence at most `k` for `k ≥ 1`). -/
private lemma dimZero_affine_inter_listDecodingBall_le
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ}
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHdim : Module.finrank F H.direction = 0)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) ≤ k := by
  have hbot : H.direction = ⊥ := Submodule.finrank_eq_zero.mp hHdim
  have hH_sub : (H : Set (Fin n → Fin m → F)).Subsingleton :=
    AffineSubspace.direction_eq_bot_iff.mp hbot
  have hsub : ((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)).Subsingleton :=
    Set.Subsingleton.anti hH_sub Set.inter_subset_left
  let _ : Finite ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) :=
    hsub.finite.to_subtype
  exact (Finite.card_le_one_iff_subsingleton.mpr hsub.coe_sort).trans hk

/-- **General affine-subspace list-size bound for direction dimension `≤ d`**:
for `1 ≤ d` and `1 ≤ k`, any affine subspace `H ⊆ C` with `Module.finrank F H.direction ≤ d`
intersects `listDecodingBall C g ((k : ℝ) / (k + 1) * Δ)` in at most `k * (k + 1) ^ (d - 1)`
codewords. -/
theorem dim_affine_inter_listDecodingBall_le_of_finrank_le
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ) (hΔ : ∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ → Δ ≤ fractionalHammingDist h₁ h₂)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    {d : ℕ} (hd : 1 ≤ d) (hHdim : Module.finrank F H.direction ≤ d)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)) ≤
      k * (k + 1) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos (Module.finrank F H.direction) with h0 | hpos
  · have hle_k := dimZero_affine_inter_listDecodingBall_le C Δ H h0 g hk
    have hpow : 1 ≤ (k + 1) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    exact hle_k.trans (Nat.le_mul_of_pos_right k hpow)
  · have hle := dim_affine_inter_listDecodingBall_le C Δ hΔ H hHC hpos rfl g hk
    have hpow : (k + 1) ^ (Module.finrank F H.direction - 1) ≤ (k + 1) ^ (d - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact hle.trans (Nat.mul_le_mul_left k hpow)

/-- Finiteness of the intersection `(H : Set _) ∩ listDecodingBall (C : Set _) g (k / (k + 1) * Δ)`
over an arbitrary (possibly infinite) field `F` when distinct codewords of `C` have fractional
distance at least `Δ` and `k ≥ 1`. -/
theorem finite_dim_affine_inter_listDecodingBall_all
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (Δ : ℝ) (hΔ : ∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ → Δ ≤ fractionalHammingDist h₁ h₂)
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    (d : ℕ) (hHdim : Module.finrank F H.direction = d)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    ((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g ((k : ℝ) / (k + 1) * Δ)).Finite := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hH_sub : (H : Set (Fin n → Fin m → F)).Subsingleton :=
      AffineSubspace.direction_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp hHdim)
    exact (Set.Subsingleton.anti hH_sub Set.inter_subset_left).finite
  · exact (finite_and_natCard_dim_affine_inter_listDecodingBall_le C Δ hΔ H hHC hd hHdim g hk).1

/-- **1-dimensional affine-subspace list-size bound (fractional minimum distance form)**:
Instantiates `dimOne_affine_inter_listDecodingBall_le` with `Δ = codeFractionalDist (C : Set _)`. -/
theorem dimOne_affine_inter_listDecodingBall_le_codeFractionalDist
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    (hHdim : Module.finrank F H.direction = 1)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g
        ((k : ℝ) / (k + 1) * codeFractionalDist (C : Set (Fin n → Fin m → F)))) ≤ k :=
  dimOne_affine_inter_listDecodingBall_le C (codeFractionalDist (C : Set (Fin n → Fin m → F)))
    (fun _ hh₁ _ hh₂ hne ↦ codeFractionalDist_le_fractionalHammingDist hh₁ hh₂ hne)
    H hHC hHdim g hk

/-- **General `d`-dimensional affine-subspace list-size bound (fractional minimum distance form)**:
Instantiates `dim_affine_inter_listDecodingBall_le` with `Δ = codeFractionalDist (C : Set _)`. -/
theorem dim_affine_inter_listDecodingBall_le_codeFractionalDist
    {F : Type*} [Field F] [DecidableEq F]
    {n m : ℕ} [NeZero n]
    (C : Submodule F (Fin n → Fin m → F))
    (H : AffineSubspace F (Fin n → Fin m → F))
    (hHC : (H : Set (Fin n → Fin m → F)) ⊆ C)
    {d : ℕ} (hd : 1 ≤ d) (hHdim : Module.finrank F H.direction = d)
    (g : Fin n → Fin m → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → Fin m → F)) ∩
      listDecodingBall (C : Set (Fin n → Fin m → F)) g
        ((k : ℝ) / (k + 1) * codeFractionalDist (C : Set (Fin n → Fin m → F)))) ≤
      k * (k + 1) ^ (d - 1) :=
  dim_affine_inter_listDecodingBall_le C (codeFractionalDist (C : Set (Fin n → Fin m → F)))
    (fun _ hh₁ _ hh₂ hne ↦ codeFractionalDist_le_fractionalHammingDist hh₁ hh₂ hne)
    H hHC hd hHdim g hk

/-- Canonical `F`-linear equivalence `(Fin n → F) ≃ₗ[F] (Fin n → 1 → F)` viewing scalar
words as length-`1` block words. -/
private def wordToFinOneEquiv (F : Type*) (n : ℕ) [Semiring F] :
    (Fin n → F) ≃ₗ[F] (Fin n → Fin 1 → F) where
  toFun x i _ := x i
  invFun y i := y i 0
  left_inv x := by ext i; rfl
  right_inv y := by ext i j; fin_cases j; rfl
  map_add' x y := by ext i j; rfl
  map_smul' c x := by ext i j; rfl

private lemma fractionalHammingDist_wordToFinOneEquiv
    {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ} (x y : Fin n → F) :
    fractionalHammingDist (wordToFinOneEquiv F n x) (wordToFinOneEquiv F n y) =
      fractionalHammingDist x y := by
  rw [fractionalHammingDist_def, fractionalHammingDist_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
      wordToFinOneEquiv F n x i ≠ wordToFinOneEquiv F n y i) =
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_iff_not]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  have hham : hammingDist (wordToFinOneEquiv F n x) (wordToFinOneEquiv F n y) =
      hammingDist x y := congrArg Finset.card hfilt
  rw [hham]

/-- **Affine-subspace list-size bound for linear codes over `F`**:
Let `C : TauCeti.LinearCode F (Fin n)` be a linear code of block length `n` over `F` whose
distinct codewords have fractional Hamming distance at least `Δ`, and let `H ⊆ C` be a
`d`-dimensional affine subspace (`d ≥ 1`). Then for any `g : Fin n → F` and integer `k ≥ 1`,
`H` contains at most `k * (k + 1) ^ (d - 1)` codewords in
`listDecodingBall C g (k / (k + 1) * Δ)`. -/
theorem linearCode_dim_affine_inter_listDecodingBall_le
    {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n]
    (C : TauCeti.LinearCode F (Fin n))
    (Δ : ℝ) (hΔ : ∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ → Δ ≤ fractionalHammingDist h₁ h₂)
    (H : AffineSubspace F (Fin n → F))
    (hHC : (H : Set (Fin n → F)) ⊆ C)
    {d : ℕ} (hd : 1 ≤ d) (hHdim : Module.finrank F H.direction = d)
    (g : Fin n → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → F)) ∩
      listDecodingBall (C : Set (Fin n → F)) g ((k : ℝ) / (k + 1) * Δ)) ≤
      k * (k + 1) ^ (d - 1) := by
  let e := wordToFinOneEquiv F n
  let C' : Submodule F (Fin n → Fin 1 → F) := C.map e.toLinearMap
  let H' : AffineSubspace F (Fin n → Fin 1 → F) := H.map e.toAffineMap
  have hΔ' : ∀ y₁ ∈ C', ∀ y₂ ∈ C', y₁ ≠ y₂ → Δ ≤ fractionalHammingDist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Submodule.mem_map_equiv] at hy₁ hy₂
    have hne' : e.symm y₁ ≠ e.symm y₂ := fun h ↦ hne (e.symm.injective h)
    have hdist := hΔ (e.symm y₁) hy₁ (e.symm y₂) hy₂ hne'
    have heq : fractionalHammingDist y₁ y₂ = fractionalHammingDist (e.symm y₁) (e.symm y₂) := by
      calc fractionalHammingDist y₁ y₂
          = fractionalHammingDist (e (e.symm y₁)) (e (e.symm y₂)) := by simp
        _ = fractionalHammingDist (e.symm y₁) (e.symm y₂) :=
            fractionalHammingDist_wordToFinOneEquiv (e.symm y₁) (e.symm y₂)
    rwa [heq]
  have hHC' : (H' : Set (Fin n → Fin 1 → F)) ⊆ C' := by
    rintro y ⟨x, hx, rfl⟩
    exact Submodule.mem_map_of_mem (hHC hx)
  have hH'dim : Module.finrank F H'.direction = d := by
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear]
    rw [(Submodule.equivMapOfInjective e.toLinearMap e.injective H.direction).symm.finrank_eq]
    exact hHdim
  let η : ℝ := (k : ℝ) / (k + 1) * Δ
  have hequiv : ↥((H : Set (Fin n → F)) ∩ listDecodingBall (C : Set (Fin n → F)) g η) ≃
      ↥((H' : Set (Fin n → Fin 1 → F)) ∩
        listDecodingBall (C' : Set (Fin n → Fin 1 → F)) (e g) η) :=
    { toFun := fun ⟨x, hxH, hxC, hxlt⟩ ↦
        ⟨e x, AffineSubspace.mem_map_of_mem _ hxH, Submodule.mem_map_of_mem hxC, by
          rw [fractionalHammingDist_wordToFinOneEquiv]
          exact hxlt⟩
      invFun := fun ⟨y, hyH', hyC', hylt⟩ ↦
        ⟨e.symm y,
          by
            obtain ⟨x, hxH, rfl⟩ := hyH'
            simpa using hxH,
          by
            rw [SetLike.mem_coe, Submodule.mem_map_equiv] at hyC'
            exact hyC',
          by
            have heq : fractionalHammingDist g (e.symm y) = fractionalHammingDist (e g) y := by
              calc fractionalHammingDist g (e.symm y)
                  = fractionalHammingDist (e g) (e (e.symm y)) :=
                      (fractionalHammingDist_wordToFinOneEquiv g (e.symm y)).symm
                _ = fractionalHammingDist (e g) y := by simp
            rwa [heq]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  rw [Nat.card_congr hequiv]
  exact dim_affine_inter_listDecodingBall_le C' Δ hΔ' H' hHC' hd hH'dim (e g) hk

/-- **Affine-subspace list-size bound for linear codes over `F` (fractional minimum distance)**:
Instantiates `linearCode_dim_affine_inter_listDecodingBall_le` with
`Δ = codeFractionalDist (C : Set _)`. -/
theorem linearCode_dim_affine_inter_listDecodingBall_le_codeFractionalDist
    {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n]
    (C : TauCeti.LinearCode F (Fin n))
    (H : AffineSubspace F (Fin n → F))
    (hHC : (H : Set (Fin n → F)) ⊆ C)
    {d : ℕ} (hd : 1 ≤ d) (hHdim : Module.finrank F H.direction = d)
    (g : Fin n → F) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥((H : Set (Fin n → F)) ∩
      listDecodingBall (C : Set (Fin n → F)) g
        ((k : ℝ) / (k + 1) * codeFractionalDist (C : Set (Fin n → F)))) ≤
      k * (k + 1) ^ (d - 1) :=
  linearCode_dim_affine_inter_listDecodingBall_le C (codeFractionalDist (C : Set (Fin n → F)))
    (fun _ hh₁ _ hh₂ hne ↦ codeFractionalDist_le_fractionalHammingDist hh₁ hh₂ hne)
    H hHC hd hHdim g hk

end AffineIntersection

/-! ### 3. Concrete non-vacuity witness on a `[5, 2, 4]_7` Reed–Solomon code -/

section ConcreteWitness

/-- Local primality fact for `7`, used to synthesize `Field (ZMod 7)` in the concrete witnesses
below without leaking a global instance. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma injective_zmod_seven_fin_five :
    Function.Injective (fun i : Fin 5 ↦ (i : ZMod 7)) := by
  decide

/-- The `[5, 2, 4]_7` Reed–Solomon code over `ZMod 7` has fractional minimum distance `4 / 5`. -/
theorem reedSolomon_zmod_seven_codeFractionalDist :
    let α : Fin 5 → ZMod 7 := fun i ↦ (i : ZMod 7)
    codeFractionalDist (TauCeti.reedSolomonCode α 2 : Set (Fin 5 → ZMod 7)) = (4 : ℝ) / 5 := by
  intro α
  rw [codeFractionalDist_def,
    TauCeti.hammingMinDist_reedSolomonCode injective_zmod_seven_fin_five (by omega) (by simp)]
  norm_num

/-- The `[5, 2, 4]_7` Reed–Solomon code over `ZMod 7` has rate `2 / 5`. -/
theorem reedSolomon_zmod_seven_codeRate :
    let α : Fin 5 → ZMod 7 := fun i ↦ (i : ZMod 7)
    codeRate (TauCeti.reedSolomonCode α 2 : Set (Fin 5 → ZMod 7)) = (2 : ℝ) / 5 := by
  intro α
  rw [codeRate_def, ZMod.card, Fintype.card_fin]
  have heq : Nat.card (TauCeti.reedSolomonCode α 2 : Set (Fin 5 → ZMod 7)) = (7 : ℕ) ^ 2 := by
    have hcard_sub : Nat.card ↥(TauCeti.reedSolomonCode α 2 : Set (Fin 5 → ZMod 7)) =
        Nat.card (TauCeti.reedSolomonCode α 2) := (rfl)
    rw [hcard_sub, TauCeti.reedSolomonCode_def,
      ← Nat.card_congr (TauCeti.grsEncodingEquiv injective_zmod_seven_fin_five 1 (by simp)).toEquiv,
      Nat.card_congr (Polynomial.degreeLTEquiv (ZMod 7) 2).toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin]
  rw [heq]
  have hlog : Real.logb (7 : ℕ) (((7 : ℕ) ^ 2 : ℕ) : ℝ) = 2 := by
    have hpow : (((7 : ℕ) ^ 2 : ℕ) : ℝ) = (7 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hpow, Nat.cast_ofNat, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog]
  norm_num

/-- Non-vacuity witness for `d = 1`, `k = 2`: on the `[5, 2, 4]_7` Reed–Solomon code over `ZMod 7`,
a proper `1`-dimensional affine line `H₁` intersects the open list-decoding ball of radius
`(2 / 3) * (4 / 5)` around `g = ![1, 2, 3, 0, 0]` in a nonempty set of cardinality at most `2`. -/
theorem reedSolomon_zmod_seven_dimOne_affine_inter_witness :
    let α : Fin 5 → ZMod 7 := fun i ↦ (i : ZMod 7)
    let C := TauCeti.reedSolomonCode α 2
    let p₀ : Fin 5 → ZMod 7 := fun _ ↦ 1
    let v₁ : Fin 5 → ZMod 7 := fun i ↦ (i : ZMod 7)
    let H₁ : AffineSubspace (ZMod 7) (Fin 5 → ZMod 7) :=
      AffineSubspace.mk' p₀ (Submodule.span (ZMod 7) {v₁})
    let g : Fin 5 → ZMod 7 := ![1, 2, 3, 0, 0]
    let L := (H₁ : Set (Fin 5 → ZMod 7)) ∩
      listDecodingBall (C : Set (Fin 5 → ZMod 7)) g
        ((2 : ℝ) / (2 + 1) * codeFractionalDist (C : Set (Fin 5 → ZMod 7)))
    1 ≤ Nat.card ↥L ∧ Nat.card ↥L ≤ 2 := by
  intro α C p₀ v₁ H₁ g L
  have hp₀ : p₀ ∈ C := by
    rw [TauCeti.mem_reedSolomonCode]
    refine ⟨Polynomial.C 1, ?_, fun i ↦ by simp [p₀]⟩
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hv₁ : v₁ ∈ C := by
    rw [TauCeti.mem_reedSolomonCode]
    refine ⟨Polynomial.X, ?_, fun i ↦ by simp [v₁, α]⟩
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]
    decide
  have hv₁_ne : v₁ ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    revert h1
    decide
  have hH₁C : (H₁ : Set (Fin 5 → ZMod 7)) ⊆ C := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub] at hx
    obtain ⟨c, hc⟩ := hx
    have hx_eq : x = c • v₁ + p₀ := eq_add_of_sub_eq hc.symm
    rw [hx_eq]
    exact C.add_mem (C.smul_mem c hv₁) hp₀
  have hH₁dim : Module.finrank (ZMod 7) H₁.direction = 1 := by
    rw [AffineSubspace.direction_mk', finrank_span_singleton hv₁_ne]
  have hub : Nat.card ↥L ≤ 2 := by
    simpa [L] using linearCode_dim_affine_inter_listDecodingBall_le_codeFractionalDist
      C H₁ hH₁C (d := 1) (by omega) hH₁dim g (k := 2) (by omega)
  have hlb : 1 ≤ Nat.card ↥L := by
    let w : Fin 5 → ZMod 7 := v₁ +ᵥ p₀
    have hwH : w ∈ H₁ :=
      AffineSubspace.vadd_mem_mk' p₀ (Submodule.subset_span (Set.mem_singleton v₁))
    have hwC : w ∈ C := hH₁C hwH
    have hw_dist : fractionalHammingDist g w <
        (2 : ℝ) / (2 + 1) * codeFractionalDist (C : Set (Fin 5 → ZMod 7)) := by
      have hcd : codeFractionalDist (C : Set (Fin 5 → ZMod 7)) = (4 : ℝ) / 5 :=
        reedSolomon_zmod_seven_codeFractionalDist
      rw [hcd, fractionalHammingDist_def, Fintype.card_fin]
      have hham : hammingDist g w = 2 := by
        decide
      rw [hham]
      norm_num
    have hwL : w ∈ L := ⟨hwH, hwC, hw_dist⟩
    have hne : Nonempty ↥L := ⟨⟨w, hwL⟩⟩
    exact Nat.card_pos
  exact ⟨hlb, hub⟩

/-- Non-vacuity witness for `d = 2`, `k = 2`: on the `[5, 2, 4]_7` Reed–Solomon code over `ZMod 7`,
the `2`-dimensional affine subspace `H₂ = C.toAffineSubspace` intersects the open list-decoding ball
of radius `(2 / 3) * (4 / 5)` around `g = ![0, 0, 0, 1, 2]` in a nonempty set of cardinality at
most `6`. -/
theorem reedSolomon_zmod_seven_dimTwo_affine_inter_witness :
    let α : Fin 5 → ZMod 7 := fun i ↦ (i : ZMod 7)
    let C := TauCeti.reedSolomonCode α 2
    let H₂ : AffineSubspace (ZMod 7) (Fin 5 → ZMod 7) := C.toAffineSubspace
    let g : Fin 5 → ZMod 7 := ![0, 0, 0, 1, 2]
    let L := (H₂ : Set (Fin 5 → ZMod 7)) ∩
      listDecodingBall (C : Set (Fin 5 → ZMod 7)) g
        ((2 : ℝ) / (2 + 1) * codeFractionalDist (C : Set (Fin 5 → ZMod 7)))
    1 ≤ Nat.card ↥L ∧ Nat.card ↥L ≤ 6 := by
  intro α C H₂ g L
  have hH₂C : (H₂ : Set (Fin 5 → ZMod 7)) ⊆ C := Set.Subset.rfl
  have hH₂dim : Module.finrank (ZMod 7) H₂.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction,
      TauCeti.finrank_reedSolomonCode injective_zmod_seven_fin_five (by simp)]
  have hub : Nat.card ↥L ≤ 6 := by
    simpa [L] using linearCode_dim_affine_inter_listDecodingBall_le_codeFractionalDist
      C H₂ hH₂C (d := 2) (by omega) hH₂dim g (k := 2) (by omega)
  have hlb : 1 ≤ Nat.card ↥L := by
    have h0H : (0 : Fin 5 → ZMod 7) ∈ H₂ := C.zero_mem
    have h0C : (0 : Fin 5 → ZMod 7) ∈ C := C.zero_mem
    have h0_dist : fractionalHammingDist g (0 : Fin 5 → ZMod 7) <
        (2 : ℝ) / (2 + 1) * codeFractionalDist (C : Set (Fin 5 → ZMod 7)) := by
      have hcd : codeFractionalDist (C : Set (Fin 5 → ZMod 7)) = (4 : ℝ) / 5 :=
        reedSolomon_zmod_seven_codeFractionalDist
      rw [hcd, fractionalHammingDist_def, Fintype.card_fin]
      have hham : hammingDist g (0 : Fin 5 → ZMod 7) = 2 := by
        decide
      rw [hham]
      norm_num
    have h0L : (0 : Fin 5 → ZMod 7) ∈ L := ⟨h0H, h0C, h0_dist⟩
    have hne : Nonempty ↥L := ⟨⟨0, h0L⟩⟩
    exact Nat.card_pos
  exact ⟨hlb, hub⟩

end ConcreteWitness

end Papers.arxiv_2410_09031
