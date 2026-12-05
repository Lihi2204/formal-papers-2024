module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Flag
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2403_16319.Basic
public import Papers.arxiv_2403_16319.LowerBounds
public import Papers.arxiv_2403_16319.MatrixRankAndBasis

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Density Erasure List-Decodable Codes and Upper Bounds on `L(d)`

This module formalizes Section 1.3 (`L(d)` bounds and Theorem 1.3), Section 2.3 (the proof of
Theorem 1.3 via linear-basis weight codes and quotient subcube projections), and the Section 3
code-density bounds for `(4, 5, n)`, `(5, 8, n)`, and large-`d` erasure list-decodable codes from
Noga Alon, *Erasure codes and Turán hypercube problems* (`arXiv:2403.16319`), in Lean with standard
axioms:

1. **Elementary `L(d)` bounds and small values (`d ≤ 4`)**: `one_le_posDensityListBound`,
   `posDensityListBound_le_choose_half`, exact values `posDensityListBound_one` through
   `posDensityListBound_three`, `maxNonsingular_two_four_le`, and `maxNonsingular_four`.
2. **Probabilistic weight-`r` basis code and quotient subcube bound**: `basisCode`,
   `weightSliceCap`, and `exists_basisUnionCode_slice_bound`, proving the existence of a code `C`
   of size `> c * 2^n` whose intersection with any weight-`r` layer of a `d`-subcube has size at
   most `weightSliceCap (r - c.ones.card) d`.
3. **Theorem 1.3 and `L(1..5) = [1, 2, 3, 5, 8]`**: `posDensityListBound_le_maxNonsingular`,
   exact values `posDensityListBound_four`, `posDensityListBound_five`,
   `posDensityListBound_list_five`, upper bounds `posDensityListBound_six`,
   `posDensityListBound_seven`, and asymptotic upper bounds
   `posDensityListBound_eventually_le_add_mul_choose` and
   `exists_tendsto_zero_posDensityListBound_le`.
4. **Section 3 code-density bounds**: `(5, 8, n)` mod-6 and mod-4 constructions
   (`exists_isErasureListDecodable_five_eight_mod6`,
   `exists_isErasureListDecodable_five_eight_mod4`), `(4, 5, n)` mod-3 construction and `5/16`
   upper bound (`exists_isErasureListDecodable_four_five_mod3`,
   `card_le_five_sixteenths_of_isErasureListDecodable_four_five`), and the large-`d` mod
   `b(ε) * (√d + 1)` bound `exists_code_subcube_le_add_choose_half`.

## Main declarations

* `Papers.«arxiv-2403.16319».one_le_posDensityListBound`
* `Papers.«arxiv-2403.16319».posDensityListBound_le_choose_half`
* `Papers.«arxiv-2403.16319».posDensityListBound_one`
* `Papers.«arxiv-2403.16319».posDensityListBound_two`
* `Papers.«arxiv-2403.16319».posDensityListBound_three`
* `Papers.«arxiv-2403.16319».maxNonsingular_two_four_le`
* `Papers.«arxiv-2403.16319».maxNonsingular_four`
* `Papers.«arxiv-2403.16319».basisCode`
* `Papers.«arxiv-2403.16319».weightSliceCap`
* `Papers.«arxiv-2403.16319».exists_basisUnionCode_slice_bound`
* `Papers.«arxiv-2403.16319».posDensityListBound_le_maxNonsingular`
* `Papers.«arxiv-2403.16319».posDensityListBound_four`
* `Papers.«arxiv-2403.16319».posDensityListBound_five`
* `Papers.«arxiv-2403.16319».posDensityListBound_six`
* `Papers.«arxiv-2403.16319».posDensityListBound_seven`
* `Papers.«arxiv-2403.16319».posDensityListBound_list_five`
* `Papers.«arxiv-2403.16319».posDensityListBound_eventually_le_add_mul_choose`
* `Papers.«arxiv-2403.16319».exists_tendsto_zero_posDensityListBound_le`
* `Papers.«arxiv-2403.16319».exists_isErasureListDecodable_five_eight_mod6`
* `Papers.«arxiv-2403.16319».exists_isErasureListDecodable_five_eight_mod4`
* `Papers.«arxiv-2403.16319».exists_isErasureListDecodable_four_five_mod3`
* `Papers.«arxiv-2403.16319».card_le_five_sixteenths_of_isErasureListDecodable_four_five`
* `Papers.«arxiv-2403.16319».exists_code_subcube_le_add_choose_half`

## Source correspondence

* `main.tex` (Section 1.3, lines 138–140, 169–188):
  `one_le_posDensityListBound`, `posDensityListBound_le_choose_half`, `posDensityListBound_one`,
  `posDensityListBound_two`, `posDensityListBound_three`, `posDensityListBound_four`,
  `posDensityListBound_five`, `posDensityListBound_six`, `posDensityListBound_seven`,
  `posDensityListBound_list_five`, `posDensityListBound_eventually_le_add_mul_choose`,
  `exists_tendsto_zero_posDensityListBound_le`.
* `main.tex` (Section 2.3, Theorem `\label{t13}`, lines 705–764):
  `basisCode`, `weightSliceCap`, `exists_basisUnionCode_slice_bound`,
  `posDensityListBound_le_maxNonsingular`.
* `main.tex` (Section 3, lines 801–825, 838–847):
  `exists_isErasureListDecodable_five_eight_mod6`,
  `exists_isErasureListDecodable_five_eight_mod4`,
  `exists_isErasureListDecodable_four_five_mod3`,
  `card_le_five_sixteenths_of_isErasureListDecodable_four_five`,
  `exists_code_subcube_le_add_choose_half`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16319

open Finset Filter

/-! ### 1. Elementary `L(d)` bounds and small values (`d ≤ 4`) -/

section ElementaryBounds

/-- For every `d`, the positive-density list bound satisfies `1 ≤ L(d)`. -/
theorem one_le_posDensityListBound (d : ℕ) : 1 ≤ posDensityListBound d := by
  obtain ⟨ε, hε, hC⟩ := hasPosDensityCode_posDensityListBound d
  obtain ⟨C, hdec, hcard⟩ := hC d
  have hpos_r : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  have hpos : 0 < C.card := by exact_mod_cast hpos_r
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hmem : w ∈ C.filter (fun u ↦ ∀ j, j ∉ (Finset.univ : Finset (Fin d)) → u j = w j) :=
    Finset.mem_filter.mpr ⟨hw, fun _ hj ↦ (hj (Finset.mem_univ _)).elim⟩
  have h1 : 1 ≤ (C.filter (fun u ↦ ∀ j, j ∉ (Finset.univ : Finset (Fin d)) → u j = w j)).card :=
    Finset.card_pos.mpr ⟨w, hmem⟩
  exact h1.trans (hdec w hw Finset.univ (by simp))

private lemma mod_eq_of_le_sub_lt {a m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hle : k₁ ≤ k₂)
    (hlt : k₂ - k₁ < m) (hmod : (a + k₁) % m = (a + k₂) % m) : k₁ = k₂ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  have ht : t < m := by omega
  let r := (a + k₁) % m
  have hr : r < m := Nat.mod_lt _ hm
  have hdiv : a + k₁ = m * ((a + k₁) / m) + r := (Nat.div_add_mod (a + k₁) m).symm
  have hmod_r : (r + t) % m = r := by
    calc (r + t) % m = (m * ((a + k₁) / m) + (r + t)) % m :=
          (Nat.mul_add_mod_self_left m ((a + k₁) / m) (r + t)).symm
      _ = (a + k₁ + t) % m := by rw [← add_assoc, ← hdiv]
      _ = (a + (k₁ + t)) % m := by rw [add_assoc]
      _ = r := hmod.symm
  rcases lt_or_ge (r + t) m with hlt' | hge'
  · rw [Nat.mod_eq_of_lt hlt'] at hmod_r
    omega
  · have hsub : r + t - m < m := by omega
    rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt hsub] at hmod_r
    omega

private lemma mod_card_eq_le_one {a q₀ m u v : ℕ} (hm : 1 ≤ m) (huv : v - u ≤ m) :
    ((Finset.Ico u v).filter (fun k ↦ (a + k) % m = q₀)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
  rcases le_total k₁ k₂ with hle | hle
  · exact mod_eq_of_le_sub_lt hm hle (by omega) (hk₁.2.trans hk₂.2.symm)
  · exact (mod_eq_of_le_sub_lt hm hle (by omega) (hk₂.2.trans hk₁.2.symm)).symm

private lemma mem_toFinsetFamily_of_mem_verts {n : ℕ} {c : Subcube (Fin n)} {x : Fin n → Bool}
    (hx : x ∈ c.verts) : Subcube.boolFunEquivFinset x ∈ c.toFinsetFamily := by
  rw [Subcube.mem_toFinsetFamily_iff_mem_verts, Subcube.boolFunEquivFinset.symm_apply_apply]
  exact hx

private lemma mem_subcube_weight_bounds {n d : ℕ} {c : Subcube (Fin n)} (hc : c.dim = d)
    {x : Fin n → Bool} (hx : x ∈ c.verts) :
    c.ones.card ≤ (Subcube.boolFunEquivFinset x).card ∧
      (Subcube.boolFunEquivFinset x).card ≤ c.ones.card + d := by
  obtain ⟨h1, h2⟩ := Subcube.mem_toFinsetFamily_iff.mp (mem_toFinsetFamily_of_mem_verts hx)
  have hdisj := Finset.card_union_of_disjoint c.disjoint_ones_twos
  refine ⟨Finset.card_le_card h1, ?_⟩
  calc (Subcube.boolFunEquivFinset x).card ≤ (c.ones ∪ c.twos).card := Finset.card_le_card h2
    _ = c.ones.card + c.twos.card := hdisj
    _ = c.ones.card + d := by rw [c.card_twos_eq_dim, hc]

private lemma ones_subset_of_mem_verts {n : ℕ} {c : Subcube (Fin n)} {x : Fin n → Bool}
    (hx : x ∈ c.verts) : c.ones ⊆ Subcube.boolFunEquivFinset x :=
  (Subcube.mem_toFinsetFamily_iff.mp (mem_toFinsetFamily_of_mem_verts hx)).1

private lemma exists_residue_mod_card_ge {n m : ℕ} (hm : 1 ≤ m) {C : Finset (Fin n → Bool)} :
    ∃ r₀ : Fin m, (C.card : ℝ) / (m : ℝ) ≤
      ((C.filter (fun x ↦ (Subcube.boolFunEquivFinset x).card % m = r₀.1)).card : ℝ) := by
  let R : Fin m → Finset (Fin n → Bool) := fun r ↦
    C.filter fun x ↦ (Subcube.boolFunEquivFinset x).card % m = r.1
  have hsum : ∑ r : Fin m, (R r).card = C.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := C) (t := (Finset.univ : Finset (Fin m)))
      (f := fun x ↦ ⟨(Subcube.boolFunEquivFinset x).card % m, Nat.mod_lt _ hm⟩)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg Finset.card ?_
    ext x; simp [R, Fin.ext_iff]
  by_contra hnone; push Not at hnone
  have hsum_lt : ∑ r : Fin m, ((R r).card : ℝ) < ∑ _r : Fin m, (C.card : ℝ) / (m : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r _ ↦ hnone r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrhs : ∑ _r : Fin m, (C.card : ℝ) / (m : ℝ) = (C.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_pos.ne']
  have hlhs : ∑ r : Fin m, ((R r).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hsum
  linarith

/-- For every `d`, taking a largest Hamming-weight residue class modulo `d + 1` gives
`L(d) ≤ d.choose (d / 2)`. -/
theorem posDensityListBound_le_choose_half (d : ℕ) :
    posDensityListBound d ≤ d.choose (d / 2) := by
  classical
  refine posDensityListBound_le_of_hasPosDensityCode ⟨1 / ((d + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro n
  obtain ⟨r₀, hr₀⟩ := exists_residue_mod_card_ge (m := d + 1) (by omega)
    (C := (Finset.univ : Finset (Fin n → Bool)))
  let C := (Finset.univ : Finset (Fin n → Bool)).filter
    (fun x ↦ (Subcube.boolFunEquivFinset x).card % (d + 1) = r₀.1)
  refine ⟨C, ?_, ?_⟩
  · rw [isErasureListDecodable_iff_forall_subcube]
    intro c hc
    by_cases hne : (C.filter (· ∈ c.verts)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      rw [Finset.mem_filter] at hx₀
      have hx₀_mod : (Subcube.boolFunEquivFinset x₀).card % (d + 1) = r₀.1 :=
        (Finset.mem_filter.mp hx₀.1).2
      have hx₀_bnd := mem_subcube_weight_bounds hc hx₀.2
      let k₀ : ℕ := (Subcube.boolFunEquivFinset x₀).card - c.ones.card
      have hcard_eq : ∀ x ∈ C.filter (· ∈ c.verts),
          (Subcube.boolFunEquivFinset x \ c.ones).card = k₀ := by
        intro x hx; rw [Finset.mem_filter] at hx
        have hx_mod : (Subcube.boolFunEquivFinset x).card % (d + 1) = r₀.1 :=
          (Finset.mem_filter.mp hx.1).2
        have hx_bnd := mem_subcube_weight_bounds hc hx.2
        have hle1 := mod_card_eq_le_one (a := 0) (q₀ := r₀.1) (m := d + 1)
          (u := c.ones.card) (v := c.ones.card + (d + 1)) (by omega) (by omega)
        have h1 : (Subcube.boolFunEquivFinset x).card ∈
            (Finset.Ico c.ones.card (c.ones.card + (d + 1))).filter
              (fun w ↦ (0 + w) % (d + 1) = r₀.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx_bnd.1, by omega⟩, by simpa using hx_mod⟩
        have h2 : (Subcube.boolFunEquivFinset x₀).card ∈
            (Finset.Ico c.ones.card (c.ones.card + (d + 1))).filter
              (fun w ↦ (0 + w) % (d + 1) = r₀.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx₀_bnd.1, by omega⟩, by simpa using hx₀_mod⟩
        have heq := (Finset.card_le_one.mp hle1) _ h1 _ h2
        rw [Finset.card_sdiff_of_subset (ones_subset_of_mem_verts hx.2)]; omega
      calc (C.filter (· ∈ c.verts)).card
          ≤ (c.twos.powersetCard k₀).card := by
            refine Finset.card_le_card_of_injOn (fun x ↦ Subcube.boolFunEquivFinset x \ c.ones)
              ?_ ?_
            · intro x hx; rw [Finset.mem_coe] at hx
              have h2 := (Subcube.mem_toFinsetFamily_iff.mp
                (mem_toFinsetFamily_of_mem_verts (Finset.mem_filter.mp hx).2)).2
              refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, hcard_eq x hx⟩)
              rw [Finset.mem_sdiff] at hi
              exact (Finset.mem_union.mp (h2 hi.1)).resolve_left hi.2
            · intro x₁ hx₁ x₂ hx₂ heq; dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
              apply Subcube.boolFunEquivFinset.injective
              rw [← Finset.union_sdiff_of_subset (ones_subset_of_mem_verts hx₁.2),
                ← Finset.union_sdiff_of_subset (ones_subset_of_mem_verts hx₂.2), heq]
        _ = d.choose k₀ := by rw [Finset.card_powersetCard, c.card_twos_eq_dim, hc]
        _ ≤ d.choose (d / 2) := Nat.choose_le_middle k₀ d
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  · have huniv : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [huniv] at hr₀
    linarith [show (1 / ((d + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ n = (2 : ℝ) ^ n / ((d + 1 : ℕ) : ℝ) by
      ring]

/-- Exact evaluation `L(1) = 1`. -/
theorem posDensityListBound_one : posDensityListBound 1 = 1 :=
  le_antisymm ((posDensityListBound_le_choose_half 1).trans (by decide))
    (one_le_posDensityListBound 1)

/-- Exact evaluation `L(2) = 2`. -/
theorem posDensityListBound_two : posDensityListBound 2 = 2 :=
  le_antisymm ((posDensityListBound_le_choose_half 2).trans (by decide))
    two_le_posDensityListBound_two

/-- Exact evaluation `L(3) = 3`. -/
theorem posDensityListBound_three : posDensityListBound 3 = 3 :=
  le_antisymm ((posDensityListBound_le_choose_half 3).trans (by decide))
    three_le_posDensityListBound_three

/-- Upper bound `B(2, 4) ≤ 5`. -/
theorem maxNonsingular_two_four_le : maxNonsingularSubmatrices 2 4 ≤ 5 := by
  classical
  obtain ⟨A, hA⟩ := exists_matrix_nonsingularSubmatrixCount_eq 2 4
  rw [← hA, nonsingularSubmatrixCount_eq_filter]
  let all2 := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let good : Finset (Finset (Fin 4)) :=
    all2.filter (fun I : Finset (Fin 4) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1))
  have hex_dep : ∃ I₀ ∈ all2, I₀ ∉ good := by
    by_cases h0 : ∃ j : Fin 4, A.col j = 0
    · obtain ⟨j, hj⟩ := h0
      let k : Fin 4 := if j = 0 then 1 else 0
      have hkj : j ≠ k := by fin_cases j <;> decide
      let I₀ : Finset (Fin 4) := {j, k}
      refine ⟨I₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hkj⟩,
        fun hmem ↦ (Finset.mem_filter.mp hmem).2.ne_zero ⟨j, by simp [I₀]⟩ hj⟩
    · push Not at h0
      let f : Fin 4 → TauCeti.NonzeroBitVec 2 := fun j ↦ ⟨A.col j, h0 j⟩
      have hcard_lt : Fintype.card (TauCeti.NonzeroBitVec 2) < Fintype.card (Fin 4) := by
        rw [TauCeti.card_nonzeroBitVec, Fintype.card_fin]; decide
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      let I₀ : Finset (Fin 4) := {i, j}
      refine ⟨I₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩,
        fun hmem ↦ ?_⟩
      have hli := (Finset.mem_filter.mp hmem).2
      have hcol_eq : A.col i = A.col j := congrArg (fun v : TauCeti.NonzeroBitVec 2 ↦ v.1) heq
      exact hij (congrArg Subtype.val
        (hli.injective (a₁ := ⟨i, by simp [I₀]⟩) (a₂ := ⟨j, by simp [I₀]⟩) hcol_eq))
  obtain ⟨I₀, hI₀_all, hI₀_not⟩ := hex_dep
  have hsub : good ⊆ all2.erase I₀ := fun I hI ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hI₀_not (heq ▸ hI), (Finset.mem_filter.mp hI).1⟩
  have hcard_all : all2.card = 6 := by decide
  calc good.card ≤ (all2.erase I₀).card := Finset.card_le_card hsub
    _ = all2.card - 1 := Finset.card_erase_of_mem hI₀_all
    _ = 5 := by omega

private lemma linearIndependent_col_pair_of_ne {m : ℕ} (A : Matrix (Fin 2) (Fin m) (ZMod 2))
    {i j : Fin m} (hij : i ≠ j) (hi0 : A.col i ≠ 0) (hj0 : A.col j ≠ 0)
    (hij_col : A.col i ≠ A.col j) :
    LinearIndependent (ZMod 2) (fun x : ({i, j} : Finset (Fin m)) ↦ A.col x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have huniv : (Finset.univ : Finset ↥({i, j} : Finset (Fin m))) =
      {⟨i, by simp⟩, ⟨j, by simp⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff] at hx ⊢
    tauto
  have hsum : c ⟨i, by simp⟩ • A.col i + c ⟨j, by simp⟩ • A.col j = 0 := by
    have hpair : ∑ x : ({i, j} : Finset (Fin m)), c x • A.col x.1 =
        c ⟨i, by simp⟩ • A.col i + c ⟨j, by simp⟩ • A.col j := by
      rw [huniv, Finset.sum_pair (fun h ↦ hij (congrArg Subtype.val h))]
    exact hpair.symm.trans hc
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by revert x; decide
  rcases hz (c ⟨i, by simp⟩) with hci | hci <;> rcases hz (c ⟨j, by simp⟩) with hcj | hcj
  · intro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hci
    · exact (Finset.mem_singleton.mp hx2) ▸ hcj
  · exfalso; rw [hci, hcj, zero_smul, one_smul, zero_add] at hsum; exact hj0 hsum
  · exfalso; rw [hci, hcj, one_smul, zero_smul, add_zero] at hsum; exact hi0 hsum
  · exfalso; rw [hci, hcj, one_smul, one_smul] at hsum
    have hneg : ∀ x : Fin 2 → ZMod 2, -x = x := fun x ↦ by ext r; revert x r; decide
    exact hij_col ((eq_neg_of_add_eq_zero_left hsum).trans (hneg _))

/-- Exact evaluation `B(4) = 5`. -/
theorem maxNonsingular_four : maxNonsingular 4 = 5 := by
  refine le_antisymm ?_ ?_
  · rw [maxNonsingular_def, Finset.sup_le_iff]
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · rw [maxNonsingularSubmatrices_one]; omega
    · exact maxNonsingular_two_four_le
    · rw [maxNonsingularSubmatrices_sub_right (by omega) (by omega), maxNonsingularSubmatrices_one]
      omega
    · exact (maxNonsingularSubmatrices_le_choose 4 4).trans (by decide)
  · classical
    let cols : Fin 4 → Fin 2 → ZMod 2 := fun j ↦ match j with
      | 0 => ![1, 0] | 1 => ![1, 0] | 2 => ![0, 1] | 3 => ![1, 1]
    let A : Matrix (Fin 2) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ cols j i
    let goodPairs : Finset (Finset (Fin 4)) := {{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
    have hgood_sub : goodPairs ⊆ ((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
        (fun I : Finset (Fin 4) ↦ LinearIndependent (ZMod 2) (fun i : I ↦ A.col i.1)) := by
      intro I hI
      simp only [goodPairs, Finset.mem_insert, Finset.mem_singleton] at hI
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      rcases hI with rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨Finset.subset_univ _, by decide⟩,
        linearIndependent_col_pair_of_ne A (by decide) (by decide) (by decide) (by decide)⟩
    have h5_le : 5 ≤ nonsingularSubmatrixCount A := by
      rw [nonsingularSubmatrixCount_eq_filter]
      exact (by decide : goodPairs.card = 5) ▸ Finset.card_le_card hgood_sub
    exact (h5_le.trans (nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A)).trans
      (maxNonsingularSubmatrices_le_maxNonsingular (by omega) (by omega))

end ElementaryBounds

/-! ### 2. Probabilistic weight-`r` basis code and quotient subcube bound -/

section BasisCodeAndQuotient

/-- The weight-`r` basis code `C_r(v)` associated with `v : Fin n → NonzeroBitVec r`: all binary
vectors of length `n` and Hamming weight `r` whose supported vectors in `v` are linearly
independent over `𝔽₂`. -/
noncomputable def basisCode (n r : ℕ) (v : Fin n → TauCeti.NonzeroBitVec r) :
    Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool)
    (fun x ↦ (Subcube.boolFunEquivFinset x).card = r ∧
      LinearIndependent (ZMod 2) (fun i : Subcube.boolFunEquivFinset x ↦ (v i.1).1))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `basisCode`. -/
lemma basisCode_def (n r : ℕ) (v : Fin n → TauCeti.NonzeroBitVec r) :
    basisCode n r v =
      @Finset.filter (Fin n → Bool)
        (fun x ↦ (Subcube.boolFunEquivFinset x).card = r ∧
          LinearIndependent (ZMod 2) (fun i : Subcube.boolFunEquivFinset x ↦ (v i.1).1))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `basisCode`. -/
@[simp, grind =]
theorem mem_basisCode_iff {n r : ℕ} {v : Fin n → TauCeti.NonzeroBitVec r} {x : Fin n → Bool} :
    x ∈ basisCode n r v ↔
      (Subcube.boolFunEquivFinset x).card = r ∧
        LinearIndependent (ZMod 2) (fun i : Subcube.boolFunEquivFinset x ↦ (v i.1).1) := by
  rw [basisCode_def]
  simp [@Finset.mem_filter _ _ (Classical.decPred _)]

/-- Upper bound on the number of codewords of fixed slice weight `k` inside a `d`-subcube:
`1` when `k = 0` and `B(k, d)` when `k ≥ 1`. -/
noncomputable def weightSliceCap (k d : ℕ) : ℕ :=
  if k = 0 then 1 else maxNonsingularSubmatrices k d

/-- Definitional unfolding of `weightSliceCap`. -/
lemma weightSliceCap_def (k d : ℕ) :
    weightSliceCap k d = if k = 0 then 1 else maxNonsingularSubmatrices k d := rfl

/-- Evaluation of `weightSliceCap` at `k = 0`. -/
@[simp, grind =]
theorem weightSliceCap_zero (d : ℕ) : weightSliceCap 0 d = 1 := by simp [weightSliceCap_def]

/-- Evaluation of `weightSliceCap` at nonzero `k`. -/
@[simp, grind =]
theorem weightSliceCap_of_ne_zero {k : ℕ} (hk : k ≠ 0) (d : ℕ) :
    weightSliceCap k d = maxNonsingularSubmatrices k d := by
  simp [weightSliceCap_def, hk]

private lemma weightSliceCap_le_choose (k d : ℕ) : weightSliceCap k d ≤ d.choose k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [weightSliceCap_of_ne_zero hk]; exact maxNonsingularSubmatrices_le_choose k d

private lemma weightSliceCap_le_maxNonsingular {k d : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d) :
    weightSliceCap k d ≤ maxNonsingular d := by
  by_cases hk : k = 0
  · subst hk; rw [weightSliceCap_zero]
    calc 1 ≤ d := hd
      _ = maxNonsingularSubmatrices 1 d := (maxNonsingularSubmatrices_one d).symm
      _ ≤ maxNonsingular d := maxNonsingularSubmatrices_le_maxNonsingular le_rfl hd
  · rw [weightSliceCap_of_ne_zero hk]
    exact maxNonsingularSubmatrices_le_maxNonsingular (Nat.pos_of_ne_zero hk) hkd

private lemma sum_basisCode_card {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (∑ v : Fin n → TauCeti.NonzeroBitVec r, ((basisCode n r v).card : ℝ)) =
      (n.choose r : ℝ) * ((2 : ℝ) ^ r - 1) ^ n * basisProb r := by
  classical
  let Sr : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x ↦ (Subcube.boolFunEquivFinset x).card = r
  have hSr_card : Sr.card = n.choose r := by
    have huniv : ((Finset.univ : Finset (Fin n)).powersetCard r).card = n.choose r := by simp
    rw [← huniv]
    refine Finset.card_bij (fun x _ ↦ Subcube.boolFunEquivFinset x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro _ _ _ _ h; exact Subcube.boolFunEquivFinset.injective h
    · intro I hI
      exact ⟨Subcube.boolFunEquivFinset.symm I,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_powersetCard.mp hI).2⟩,
        Subcube.boolFunEquivFinset.apply_symm_apply I⟩
  have hswap :
      (∑ v : Fin n → TauCeti.NonzeroBitVec r, ((basisCode n r v).card : ℝ)) =
        ∑ x ∈ Sr, ∑ v : Fin n → TauCeti.NonzeroBitVec r,
          if LinearIndependent (ZMod 2) (fun i : Subcube.boolFunEquivFinset x ↦ (v i.1).1) then
            (1 : ℝ) else 0 := by
    have heq_v : ∀ v : Fin n → TauCeti.NonzeroBitVec r,
        ((basisCode n r v).card : ℝ) = ∑ x ∈ Sr,
          if LinearIndependent (ZMod 2) (fun i : Subcube.boolFunEquivFinset x ↦ (v i.1).1) then
            (1 : ℝ) else 0 := by
      intro v
      have hfil : basisCode n r v = @Finset.filter (Fin n → Bool)
          (fun x ↦ LinearIndependent (ZMod 2)
            (fun i : Subcube.boolFunEquivFinset x ↦ (v i.1).1))
          (Classical.decPred _) Sr := by
        ext x; simp [Sr]
      rw [hfil, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    simp_rw [heq_v]
    exact Finset.sum_comm
  have hinner : ∀ x ∈ Sr,
      (∑ v : Fin n → TauCeti.NonzeroBitVec r,
          if LinearIndependent (ZMod 2) (fun i : Subcube.boolFunEquivFinset x ↦ (v i.1).1) then
            (1 : ℝ) else 0) =
        ((2 : ℝ) ^ r - 1) ^ n * basisProb r := by
    intro x hx
    let I := Subcube.boolFunEquivFinset x
    have hIcard : I.card = r := (Finset.mem_filter.mp hx).2
    let eI : Fin r ≃ I := (I.orderIsoOfFin hIcard).toEquiv
    let eSplit :
        ((Fin r → TauCeti.NonzeroBitVec r) × ({j : Fin n // j ∉ I} → TauCeti.NonzeroBitVec r)) ≃
          (Fin n → TauCeti.NonzeroBitVec r) :=
      ⟨fun p j ↦ if hj : j ∈ I then p.1 (eI.symm ⟨j, hj⟩) else p.2 ⟨j, hj⟩,
        fun v ↦ (fun a ↦ v (eI a).1, fun j ↦ v j.1),
        fun p ↦ Prod.ext (funext fun a ↦ by simp) (funext fun j ↦ by
          have hnot : (j.1 : Fin n) ∉ I := j.2; simp [hnot]),
        fun v ↦ by ext j; by_cases hj : j ∈ I <;> simp [hj]⟩
    rw [← eSplit.sum_comp, Fintype.sum_prod_type]
    have hconst : ∀ f : Fin r → TauCeti.NonzeroBitVec r,
        (∑ g : {j : Fin n // j ∉ I} → TauCeti.NonzeroBitVec r,
            if LinearIndependent (ZMod 2) (fun i : I ↦ (eSplit (f, g) i.1).1) then (1 : ℝ)
            else 0) =
          (if LinearIndependent (ZMod 2) (fun a : Fin r ↦ (f a).1) then (1 : ℝ) else 0) *
            ((2 : ℝ) ^ r - 1) ^ (n - r) := by
      intro f
      have hli_iff : ∀ g, LinearIndependent (ZMod 2) (fun i : I ↦ (eSplit (f, g) i.1).1) ↔
          LinearIndependent (ZMod 2) (fun a : Fin r ↦ (f a).1) := fun g ↦
        (linearIndependent_equiv' eI (funext fun a ↦ by
          have hmem : (eI a).1 ∈ I := (eI a).2
          change (if hj : (eI a).1 ∈ I then f (eI.symm ⟨(eI a).1, hj⟩)
            else g ⟨(eI a).1, hj⟩).1 = (f a).1
          simp only [hmem, ↓reduceDIte]
          exact congrArg (fun z ↦ (f z).1) (eI.symm_apply_apply a))).symm
      have hstep : ∀ g : {j : Fin n // j ∉ I} → TauCeti.NonzeroBitVec r,
          (if LinearIndependent (ZMod 2) (fun i : I ↦ (eSplit (f, g) i.1).1) then (1 : ℝ)
            else 0) =
          if LinearIndependent (ZMod 2) (fun a : Fin r ↦ (f a).1) then (1 : ℝ) else 0 :=
        fun g ↦ by rw [hli_iff g]
      rw [Finset.sum_congr rfl (fun g _ ↦ hstep g), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe, hIcard, Nat.cast_pow, TauCeti.card_nonzeroBitVec,
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_comm]
    rw [Finset.sum_congr rfl (fun f _ ↦ hconst f), ← Finset.sum_mul,
      ← indepBasisProb_uniform hr, indepBasisProb_eq_sum]
    have hcard_pow :
        (∑ f : Fin r → TauCeti.NonzeroBitVec r,
            if LinearIndependent (ZMod 2) (fun a : Fin r ↦ (f a).1) then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ r - 1) ^ r * ∑ f : Fin r → TauCeti.NonzeroBitVec r,
            if LinearIndependent (ZMod 2) (fun i ↦ (f i).1) then
              ∏ _i : Fin r, ((2 : ℝ) ^ r - 1)⁻¹ else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hgt : (1 : ℝ) < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) (by omega)
      have hpow_ne : ((2 : ℝ) ^ r - 1) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hgt.ne')
      split_ifs
      · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
        exact (mul_inv_cancel₀ hpow_ne).symm
      · simp
    rw [hcard_pow, mul_assoc, mul_comm _ (((2 : ℝ) ^ r - 1) ^ (n - r)), ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le hrn]
  rw [hswap, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hSr_card, mul_assoc]

private lemma exists_basisCode_card_gt {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ v : Fin n → TauCeti.NonzeroBitVec r,
      basisProbLim * (n.choose r : ℝ) < ((basisCode n r v).card : ℝ) := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) (by omega)
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ r - 1) ^ n := pow_pos (sub_pos.mpr hgt) n
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hsum_lt :
      (∑ _v : Fin n → TauCeti.NonzeroBitVec r, basisProbLim * (n.choose r : ℝ)) <
        ∑ v : Fin n → TauCeti.NonzeroBitVec r, ((basisCode n r v).card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, TauCeti.card_nonzeroBitVec, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, sum_basisCode_card hr hrn]
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right (basisProbLim_lt_basisProb hr) hch_pos) hpow_pos
    linarith
  by_contra hnone; push Not at hnone
  have hle := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hnone v
  linarith

private lemma slice_card_le_weightSliceCap {n r d : ℕ} {v : Fin n → TauCeti.NonzeroBitVec r}
    {c : Subcube (Fin n)} (hc : c.dim = d)
    (h_bnd : c.ones.card ≤ r ∧ r ≤ c.ones.card + d) (hk_pos : 1 ≤ r - c.ones.card) :
    ((basisCode n r v).filter (· ∈ c.verts)).card ≤ weightSliceCap (r - c.ones.card) d := by
  classical
  let slice := (basisCode n r v).filter (· ∈ c.verts)
  let k : ℕ := r - c.ones.card
  rw [weightSliceCap_of_ne_zero (by omega)]
  by_cases hne : slice.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_mem := Finset.mem_filter.mp hx₀
    have hx₀_code := mem_basisCode_iff.mp hx₀_mem.1
    have hones_sub0 := ones_subset_of_mem_verts hx₀_mem.2
    have hones_li : LinearIndependent (ZMod 2) (fun i : c.ones ↦ (v i.1).1) :=
      hx₀_code.2.comp (fun i : c.ones ↦ ⟨i.1, hones_sub0 i.2⟩)
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    let W : Submodule (ZMod 2) (Fin r → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range fun i : c.ones ↦ (v i.1).1)
    have hW_dim : Module.finrank (ZMod 2) W = c.ones.card := by
      rw [finrank_span_eq_card hones_li, Fintype.card_coe]
    have hq_add := W.finrank_quotient_add_finrank
    have hV_dim : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hq_dim : Module.finrank (ZMod 2) ((Fin r → ZMod 2) ⧸ W) = k := by omega
    let qEquiv : ((Fin r → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
      (Module.finBasisOfFinrankEq (ZMod 2) ((Fin r → ZMod 2) ⧸ W) hq_dim).equivFun
    let π : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := qEquiv.toLinearMap.comp W.mkQ
    let eTwos : Fin d ≃ c.twos := (c.twos.equivFinOfCardEq (c.card_twos_eq_dim.trans hc)).symm
    let A : Matrix (Fin k) (Fin d) (ZMod 2) := Matrix.of fun a j ↦ π (v (eTwos j).1).1 a
    let goodK := ((Finset.univ : Finset (Fin d)).powersetCard k).filter
      (fun J : Finset (Fin d) ↦ LinearIndependent (ZMod 2) (fun j : J ↦ A.col j.1))
    let toCol : (Fin n → Bool) → Finset (Fin d) := fun x ↦
      Finset.univ.filter fun j : Fin d ↦ (eTwos j).1 ∈ Subcube.boolFunEquivFinset x
    have hslice_sub : ∀ x ∈ slice, c.ones ⊆ Subcube.boolFunEquivFinset x ∧
        Subcube.boolFunEquivFinset x \ c.ones ⊆ c.twos := fun x hx ↦ by
      have hx_mem := Finset.mem_filter.mp hx
      have hmem : Subcube.boolFunEquivFinset x ∈ c.toFinsetFamily := by
        rw [Subcube.mem_toFinsetFamily_iff_mem_verts, Subcube.boolFunEquivFinset.symm_apply_apply]
        exact hx_mem.2
      have h2 := (Subcube.mem_toFinsetFamily_iff.mp hmem).2
      refine ⟨ones_subset_of_mem_verts hx_mem.2, fun i hi ↦ ?_⟩
      rw [Finset.mem_sdiff] at hi
      exact (Finset.mem_union.mp (h2 hi.1)).resolve_left hi.2
    have hmaps : slice.card ≤ goodK.card := by
      refine Finset.card_le_card_of_injOn toCol ?_ ?_
      · intro x hx
        rw [Finset.mem_coe] at hx
        have hx_code := mem_basisCode_iff.mp (Finset.mem_filter.mp hx).1
        obtain ⟨hones_sub, hsdiff_sub⟩ := hslice_sub x hx
        have hcol_card : (toCol x).card = k := by
          have hbij : (toCol x).card = (Subcube.boolFunEquivFinset x \ c.ones).card := by
            refine Finset.card_bij (fun j _ ↦ (eTwos j).1) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2,
                Finset.disjoint_right.mp c.disjoint_ones_twos (eTwos j).2⟩
            · intro _ _ _ _ heq; exact eTwos.injective (Subtype.ext heq)
            · intro i hi
              refine ⟨eTwos.symm ⟨i, hsdiff_sub hi⟩, ?_, by simp⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa using (Finset.mem_sdiff.mp hi).1⟩
          rw [hbij, Finset.card_sdiff_of_subset hones_sub, hx_code.1]
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hcol_card⟩, ?_⟩)
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hcol_eq : ∀ j : Fin d, A.col j = π (v (eTwos j).1).1 := fun _ ↦ rfl
        have hpi0 : π (∑ j : toCol x, a j • (v (eTwos j.1).1).1) = 0 := by
          rw [map_sum]; simp only [map_smul, ← hcol_eq]; exact ha
        have hmkQ0 : W.mkQ (∑ j : toCol x, a j • (v (eTwos j.1).1).1) = 0 :=
          qEquiv.injective (by change π _ = qEquiv 0; rw [hpi0, map_zero])
        have hmemW : (∑ j : toCol x, a j • (v (eTwos j.1).1).1) ∈ W :=
          (Submodule.Quotient.mk_eq_zero W).mp hmkQ0
        obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmemW
        let X := Subcube.boolFunEquivFinset x
        let g : X → ZMod 2 := fun i ↦
          if hi1 : i.1 ∈ c.ones then -b ⟨i.1, hi1⟩
          else
            have hi2 : i.1 ∈ c.twos := hsdiff_sub (Finset.mem_sdiff.mpr ⟨i.2, hi1⟩)
            a ⟨eTwos.symm ⟨i.1, hi2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        have hg_sum : ∑ i : X, g i • (v i.1).1 = 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : X ↦ i.1 ∈ c.ones)]
          have hsum1 :
              (∑ i ∈ Finset.univ.filter (fun i : X ↦ i.1 ∈ c.ones), g i • (v i.1).1) =
                -∑ i : c.ones, b i • (v i.1).1 := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun i _ ↦ ⟨⟨i.1, hones_sub i.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              (fun i hi ↦ by
                dsimp only [g]; rw [dite_eq_left (Finset.mem_filter.mp hi).2, neg_smul])
          have hsum2 :
              (∑ i ∈ Finset.univ.filter (fun i : X ↦ i.1 ∉ c.ones), g i • (v i.1).1) =
                ∑ j : toCol x, a j • (v (eTwos j.1).1).1 := by
            symm
            refine Finset.sum_bij
              (fun j _ ↦ ⟨(eTwos j.1).1, (Finset.mem_filter.mp j.2).2⟩) ?_ ?_ ?_ ?_
            · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.disjoint_right.mp c.disjoint_ones_twos (eTwos j.1).2⟩
            · intro _ _ _ _ h; exact Subtype.ext (eTwos.injective (Subtype.ext (Subtype.mk.inj h)))
            · intro i hi
              have hi2 : i.1 ∈ c.twos :=
                hsdiff_sub (Finset.mem_sdiff.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
              have hij : eTwos.symm ⟨i.1, hi2⟩ ∈ toCol x :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
              exact ⟨⟨eTwos.symm ⟨i.1, hi2⟩, hij⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩
            · intro j _
              have hnot : (eTwos j.1).1 ∉ c.ones :=
                Finset.disjoint_right.mp c.disjoint_ones_twos (eTwos j.1).2
              dsimp only [g]; rw [dite_eq_right hnot]; congr 2; exact Subtype.ext (by simp)
          rw [hsum1, hsum2, hb, neg_add_cancel]
        have hg0 := Fintype.linearIndependent_iff.mp hx_code.2 g hg_sum
        intro j
        have hjX : (eTwos j.1).1 ∈ X := (Finset.mem_filter.mp j.2).2
        have hj_not : (eTwos j.1).1 ∉ c.ones :=
          Finset.disjoint_right.mp c.disjoint_ones_twos (eTwos j.1).2
        have hgi := hg0 ⟨(eTwos j.1).1, hjX⟩
        dsimp only [g] at hgi; rw [dite_eq_right hj_not] at hgi
        convert hgi using 2; exact Subtype.ext (by simp)
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe] at hx₁ hx₂
        obtain ⟨hones1, hsdiff1⟩ := hslice_sub x₁ hx₁
        obtain ⟨hones2, hsdiff2⟩ := hslice_sub x₂ hx₂
        have hsdiff_eq : Subcube.boolFunEquivFinset x₁ \ c.ones =
            Subcube.boolFunEquivFinset x₂ \ c.ones := by
          ext i
          by_cases hi2 : i ∈ c.twos
          · have hmem : eTwos.symm ⟨i, hi2⟩ ∈ toCol x₁ ↔ eTwos.symm ⟨i, hi2⟩ ∈ toCol x₂ := by
              rw [heq]
            simp only [toCol, Finset.mem_filter, Finset.mem_univ, true_and,
              eTwos.apply_symm_apply] at hmem
            simp [Finset.mem_sdiff, Finset.disjoint_right.mp c.disjoint_ones_twos hi2, hmem]
          · constructor <;> intro hi
            · exact absurd (hsdiff1 hi) hi2
            · exact absurd (hsdiff2 hi) hi2
        apply Subcube.boolFunEquivFinset.injective
        rw [← Finset.union_sdiff_of_subset hones1, ← Finset.union_sdiff_of_subset hones2, hsdiff_eq]
    exact hmaps.trans ((nonsingularSubmatrixCount_eq_filter A).symm ▸
      nonsingularSubmatrixCount_le_maxNonsingularSubmatrices A)
  · have h0 : slice = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change slice.card ≤ maxNonsingularSubmatrices k d
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _

/-- **Quotient-projection basis union code**: for every `n`, there exists a binary code
`C ⊆ {0, 1}^n` of cardinality strictly greater than `c * 2^n` such that every weight-`r` layer
inside any `d`-dimensional subcube `c` has size at most `weightSliceCap (r - c.ones.card) d` when
`c.ones.card ≤ r ≤ c.ones.card + d` and `0` otherwise. -/
theorem exists_basisUnionCode_slice_bound (n : ℕ) :
    ∃ C : Finset (Fin n → Bool),
      basisProbLim * (2 : ℝ) ^ n < (C.card : ℝ) ∧
        ∀ (d : ℕ) (c : Subcube (Fin n)), c.dim = d → ∀ r : ℕ,
          (C.filter (fun x ↦ x ∈ c.verts ∧ (Subcube.boolFunEquivFinset x).card = r)).card ≤
            if c.ones.card ≤ r ∧ r ≤ c.ones.card + d then weightSliceCap (r - c.ones.card) d
            else 0 := by
  classical
  have hex_v : ∀ r ∈ Finset.range (n + 1), r ≠ 0 →
      ∃ v : Fin n → TauCeti.NonzeroBitVec r,
        basisProbLim * (n.choose r : ℝ) < ((basisCode n r v).card : ℝ) := fun r hr hr0 ↦
    exists_basisCode_card_gt (Nat.pos_of_ne_zero hr0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  let Cpiece : ℕ → Finset (Fin n → Bool) := fun r ↦
    if h : r ∈ Finset.range (n + 1) then
      if h0 : r = 0 then {fun _ ↦ false}
      else basisCode n r (Classical.choose (hex_v r h h0))
    else ∅
  have hweight : ∀ r ∈ Finset.range (n + 1), ∀ x ∈ Cpiece r,
      (Subcube.boolFunEquivFinset x).card = r := by
    intro r hr x hx
    dsimp only [Cpiece] at hx; rw [dite_eq_left hr] at hx
    by_cases h0 : r = 0
    · rw [dite_eq_left h0, Finset.mem_singleton] at hx; subst hx; rw [h0]
      rw [Subcube.boolFunEquivFinset_apply]; simp
    · rw [dite_eq_right h0] at hx; exact (mem_basisCode_iff.mp hx).1
  have hcard_gt : ∀ r ∈ Finset.range (n + 1),
      basisProbLim * (n.choose r : ℝ) < ((Cpiece r).card : ℝ) := by
    intro r hr
    dsimp only [Cpiece]; rw [dite_eq_left hr]
    by_cases h0 : r = 0
    · rw [dite_eq_left h0, Finset.card_singleton, Nat.cast_one, h0, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      exact basisProbLim_lt_pointThreeZero.trans (by norm_num)
    · rw [dite_eq_right h0]; exact Classical.choose_spec (hex_v r hr h0)
  let C : Finset (Fin n → Bool) := (Finset.range (n + 1)).biUnion Cpiece
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint Cpiece := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (Cpiece r₁) (Cpiece r₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((hweight r₁ hr₁ x hx₁).symm.trans (hweight r₂ hr₂ x hx₂))
  refine ⟨C, ?_, ?_⟩
  · have hsum_C : C.card = ∑ r ∈ Finset.range (n + 1), (Cpiece r).card := Finset.card_biUnion hdisj
    have hsum_gt : ∑ r ∈ Finset.range (n + 1), basisProbLim * (n.choose r : ℝ) <
        ∑ r ∈ Finset.range (n + 1), ((Cpiece r).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ hcard_gt
    have hlhs : ∑ r ∈ Finset.range (n + 1), basisProbLim * (n.choose r : ℝ) =
        basisProbLim * (2 : ℝ) ^ n := by
      rw [← Finset.mul_sum]
      have hbin : ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hbin]
    have hrhs : ∑ r ∈ Finset.range (n + 1), ((Cpiece r).card : ℝ) = (C.card : ℝ) := by
      exact_mod_cast hsum_C.symm
    linarith
  · intro d c hc r
    let slice := C.filter (fun x ↦ x ∈ c.verts ∧ (Subcube.boolFunEquivFinset x).card = r)
    have hslice_sub_verts : ∀ x ∈ slice, c.ones.card ≤ r ∧ r ≤ c.ones.card + d := by
      intro x hx; rw [Finset.mem_filter] at hx; exact hx.2.2 ▸ mem_subcube_weight_bounds hc hx.2.1
    by_cases h_bnd : c.ones.card ≤ r ∧ r ≤ c.ones.card + d
    · rw [ite_eq_left h_bnd]
      by_cases hne : slice.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀_mem := Finset.mem_filter.mp hx₀
        obtain ⟨r', hr', hx₀_piece⟩ := Finset.mem_biUnion.mp hx₀_mem.1
        have hr_eq : r' = r := (hweight r' hr' x₀ hx₀_piece).symm.trans hx₀_mem.2.2
        subst hr_eq
        have hslice_piece : ∀ x ∈ slice, x ∈ Cpiece r' := fun x hx ↦ by
          have hx_mem := Finset.mem_filter.mp hx
          obtain ⟨r'', hr'', hx_piece⟩ := Finset.mem_biUnion.mp hx_mem.1
          exact ((hweight r'' hr'' x hx_piece).symm.trans hx_mem.2.2) ▸ hx_piece
        by_cases hk0 : r' - c.ones.card = 0
        · rw [hk0, weightSliceCap_zero]
          have hsub_sing : slice ⊆ {Subcube.boolFunEquivFinset.symm c.ones} := by
            intro x hx
            rw [Finset.mem_singleton]
            have hx_mem := Finset.mem_filter.mp hx
            have hX_eq : Subcube.boolFunEquivFinset x = c.ones :=
              (Finset.eq_of_subset_of_card_le (ones_subset_of_mem_verts hx_mem.2.1)
                (by rw [hx_mem.2.2]; omega)).symm
            exact Subcube.boolFunEquivFinset.eq_symm_apply.mpr hX_eq
          exact (Finset.card_le_card hsub_sing).trans (by simp)
        · have hCpiece_eq :
              Cpiece r' = basisCode n r' (Classical.choose (hex_v r' hr' (by omega))) := by
            dsimp only [Cpiece]; rw [dite_eq_left hr', dite_eq_right (by omega)]
          let v := Classical.choose (hex_v r' hr' (by omega))
          have hsub_basis : slice ⊆ (basisCode n r' v).filter (· ∈ c.verts) := fun x hx ↦
            Finset.mem_filter.mpr ⟨hCpiece_eq ▸ hslice_piece x hx, (Finset.mem_filter.mp hx).2.1⟩
          exact (Finset.card_le_card hsub_basis).trans
            (slice_card_le_weightSliceCap hc h_bnd (by omega))
      · have h0 : slice = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        change slice.card ≤ weightSliceCap (r - c.ones.card) d
        rw [h0, Finset.card_empty]; exact Nat.zero_le _
    · rw [ite_eq_right h_bnd]
      by_cases hne : slice.Nonempty
      · obtain ⟨x, hx⟩ := hne; exact absurd (hslice_sub_verts x hx) h_bnd
      · have h0 : slice = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        change slice.card ≤ 0
        rw [h0, Finset.card_empty]

end BasisCodeAndQuotient

/-! ### 3. Theorem 1.3 and `L(1..5) = [1, 2, 3, 5, 8]` -/

section Theorem13

private lemma exists_mod_code_slice_sum (n m : ℕ) (hm : 1 ≤ m) :
    ∃ C : Finset (Fin n → Bool), ∃ q₀ : ℕ, q₀ < m ∧
      (basisProbLim / (m : ℝ)) * (2 : ℝ) ^ n < (C.card : ℝ) ∧
        ∀ (d : ℕ) (c : Subcube (Fin n)), c.dim = d →
          (C.filter (· ∈ c.verts)).card ≤
            ∑ k ∈ (Finset.range (d + 1)).filter (fun k ↦ (c.ones.card + k) % m = q₀),
              weightSliceCap k d := by
  classical
  obtain ⟨C₀, hC₀_card, hC₀_slice⟩ := exists_basisUnionCode_slice_bound n
  obtain ⟨q₀, hq₀⟩ := exists_residue_mod_card_ge hm (C := C₀)
  let C := C₀.filter (fun x ↦ (Subcube.boolFunEquivFinset x).card % m = q₀.1)
  refine ⟨C, q₀.1, q₀.2, ?_, ?_⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hdiv_lt := div_lt_div_of_pos_right hC₀_card hm_pos
    linarith [show (basisProbLim / (m : ℝ)) * (2 : ℝ) ^ n =
      basisProbLim * (2 : ℝ) ^ n / (m : ℝ) by ring]
  · intro d c hc
    let F := C.filter (· ∈ c.verts)
    let S := (Finset.range (d + 1)).filter (fun k ↦ (c.ones.card + k) % m = q₀.1)
    have hmaps : (F : Set (Fin n → Bool)).MapsTo
        (fun x ↦ (Subcube.boolFunEquivFinset x).card - c.ones.card) S := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hx_mod := (Finset.mem_filter.mp hx.1).2
      have hxb := mem_subcube_weight_bounds hc hx.2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ?_, ?_⟩)
      · dsimp only; omega
      · dsimp only; rw [Nat.add_sub_cancel' hxb.1]; exact hx_mod
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hsub : F.filter (fun x ↦ (Subcube.boolFunEquivFinset x).card - c.ones.card = k) ⊆
        C₀.filter (fun x ↦ x ∈ c.verts ∧
          (Subcube.boolFunEquivFinset x).card = c.ones.card + k) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      have hxb := mem_subcube_weight_bounds hc hx.1.2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx.1.1).1, hx.1.2, ?_⟩
      omega
    have hle := (Finset.card_le_card hsub).trans (hC₀_slice d c hc (c.ones.card + k))
    have hcond : c.ones.card ≤ c.ones.card + k ∧ c.ones.card + k ≤ c.ones.card + d := by omega
    rw [ite_eq_left hcond, Nat.add_sub_cancel_left] at hle
    exact hle

private lemma sum_mod_singleton_le_maxNonsingular {d a q₀ : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ (Finset.range (d + 1)).filter (fun k ↦ (a + k) % (d + 1) = q₀),
      weightSliceCap k d ≤ maxNonsingular d := by
  let S := (Finset.range (d + 1)).filter (fun k ↦ (a + k) % (d + 1) = q₀)
  have hS_card : S.card ≤ 1 := by
    simpa [S, Nat.Ico_zero_eq_range] using
      mod_card_eq_le_one (a := a) (q₀ := q₀) (m := d + 1) (u := 0) (v := d + 1)
        (by omega) (by omega)
  by_cases hSne : S.Nonempty
  · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (le_antisymm hS_card (Finset.card_pos.mpr hSne))
    have hk₀_le : k₀ ≤ d := Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp (hk₀ ▸ Finset.mem_singleton_self k₀)).1)
    rw [show (Finset.range (d + 1)).filter (fun k ↦ (a + k) % (d + 1) = q₀) = S from rfl,
      hk₀, Finset.sum_singleton]
    exact weightSliceCap_le_maxNonsingular hd hk₀_le
  · rw [show (Finset.range (d + 1)).filter (fun k ↦ (a + k) % (d + 1) = q₀) = S from rfl,
      Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    exact Nat.zero_le _

/-- For every `1 ≤ d`, the positive-density erasure list-decoding bound satisfies `L(d) ≤ B(d)`. -/
theorem posDensityListBound_le_maxNonsingular {d : ℕ} (hd : 1 ≤ d) :
    posDensityListBound d ≤ maxNonsingular d := by
  refine posDensityListBound_le_of_hasPosDensityCode ⟨basisProbLim / ((d + 1 : ℕ) : ℝ), ?_, ?_⟩
  · have hpos := lt_trans (by norm_num : (0 : ℝ) < (0.28 : ℝ)) pointTwoEight_lt_basisProbLim
    positivity
  · intro n
    obtain ⟨C, q₀, _, hC_card, hC_slice⟩ := exists_mod_code_slice_sum n (d + 1) (by omega)
    refine ⟨C, ?_, hC_card.le⟩
    rw [isErasureListDecodable_iff_forall_subcube]
    exact fun c hc ↦ (hC_slice d c hc).trans (sum_mod_singleton_le_maxNonsingular hd)

/-- Exact evaluation `L(4) = 5`. -/
theorem posDensityListBound_four : posDensityListBound 4 = 5 :=
  le_antisymm ((posDensityListBound_le_maxNonsingular (by omega)).trans_eq maxNonsingular_four)
    five_le_posDensityListBound_four

/-- Exact evaluation `L(5) = 8`. -/
theorem posDensityListBound_five : posDensityListBound 5 = 8 :=
  le_antisymm ((posDensityListBound_le_maxNonsingular (by omega)).trans_eq maxNonsingular_five)
    eight_le_posDensityListBound_five

/-- Upper bound `L(6) ≤ 16`. -/
theorem posDensityListBound_six : posDensityListBound 6 ≤ 16 :=
  (posDensityListBound_le_maxNonsingular (by omega)).trans_eq maxNonsingular_six

/-- Upper bound `L(7) ≤ 28`. -/
theorem posDensityListBound_seven : posDensityListBound 7 ≤ 28 :=
  (posDensityListBound_le_maxNonsingular (by omega)).trans_eq maxNonsingular_seven

/-- Exact values `[L(1), L(2), L(3), L(4), L(5)] = [1, 2, 3, 5, 8]`. -/
theorem posDensityListBound_list_five :
    [1, 2, 3, 4, 5].map posDensityListBound = [1, 2, 3, 5, 8] := by
  simp [posDensityListBound_one, posDensityListBound_two, posDensityListBound_three,
    posDensityListBound_four, posDensityListBound_five]

/-- Asymptotic upper bound `L(d) ≤ (c + ε) * d.choose (d / 2)` for all `ε > 0` and large `d`. -/
theorem posDensityListBound_eventually_le_add_mul_choose :
    ∀ ε > 0, ∀ᶠ d in Filter.atTop,
      (posDensityListBound d : ℝ) ≤ (basisProbLim + ε) * (d.choose (d / 2) : ℝ) := by
  intro ε hε
  have hlt := tendsto_maxNonsingular_div_choose.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [eventually_ge_atTop 1, hlt] with d hd hdiv
  have hch_pos : (0 : ℝ) < (d.choose (d / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  have hL_le : (posDensityListBound d : ℝ) ≤ (maxNonsingular d : ℝ) := by
    exact_mod_cast posDensityListBound_le_maxNonsingular hd
  exact hL_le.trans ((div_lt_iff₀ hch_pos).mp hdiv).le

/-- Asymptotic form `L(d) ≤ (c + err d) * d.choose (d / 2)` with `err d → 0`. -/
theorem exists_tendsto_zero_posDensityListBound_le :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ d ≥ 1, (posDensityListBound d : ℝ) ≤ (basisProbLim + err d) * (d.choose (d / 2) : ℝ) := by
  let err : ℕ → ℝ := fun d ↦ max 0 ((maxNonsingular d : ℝ) / (d.choose (d / 2) : ℝ) - basisProbLim)
  refine ⟨err, ?_, ?_⟩
  · have hsub : Tendsto (fun d : ℕ ↦ (maxNonsingular d : ℝ) / (d.choose (d / 2) : ℝ) - basisProbLim)
        atTop (nhds 0) := by
      simpa using tendsto_maxNonsingular_div_choose.sub (tendsto_const_nhds (x := basisProbLim))
    simpa [err] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
  · intro d hd
    have hch_pos : (0 : ℝ) < (d.choose (d / 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
    have hL_le : (posDensityListBound d : ℝ) ≤ (maxNonsingular d : ℝ) := by
      exact_mod_cast posDensityListBound_le_maxNonsingular hd
    have hdiv_le : (maxNonsingular d : ℝ) / (d.choose (d / 2) : ℝ) ≤ basisProbLim + err d := by
      have := le_max_right (0 : ℝ) ((maxNonsingular d : ℝ) / (d.choose (d / 2) : ℝ) - basisProbLim)
      linarith
    exact hL_le.trans ((div_le_iff₀ hch_pos).mp hdiv_le)

end Theorem13

/-! ### 4. Section 3 code-density bounds -/

section CodeDensityRemarks

/-- For every `n`, taking a residue class mod `6` yields a `(5, 8, n)`-code of size strictly
greater than `(c / 6) * 2^n > 0.04 * 2^n`. -/
theorem exists_isErasureListDecodable_five_eight_mod6 (n : ℕ) :
    ∃ C : Finset (Fin n → Bool), IsErasureListDecodable C 5 8 ∧
      (basisProbLim / 6) * (2 : ℝ) ^ n < (C.card : ℝ) ∧
      (0.04 : ℝ) * (2 : ℝ) ^ n < (C.card : ℝ) := by
  obtain ⟨C, q₀, _, hC_card, hC_slice⟩ := exists_mod_code_slice_sum n 6 (by omega)
  refine ⟨C, ?_, by simpa using hC_card, ?_⟩
  · rw [isErasureListDecodable_iff_forall_subcube]
    exact fun c hc ↦ (hC_slice 5 c hc).trans
      (maxNonsingular_five ▸ sum_mod_singleton_le_maxNonsingular (by omega))
  · have hlt : (0.04 : ℝ) < basisProbLim / 6 := by linarith [pointTwoEight_lt_basisProbLim]
    exact (mul_lt_mul_of_pos_right hlt (by positivity)).trans (by simpa using hC_card)

/-- For every `n`, taking a residue class mod `4` yields a `(5, 8, n)`-code of size strictly
greater than `(c / 4) * 2^n > 0.07 * 2^n`. -/
theorem exists_isErasureListDecodable_five_eight_mod4 (n : ℕ) :
    ∃ C : Finset (Fin n → Bool), IsErasureListDecodable C 5 8 ∧
      (basisProbLim / 4) * (2 : ℝ) ^ n < (C.card : ℝ) ∧
      (0.07 : ℝ) * (2 : ℝ) ^ n < (C.card : ℝ) := by
  obtain ⟨C, q₀, hq₀, hC_card, hC_slice⟩ := exists_mod_code_slice_sum n 4 (by omega)
  refine ⟨C, ?_, by simpa using hC_card, ?_⟩
  · rw [isErasureListDecodable_iff_forall_subcube]
    intro c hc
    have hle := hC_slice 5 c hc
    let r : ℕ := (4 + q₀ - c.ones.card % 4) % 4
    have hfilt : (Finset.range 6).filter (fun k ↦ (c.ones.card + k) % 4 = q₀) =
        (Finset.range 6).filter (fun k ↦ k % 4 = r) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun _ ↦ by dsimp only [r]; omega
    rw [hfilt] at hle
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have hsum_le : ∑ k ∈ (Finset.range 6).filter (fun k ↦ k % 4 = r), weightSliceCap k 5 ≤ 8 := by
      rcases hr_cases with hr0 | hr1 | hr2 | hr3
      · rw [show (Finset.range 6).filter (fun k ↦ k % 4 = r) = {0, 4} by rw [hr0]; decide,
          Finset.sum_pair (by decide), weightSliceCap_zero, weightSliceCap_of_ne_zero (by omega),
          maxNonsingularSubmatrices_sub_right (by omega) (by omega), maxNonsingularSubmatrices_one]
        omega
      · rw [show (Finset.range 6).filter (fun k ↦ k % 4 = r) = {1, 5} by rw [hr1]; decide,
          Finset.sum_pair (by decide), weightSliceCap_of_ne_zero (by omega),
          weightSliceCap_of_ne_zero (by omega), maxNonsingularSubmatrices_one]
        have h55 : maxNonsingularSubmatrices 5 5 ≤ 1 :=
          (maxNonsingularSubmatrices_le_choose 5 5).trans (by decide)
        omega
      · rw [show (Finset.range 6).filter (fun k ↦ k % 4 = r) = {2} by rw [hr2]; decide,
          Finset.sum_singleton, weightSliceCap_of_ne_zero (by omega), maxNonsingular_two_five]
      · rw [show (Finset.range 6).filter (fun k ↦ k % 4 = r) = {3} by rw [hr3]; decide,
          Finset.sum_singleton, weightSliceCap_of_ne_zero (by omega),
          maxNonsingularSubmatrices_sub_right (by omega) (by omega)]
        simp [maxNonsingular_two_five]
    exact hle.trans hsum_le
  · have hlt : (0.07 : ℝ) < basisProbLim / 4 := by linarith [pointTwoEight_lt_basisProbLim]
    exact (mul_lt_mul_of_pos_right hlt (by positivity)).trans (by simpa using hC_card)

/-- For every `n`, taking a residue class mod `3` yields a `(4, 5, n)`-code of size strictly
greater than `(c / 3) * 2^n > 0.09 * 2^n`. -/
theorem exists_isErasureListDecodable_four_five_mod3 (n : ℕ) :
    ∃ C : Finset (Fin n → Bool), IsErasureListDecodable C 4 5 ∧
      (basisProbLim / 3) * (2 : ℝ) ^ n < (C.card : ℝ) ∧
      (0.09 : ℝ) * (2 : ℝ) ^ n < (C.card : ℝ) := by
  obtain ⟨C, q₀, hq₀, hC_card, hC_slice⟩ := exists_mod_code_slice_sum n 3 (by omega)
  refine ⟨C, ?_, by simpa using hC_card, ?_⟩
  · rw [isErasureListDecodable_iff_forall_subcube]
    intro c hc
    have hle := hC_slice 4 c hc
    let r : ℕ := (3 + q₀ - c.ones.card % 3) % 3
    have hfilt : (Finset.range 5).filter (fun k ↦ (c.ones.card + k) % 3 = q₀) =
        (Finset.range 5).filter (fun k ↦ k % 3 = r) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun _ ↦ by dsimp only [r]; omega
    rw [hfilt] at hle
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hsum_le : ∑ k ∈ (Finset.range 5).filter (fun k ↦ k % 3 = r), weightSliceCap k 4 ≤ 5 := by
      rcases hr_cases with hr0 | hr1 | hr2
      · rw [show (Finset.range 5).filter (fun k ↦ k % 3 = r) = {0, 3} by rw [hr0]; decide,
          Finset.sum_pair (by decide), weightSliceCap_zero, weightSliceCap_of_ne_zero (by omega),
          maxNonsingularSubmatrices_sub_right (by omega) (by omega), maxNonsingularSubmatrices_one]
      · rw [show (Finset.range 5).filter (fun k ↦ k % 3 = r) = {1, 4} by rw [hr1]; decide,
          Finset.sum_pair (by decide), weightSliceCap_of_ne_zero (by omega),
          weightSliceCap_of_ne_zero (by omega), maxNonsingularSubmatrices_one]
        have h44 : maxNonsingularSubmatrices 4 4 ≤ 1 :=
          (maxNonsingularSubmatrices_le_choose 4 4).trans (by decide)
        omega
      · rw [show (Finset.range 5).filter (fun k ↦ k % 3 = r) = {2} by rw [hr2]; decide,
          Finset.sum_singleton, weightSliceCap_of_ne_zero (by omega)]
        exact maxNonsingular_two_four_le
    exact hle.trans hsum_le
  · have hlt : (0.09 : ℝ) < basisProbLim / 3 := by linarith [pointTwoEight_lt_basisProbLim]
    exact (mul_lt_mul_of_pos_right hlt (by positivity)).trans (by simpa using hC_card)

/-- For `4 ≤ n`, every `(4, 5, n)`-code has cardinality at most `(5 / 16) * 2^n`. -/
theorem card_le_five_sixteenths_of_isErasureListDecodable_four_five {n : ℕ} (hn : 4 ≤ n)
    {C : Finset (Fin n → Bool)} (hC : IsErasureListDecodable C 4 5) :
    (C.card : ℝ) ≤ (5 / 16 : ℝ) * (2 : ℝ) ^ n := by
  classical
  let D4 : Finset (Subcube (Fin n)) := Finset.univ.filter fun c : Subcube (Fin n) ↦ c.dim = 4
  let P : Finset ((Fin n → Bool) × Subcube (Fin n)) :=
    (C ×ˢ D4).filter fun p ↦ p.1 ∈ p.2.verts
  have hP_upper : P.card ≤ D4.card * 5 := by
    have hsum : P.card = ∑ c ∈ D4, (C.filter (· ∈ c.verts)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.card_filter _ _).symm
    rw [hsum]
    calc ∑ c ∈ D4, (C.filter (· ∈ c.verts)).card
        ≤ ∑ _c ∈ D4, 5 := Finset.sum_le_sum fun c hc ↦
            (isErasureListDecodable_iff_forall_subcube C).mp hC c (Finset.mem_filter.mp hc).2
      _ = D4.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
  have hP_lower : P.card = C.card * n.choose 4 := by
    have hsum : P.card = ∑ x ∈ C, (D4.filter (fun c ↦ x ∈ c.verts)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
    have hfiber : ∀ x : Fin n → Bool, (D4.filter (fun c ↦ x ∈ c.verts)).card = n.choose 4 := by
      intro x
      have huniv : ((Finset.univ : Finset (Fin n)).powersetCard 4).card = n.choose 4 := by simp
      rw [← huniv]
      symm
      refine Finset.card_bij (fun I _ ↦ Subcube.ofVertexFinset x I) ?_ ?_ ?_
      · intro I hI
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Subcube.dim_ofVertexFinset x I).trans (Finset.mem_powersetCard.mp hI).2⟩, ?_⟩
        rw [Subcube.mem_verts_ofVertexFinset_iff]; intro _ _; rfl
      · intro _ _ _ _ heq
        have hfree := congrArg Subcube.freeSet heq
        rw [Subcube.freeSet_ofVertexFinset, Subcube.freeSet_ofVertexFinset] at hfree
        exact Finset.coe_injective hfree
      · intro c hc
        rw [Finset.mem_filter, Finset.mem_filter] at hc
        have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
        exact ⟨hcfin.freeFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          hcfin.card_freeFinset.trans hc.1.2⟩,
          Subcube.ofVertexFinset_mem_verts_freeFinset hc.2 hcfin⟩
    rw [hsum, Finset.sum_congr rfl (fun x _ ↦ hfiber x), Finset.sum_const, smul_eq_mul]
  have hD4_card : D4.card = n.choose 4 * 2 ^ (n - 4) := by
    simpa [D4] using Subcube.card_filter_dim_eq (ι := Fin n) 4
  have hnat : C.card ≤ 5 * 2 ^ (n - 4) := by
    have hmul : n.choose 4 * C.card ≤ n.choose 4 * (5 * 2 ^ (n - 4)) := by
      calc n.choose 4 * C.card = P.card := by rw [hP_lower, mul_comm]
        _ ≤ D4.card * 5 := hP_upper
        _ = n.choose 4 * (5 * 2 ^ (n - 4)) := by rw [hD4_card]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hn)
  have hmul16 : 16 * C.card ≤ 5 * 2 ^ n := by
    have hpow : 2 ^ n = 16 * 2 ^ (n - 4) := by
      conv_lhs => rw [show n = (n - 4) + 4 by omega, pow_add]
      ring
    rw [hpow]
    calc 16 * C.card ≤ 16 * (5 * 2 ^ (n - 4)) := Nat.mul_le_mul_left 16 hnat
      _ = 5 * (16 * 2 ^ (n - 4)) := by ring
  have hreal : (16 : ℝ) * (C.card : ℝ) ≤ (5 : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast hmul16
  linarith

private lemma sum_odd_range (t : ℕ) : ∑ j ∈ Finset.range t, (2 * j + 1) = t ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih]; ring

private lemma choose_le_choose_of_le_half {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ d / 2) :
    d.choose a ≤ d.choose b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans
        (Nat.choose_le_succ_of_lt_half_left hb)

private lemma choose_half_sub_div_le_exp {d t : ℕ} (hd : 1 ≤ d) (ht : t ≤ d / 2) :
    (d.choose (d / 2 - t) : ℝ) / (d.choose (d / 2) : ℝ) ≤ Real.exp (-((t : ℝ) ^ 2) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hstep : ∀ j < t,
      (d.choose (d / 2 - (j + 1)) : ℝ) / (d.choose (d / 2 - j) : ℝ) ≤
        Real.exp (-((2 * (j : ℝ) + 1) / (d : ℝ))) := by
    intro j hj
    let k : ℕ := d / 2 - (j + 1)
    have hkj : k + 1 = d / 2 - j := by omega
    have hch_r : (d.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (d.choose k : ℝ) * ((d - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq d k
    have hch_pos : (0 : ℝ) < (d.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ d)
    have hdk_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - k)
    have hratio : (d.choose k : ℝ) / (d.choose (k + 1) : ℝ) =
        ((k + 1 : ℕ) : ℝ) / ((d - k : ℕ) : ℝ) := by
      rw [div_eq_div_iff hch_pos.ne' hdk_pos.ne']; linarith
    have hdiff : ((d - k : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = ((d - (2 * k + 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : k ≤ d), Nat.cast_sub (by omega : 2 * k + 1 ≤ d)]
      ring
    have hsub_ge : 2 * (j : ℝ) + 1 ≤ ((d - (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * j + 1 ≤ d - (2 * k + 1))
    have hdk_le : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : d - k ≤ d)
    have hfrac_ge : (2 * (j : ℝ) + 1) / (d : ℝ) ≤
        ((d - (2 * k + 1) : ℕ) : ℝ) / ((d - k : ℕ) : ℝ) :=
      (div_le_div_of_nonneg_right hsub_ge hd_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hdk_pos hdk_le)
    have h1sub : ((k + 1 : ℕ) : ℝ) / ((d - k : ℕ) : ℝ) =
        1 - ((d - (2 * k + 1) : ℕ) : ℝ) / ((d - k : ℕ) : ℝ) := by
      rw [← hdiff]; field_simp [hdk_pos.ne']; ring
    rw [← hkj, hratio, h1sub]
    calc 1 - ((d - (2 * k + 1) : ℕ) : ℝ) / ((d - k : ℕ) : ℝ)
        ≤ 1 - (2 * (j : ℝ) + 1) / (d : ℝ) := by linarith
      _ = -((2 * (j : ℝ) + 1) / (d : ℝ)) + 1 := by ring
      _ ≤ Real.exp (-((2 * (j : ℝ) + 1) / (d : ℝ))) := Real.add_one_le_exp _
  have htele : (d.choose (d / 2 - t) : ℝ) / (d.choose (d / 2) : ℝ) =
      ∏ j ∈ Finset.range t, (d.choose (d / 2 - (j + 1)) : ℝ) / (d.choose (d / 2 - j) : ℝ) := by
    clear hstep
    induction t with
    | zero =>
      have hpos : (d.choose (d / 2) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self d 2))).ne'
      simp [div_self hpos]
    | succ t ih =>
      rw [Finset.prod_range_succ, ← ih (by omega)]
      have hpos : (d.choose (d / 2 - t) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
      field_simp [hpos]
  rw [htele]
  have hprod :
      (∏ j ∈ Finset.range t, (d.choose (d / 2 - (j + 1)) : ℝ) / (d.choose (d / 2 - j) : ℝ)) ≤
        ∏ j ∈ Finset.range t, Real.exp (-((2 * (j : ℝ) + 1) / (d : ℝ))) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun j hj ↦ hstep j (Finset.mem_range.mp hj)
  have hexp_sum :
      (∏ j ∈ Finset.range t, Real.exp (-((2 * (j : ℝ) + 1) / (d : ℝ)))) =
        Real.exp (-((t : ℝ) ^ 2) / (d : ℝ)) := by
    rw [← Real.exp_sum]
    congr 1
    have hsum_r : ∑ j ∈ Finset.range t, (2 * (j : ℝ) + 1) = (t : ℝ) ^ 2 := by
      exact_mod_cast sum_odd_range t
    rw [show (∑ j ∈ Finset.range t, -((2 * (j : ℝ) + 1) / (d : ℝ))) =
        -(∑ j ∈ Finset.range t, (2 * (j : ℝ) + 1)) / (d : ℝ) by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div], hsum_r]
  exact hprod.trans_eq hexp_sum

private lemma choose_le_choose_half_mul_exp {d k t : ℕ} (hd : 1 ≤ d) (hk : k ≤ d)
    (ht : t ≤ d / 2)
    (htk : (k ≤ d / 2 ∧ t ≤ d / 2 - k) ∨ (d / 2 < k ∧ t ≤ k - (d - d / 2))) :
    (d.choose k : ℝ) ≤ (d.choose (d / 2) : ℝ) * Real.exp (-((t : ℝ) ^ 2) / (d : ℝ)) := by
  have hch_pos : (0 : ℝ) < (d.choose (d / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  have hmul_le : (d.choose (d / 2 - t) : ℝ) ≤
      (d.choose (d / 2) : ℝ) * Real.exp (-((t : ℝ) ^ 2) / (d : ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hch_pos).mp (choose_half_sub_div_le_exp hd ht)
  rcases htk with ⟨_, _⟩ | ⟨_, _⟩
  · exact (by exact_mod_cast choose_le_choose_of_le_half (by omega) (Nat.sub_le _ _) :
      (d.choose k : ℝ) ≤ (d.choose (d / 2 - t) : ℝ)).trans hmul_le
  · rw [← Nat.choose_symm hk]
    exact (by exact_mod_cast choose_le_choose_of_le_half (by omega) (Nat.sub_le _ _) :
      (d.choose (d - k) : ℝ) ≤ (d.choose (d / 2 - t) : ℝ)).trans hmul_le

private lemma sum_filter_inter_eq (S : Finset ℕ) (P : ℕ → Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ S, ∑ j ∈ Finset.range n, if k ∈ P j then f k else 0) =
      ∑ j ∈ Finset.range n, ∑ k ∈ S ∩ P j, f k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

private lemma tail_sum_block_bound {d c₀ m a q₀ : ℕ} (hd : 1 ≤ d)
    (hm_eq : m = 2 * (c₀ + 1) * (Nat.sqrt d + 1)) (hm_le : m ≤ d)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.range (d + 1)) (hS_mod : ∀ k ∈ S, (a + k) % m = q₀) :
    ∑ k ∈ S, (weightSliceCap k d : ℝ) ≤
      (maxNonsingular d : ℝ) +
        2 * (d.choose (d / 2) : ℝ) *
          ∑ j ∈ Finset.range (d + 1), (Real.exp (-((c₀ : ℝ) ^ 2))) ^ (j + 1) := by
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (by rw [hm_eq]; positivity)
  have hm_half : m / 2 = (c₀ + 1) * (Nat.sqrt d + 1) := by
    rw [hm_eq, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hm_even : m = 2 * (m / 2) := by rw [hm_half, hm_eq, mul_assoc]
  let h : ℕ := d / 2
  have hm2_le_h : m / 2 ≤ h := by omega
  let L₀ : ℕ := h - m / 2
  let R₀ : ℕ := h + m / 2
  let B₀ : Finset ℕ := Finset.Ico L₀ (L₀ + m)
  let L : ℕ → Finset ℕ := fun j ↦ Finset.Ico (L₀ - (j + 1) * m) (L₀ - j * m)
  let R : ℕ → Finset ℕ := fun j ↦ Finset.Ico (R₀ + j * m) (R₀ + (j + 1) * m)
  have hLR₀ : L₀ + m = R₀ := by omega
  have hcover : ∀ k ∈ S, k ∈ B₀ ∨ (∃ j ∈ Finset.range (d + 1), k ∈ L j) ∨
      (∃ j ∈ Finset.range (d + 1), k ∈ R j) := by
    intro k hk
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS_sub hk))
    by_cases h1 : k < L₀
    · right; left
      let j := (L₀ - 1 - k) / m; let rem := (L₀ - 1 - k) % m
      have hdiv : L₀ - 1 - k = m * j + rem := (Nat.div_add_mod _ _).symm
      have hrem : rem < m := Nat.mod_lt _ hm_pos
      have hjm : j * m = m * j := mul_comm j m
      have hj1m : (j + 1) * m = m * j + m := by ring
      have hj_le : j ≤ L₀ - 1 - k := Nat.div_le_self _ _
      exact ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · by_cases h2 : k < R₀
      · left; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · right; right
        let j := (k - R₀) / m; let rem := (k - R₀) % m
        have hdiv : k - R₀ = m * j + rem := (Nat.div_add_mod _ _).symm
        have hrem : rem < m := Nat.mod_lt _ hm_pos
        have hjm : j * m = m * j := mul_comm j m
        have hj1m : (j + 1) * m = m * j + m := by ring
        have hj_le : j ≤ k - R₀ := Nat.div_le_self _ _
        exact ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  let f : ℕ → ℝ := fun k ↦ (weightSliceCap k d : ℝ)
  have hpt : ∀ k ∈ S, f k ≤ (if k ∈ B₀ then f k else 0) +
      (∑ j ∈ Finset.range (d + 1), if k ∈ L j then f k else 0) +
      (∑ j ∈ Finset.range (d + 1), if k ∈ R j then f k else 0) := by
    intro k hk
    have hb : 0 ≤ if k ∈ B₀ then f k else 0 := by split_ifs <;> positivity
    have hl : 0 ≤ ∑ j ∈ Finset.range (d + 1), if k ∈ L j then f k else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hr : 0 ≤ ∑ j ∈ Finset.range (d + 1), if k ∈ R j then f k else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    rcases hcover k hk with hB | ⟨j, hj, hL⟩ | ⟨j, hj, hR⟩
    · rw [ite_eq_left hB]; linarith
    · have hs := Finset.single_le_sum (f := fun j' ↦ if k ∈ L j' then f k else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) hj
      rw [ite_eq_left hL] at hs; linarith
    · have hs := Finset.single_le_sum (f := fun j' ↦ if k ∈ R j' then f k else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) hj
      rw [ite_eq_left hR] at hs; linarith
  have hsum_split : ∑ k ∈ S, f k ≤ (∑ k ∈ S ∩ B₀, f k) +
      (∑ j ∈ Finset.range (d + 1), ∑ k ∈ S ∩ L j, f k) +
      (∑ j ∈ Finset.range (d + 1), ∑ k ∈ S ∩ R j, f k) := by
    calc ∑ k ∈ S, f k
        ≤ ∑ k ∈ S, ((if k ∈ B₀ then f k else 0) +
            (∑ j ∈ Finset.range (d + 1), if k ∈ L j then f k else 0) +
            (∑ j ∈ Finset.range (d + 1), if k ∈ R j then f k else 0)) := Finset.sum_le_sum hpt
      _ = (∑ k ∈ S ∩ B₀, f k) + (∑ j ∈ Finset.range (d + 1), ∑ k ∈ S ∩ L j, f k) +
            (∑ j ∈ Finset.range (d + 1), ∑ k ∈ S ∩ R j, f k) := by
          simp only [Finset.sum_add_distrib]
          rw [← sum_filter_inter_eq S L f (d + 1), ← sum_filter_inter_eq S R f (d + 1),
            ← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have hIco_card : ∀ u v : ℕ, v - u ≤ m → (S ∩ Finset.Ico u v).card ≤ 1 := fun u v huv ↦ by
    have hsub : S ∩ Finset.Ico u v ⊆ (Finset.Ico u v).filter (fun k ↦ (a + k) % m = q₀) :=
      fun k hk ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_inter.mp hk).2, hS_mod k (Finset.mem_inter.mp hk).1⟩
    exact (Finset.card_le_card hsub).trans (mod_card_eq_le_one hm_pos huv)
  have hB_le : ∑ k ∈ S ∩ B₀, f k ≤ (maxNonsingular d : ℝ) := by
    have hcard : (S ∩ B₀).card ≤ 1 := hIco_card L₀ (L₀ + m) (by omega)
    by_cases hne : (S ∩ B₀).Nonempty
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
      have hk₀_S : k₀ ∈ S := (Finset.mem_inter.mp (hk₀ ▸ Finset.mem_singleton_self k₀)).1
      have hk₀_le : k₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS_sub hk₀_S))
      rw [hk₀, Finset.sum_singleton]; dsimp only [f]
      exact_mod_cast weightSliceCap_le_maxNonsingular hd hk₀_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  let r : ℝ := Real.exp (-((c₀ : ℝ) ^ 2))
  have hterm_exp : ∀ j t : ℕ, (j + 1) * c₀ * (Nat.sqrt d + 1) ≤ t →
      Real.exp (-((t : ℝ) ^ 2) / (d : ℝ)) ≤ r ^ (j + 1) := by
    intro j t hjt
    have hsq_d : (d : ℝ) ≤ (Nat.sqrt d + 1 : ℝ) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' d).le
    have hs_pos : (0 : ℝ) < (Nat.sqrt d + 1 : ℝ) ^ 2 := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hjt_r : ((j + 1 : ℕ) : ℝ) * (c₀ : ℝ) * (Nat.sqrt d + 1 : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast hjt
    have hsq_t : ((j + 1 : ℕ) : ℝ) ^ 2 * (c₀ : ℝ) ^ 2 * (Nat.sqrt d + 1 : ℝ) ^ 2 ≤
        (t : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hjt_r; nlinarith
    have hj_le_sq : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    have hdiv_ge : ((j + 1 : ℕ) : ℝ) * (c₀ : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 / (d : ℝ) := by
      calc ((j + 1 : ℕ) : ℝ) * (c₀ : ℝ) ^ 2
          ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * (c₀ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hj_le_sq (by positivity)
        _ = ((j + 1 : ℕ) : ℝ) ^ 2 * (c₀ : ℝ) ^ 2 * (Nat.sqrt d + 1 : ℝ) ^ 2 /
              (Nat.sqrt d + 1 : ℝ) ^ 2 := by field_simp [hs_pos.ne']
        _ ≤ (t : ℝ) ^ 2 / (Nat.sqrt d + 1 : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq_t hs_pos.le
        _ ≤ (t : ℝ) ^ 2 / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hd_pos hsq_d
    calc Real.exp (-((t : ℝ) ^ 2) / (d : ℝ))
        ≤ Real.exp (-(((j + 1 : ℕ) : ℝ) * (c₀ : ℝ) ^ 2)) := by
          rw [Real.exp_le_exp, neg_div]; linarith
      _ = r ^ (j + 1) := by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hmul_half_le : ∀ j : ℕ, (j + 1) * (m / 2) ≤ m / 2 + j * m := fun j ↦ by
    calc (j + 1) * (m / 2) = m / 2 + j * (m / 2) := by ring
      _ ≤ m / 2 + j * (2 * (m / 2)) := by gcongr; omega
      _ = m / 2 + j * m := by rw [← hm_even]
  have hL_le : ∀ j ∈ Finset.range (d + 1),
      ∑ k ∈ S ∩ L j, f k ≤ (d.choose (d / 2) : ℝ) * r ^ (j + 1) := by
    intro j _
    have hj1 : (j + 1) * m = j * m + m := by ring
    have hcard : (S ∩ L j).card ≤ 1 := hIco_card (L₀ - (j + 1) * m) (L₀ - j * m) (by omega)
    by_cases hne : (S ∩ L j).Nonempty
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
      have hk₀_int := Finset.mem_inter.mp (hk₀ ▸ Finset.mem_singleton_self k₀)
      have hk₀_le : k₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS_sub hk₀_int.1))
      have hk₀_L := Finset.mem_Ico.mp hk₀_int.2
      let t : ℕ := (j + 1) * c₀ * (Nat.sqrt d + 1)
      have ht_le_left : t ≤ d / 2 - k₀ := by
        have h1 : t ≤ (j + 1) * (m / 2) := by
          calc t = (j + 1) * c₀ * (Nat.sqrt d + 1) := rfl
            _ ≤ (j + 1) * (c₀ + 1) * (Nat.sqrt d + 1) := by gcongr; omega
            _ = (j + 1) * (m / 2) := by rw [mul_assoc, ← hm_half]
        have h2 := h1.trans (hmul_half_le j)
        omega
      have hcap : f k₀ ≤ (d.choose k₀ : ℝ) := by
        dsimp only [f]; exact_mod_cast weightSliceCap_le_choose k₀ d
      have hexp := choose_le_choose_half_mul_exp hd hk₀_le (ht_le_left.trans (Nat.sub_le _ _))
        (Or.inl ⟨by omega, ht_le_left⟩)
      rw [hk₀, Finset.sum_singleton]
      exact hcap.trans (hexp.trans
        (mul_le_mul_of_nonneg_left (hterm_exp j t le_rfl) (by positivity)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hR_le : ∀ j ∈ Finset.range (d + 1),
      ∑ k ∈ S ∩ R j, f k ≤ (d.choose (d / 2) : ℝ) * r ^ (j + 1) := by
    intro j _
    have hj1 : (j + 1) * m = j * m + m := by ring
    have hcard : (S ∩ R j).card ≤ 1 := hIco_card (R₀ + j * m) (R₀ + (j + 1) * m) (by omega)
    by_cases hne : (S ∩ R j).Nonempty
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
      have hk₀_int := Finset.mem_inter.mp (hk₀ ▸ Finset.mem_singleton_self k₀)
      have hk₀_le : k₀ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS_sub hk₀_int.1))
      have hk₀_R := Finset.mem_Ico.mp hk₀_int.2
      let t : ℕ := (j + 1) * c₀ * (Nat.sqrt d + 1)
      have hm2_pos : 1 ≤ m / 2 := Nat.succ_le_of_lt (by rw [hm_half]; positivity)
      have ht_le_diff : t + 1 ≤ m / 2 + j * m := by
        have h1 : 1 ≤ (j + 1) * (Nat.sqrt d + 1) := Nat.succ_le_of_lt (by positivity)
        have h2 : t + (j + 1) * (Nat.sqrt d + 1) = (j + 1) * (m / 2) := by
          dsimp only [t]; rw [hm_half]; ring
        exact (h2 ▸ Nat.add_le_add_left h1 t).trans (hmul_half_le j)
      have hcap : f k₀ ≤ (d.choose k₀ : ℝ) := by
        dsimp only [f]; exact_mod_cast weightSliceCap_le_choose k₀ d
      have hexp := choose_le_choose_half_mul_exp (t := t) hd hk₀_le (by omega)
        (Or.inr ⟨by omega, by omega⟩)
      rw [hk₀, Finset.sum_singleton]
      exact hcap.trans (hexp.trans
        (mul_le_mul_of_nonneg_left (hterm_exp j t le_rfl) (by positivity)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hsum_L : (∑ j ∈ Finset.range (d + 1), ∑ k ∈ S ∩ L j, f k) ≤
      (d.choose (d / 2) : ℝ) * ∑ j ∈ Finset.range (d + 1), r ^ (j + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hL_le
  have hsum_R : (∑ j ∈ Finset.range (d + 1), ∑ k ∈ S ∩ R j, f k) ≤
      (d.choose (d / 2) : ℝ) * ∑ j ∈ Finset.range (d + 1), r ^ (j + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hR_le
  linarith

/-- For every `ε > 0`, there exist `b ≥ 1` and `D₀` such that for all `d ≥ D₀` and all `n`,
there is a `(d, ⌊(c + ε) * d.choose (d / 2)⌋₊, n)`-code of cardinality strictly greater than
`(c / (b * (Nat.sqrt d + 1))) * 2^n`. -/
theorem exists_code_subcube_le_add_choose_half {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ n : ℕ,
      ∃ C : Finset (Fin n → Bool),
        (basisProbLim / ((b * (Nat.sqrt d + 1) : ℕ) : ℝ)) * (2 : ℝ) ^ n < (C.card : ℝ) ∧
          IsErasureListDecodable C d ⌊(basisProbLim + ε) * (d.choose (d / 2) : ℝ)⌋₊ := by
  have htend_half : Tendsto (fun c₀ : ℕ ↦ 3 * (1 / 2 : ℝ) ^ c₀) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_c₀ := htend_half.eventually_lt_const (by positivity : (0 : ℝ) < ε / 2)
  rw [eventually_atTop] at hev_c₀
  obtain ⟨c₁, hc₁⟩ := hev_c₀
  let c₀ : ℕ := max c₁ 2
  have hc₀_ge2 : 2 ≤ c₀ := le_max_right c₁ 2
  have hc₀_eps : 3 * (1 / 2 : ℝ) ^ c₀ ≤ ε / 2 := (hc₁ c₀ (le_max_left c₁ 2)).le
  let b : ℕ := 2 * (c₀ + 1)
  have hdiv := tendsto_maxNonsingular_div_choose.eventually_lt_const
    (lt_add_of_pos_right basisProbLim (by positivity : 0 < ε / 2))
  rw [eventually_atTop] at hdiv
  obtain ⟨D₁, hD₁⟩ := hdiv
  let D₀ : ℕ := max D₁ (max 1 ((4 * (c₀ + 1)) ^ 2))
  refine ⟨b, by dsimp only [b]; omega, D₀, fun d hd n ↦ ?_⟩
  have hd1 : 1 ≤ d := (le_max_left _ _).trans ((le_max_right D₁ _).trans hd)
  have hd_sq : (4 * (c₀ + 1)) ^ 2 ≤ d := (le_max_right _ _).trans ((le_max_right D₁ _).trans hd)
  have hd_D1 : D₁ ≤ d := (le_max_left D₁ _).trans hd
  let m : ℕ := b * (Nat.sqrt d + 1)
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (by dsimp only [m, b]; positivity)
  have hm_le : m ≤ d := by
    have hsqrt_ge : 4 * (c₀ + 1) ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by simpa [sq] using hd_sq)
    have hsqrt_pos : 1 ≤ Nat.sqrt d := by omega
    have hsqrt_le : Nat.sqrt d + 1 ≤ 2 * Nat.sqrt d := by omega
    calc m = 2 * (c₀ + 1) * (Nat.sqrt d + 1) := rfl
      _ ≤ 2 * (c₀ + 1) * (2 * Nat.sqrt d) := Nat.mul_le_mul_left _ hsqrt_le
      _ = (4 * (c₀ + 1)) * Nat.sqrt d := by ring
      _ ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul_right _ hsqrt_ge
      _ ≤ d := Nat.sqrt_le d
  obtain ⟨C, q₀, hq₀, hC_card, hC_slice⟩ := exists_mod_code_slice_sum n m hm_pos
  refine ⟨C, by simpa [m] using hC_card, ?_⟩
  rw [isErasureListDecodable_iff_forall_subcube]
  intro c hc
  have hle_slice := hC_slice d c hc
  let S := (Finset.range (d + 1)).filter (fun k ↦ (c.ones.card + k) % m = q₀)
  have htail := tail_sum_block_bound hd1 rfl hm_le S (Finset.filter_subset _ _)
    (fun k hk ↦ (Finset.mem_filter.mp hk).2)
  let r : ℝ := Real.exp (-((c₀ : ℝ) ^ 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le_pow : r ≤ (1 / 2 : ℝ) ^ c₀ := by
    have hc₀_sq : (c₀ : ℝ) ≤ (c₀ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ c₀)
      nlinarith
    calc r ≤ Real.exp (-(c₀ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1)) ^ c₀ := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ c₀ := by gcongr; exact Real.exp_neg_one_lt_half.le
  have hr_le_quarter : r ≤ 1 / 4 := by
    have hpow4 : (1 / 2 : ℝ) ^ c₀ ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc₀_ge2
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have hr_lt1 : r < 1 := by linarith
  have hgeom : ∑ j ∈ Finset.range (d + 1), r ^ (j + 1) ≤ r / (1 - r) := by
    have hpull : ∑ j ∈ Finset.range (d + 1), r ^ (j + 1) =
        r * ∑ j ∈ Finset.range (d + 1), r ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, geom_sum_eq hr_lt1.ne]
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hrn : 0 ≤ r ^ (d + 1) := by positivity
    calc r * ((r ^ (d + 1) - 1) / (r - 1))
        = r * ((1 - r ^ (d + 1)) / (1 - r)) := by
          congr 1; field_simp [h1r.ne', sub_ne_zero.mpr hr_lt1.ne]; ring
      _ ≤ r * (1 / (1 - r)) := by gcongr; linarith
      _ = r / (1 - r) := by ring
  have h2geom : 2 * ∑ j ∈ Finset.range (d + 1), r ^ (j + 1) ≤ ε / 2 := by
    have h1r : (3 / 4 : ℝ) ≤ 1 - r := by linarith
    calc 2 * ∑ j ∈ Finset.range (d + 1), r ^ (j + 1)
        ≤ 2 * (r / (1 - r)) := by gcongr
      _ ≤ 2 * (r / (3 / 4)) := by gcongr
      _ ≤ 3 * r := by linarith
      _ ≤ 3 * (1 / 2 : ℝ) ^ c₀ := by gcongr
      _ ≤ ε / 2 := hc₀_eps
  have hch_pos : (0 : ℝ) < (d.choose (d / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  have hB_le : (maxNonsingular d : ℝ) ≤ (basisProbLim + ε / 2) * (d.choose (d / 2) : ℝ) :=
    ((div_lt_iff₀ hch_pos).mp (hD₁ d hd_D1)).le
  have hsum_real : ((∑ k ∈ S, weightSliceCap k d : ℕ) : ℝ) ≤
      (basisProbLim + ε) * (d.choose (d / 2) : ℝ) := by
    have hcast : ((∑ k ∈ S, weightSliceCap k d : ℕ) : ℝ) = ∑ k ∈ S, (weightSliceCap k d : ℝ) := by
      push_cast; rfl
    rw [hcast]
    calc ∑ k ∈ S, (weightSliceCap k d : ℝ)
        ≤ (maxNonsingular d : ℝ) +
            2 * (d.choose (d / 2) : ℝ) * ∑ j ∈ Finset.range (d + 1), r ^ (j + 1) := htail
      _ = (maxNonsingular d : ℝ) +
            (d.choose (d / 2) : ℝ) * (2 * ∑ j ∈ Finset.range (d + 1), r ^ (j + 1)) := by ring
      _ ≤ (basisProbLim + ε / 2) * (d.choose (d / 2) : ℝ) +
            (d.choose (d / 2) : ℝ) * (ε / 2) := by gcongr
      _ = (basisProbLim + ε) * (d.choose (d / 2) : ℝ) := by ring
  exact hle_slice.trans (Nat.le_floor hsum_real)

end CodeDensityRemarks

end Papers.arxiv_2403_16319
