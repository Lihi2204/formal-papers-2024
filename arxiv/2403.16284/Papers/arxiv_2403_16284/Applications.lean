module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16284.Basic
public import Papers.arxiv_2403_16284.Structural
public import Papers.arxiv_2403_16284.SequenceConstructions
public import Papers.arxiv_2403_16284.DivisorConstructions
public import Papers.arxiv_2403_16284.ClassicalSEDF
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Data.Nat.PadicValNat
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Section 7: Applications in Communications and Cryptography

This file formalizes Section 7 (`main.tex:967-1064`) of Huczynska
and Hume (`arXiv:2403.16284`), covering:

- **Constant-weight optical orthogonal codes (OOCs, `main.tex:971-996`)**:
  `IsCWOOC`, `isCWOOC_iff_finsets`, `isCWOOC_iff_addDiffCount`, `prop_optimalOOC`
  (`\label{prop:optimalOOC}`, Johnson-type lower bound `w^2 ≤ v * λ_c` and PSEDF equality
  characterization), and `thm_general_psedf_optimalOOC`.
- **Variable-weight optical orthogonal codes (VW-OOCs, `main.tex:1001-1035`)**:
  `IsVWOOC`, `isNonDisjointGPSEDF_isVWOOC`, `thm_vw` (`\label{thm:VW}`),
  `thm_vw_not_gpsedf_of_gcd_gt_one`, `example_vw_prime_prod`, and `example_vw_30`.
- **Shift-invariant protocol sequences and Zhang–Shum–Wong (`main.tex:1037-1059`)**:
  `dutyFactor`, `IsMinimalCommonPeriod`, `kWiseCrossCorr`, `kWiseNormCrossCorr`,
  `IsShiftInvariant`, `IsPairwiseSI`, `IsCompletelySI`, self-contained DFT + cyclotomic +
  ultrametric proof of `pairwiseSI_primePow_completelySI` and `thm_duty` (`\label{thm:duty}`),
  `cor_powers_i_completelySI`, and `example_zsw_30`.
- **Strong circular external difference families (SCEDFs, `main.tex:1062`)**:
  `thm_classical_sedf_to_scedf_two`, `thm_nondisjoint_psedf_to_scedf`, and
  `cor_nondisjoint_scedf_exists` (contrasted with
  `Finset.IsStrongCircularEDF.not_exists_of_addCommGroup`).
-/

namespace Papers.arxiv_2403_16284

open Finset

section PrivateHelpers

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma card_inter_image_add_eq_addDiffCount {v : ℕ} (A B : Finset (ZMod v))
    (δ : ZMod v) :
    #(A ∩ B.image (· + δ)) = Finset.addDiffCount A B δ := by
  rw [Finset.addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun x _ ↦ (x, x - δ)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_inter, Finset.mem_image] at hx
    rcases hx with ⟨hxA, y, hyB, hy⟩
    have hy_eq : x - δ = y := sub_eq_iff_eq_add.mpr hy.symm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hxA, hy_eq ▸ hyB⟩, sub_sub_cancel x δ⟩
  · intro x₁ _ x₂ _ heq
    exact (Prod.ext_iff.mp heq).1
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hxA, hyB⟩, hxy⟩
    refine ⟨x, Finset.mem_inter.mpr ⟨hxA, Finset.mem_image.mpr ⟨y, hyB, ?_⟩⟩, ?_⟩
    · exact (eq_add_of_sub_eq' hxy).symm
    · exact Prod.ext rfl (sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq' hxy))

private lemma exists_ne_pair_of_two_le {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j := by
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨j, hij⟩ := exists_ne i
  exact ⟨j, i, hij⟩

private lemma addDiffCount_sum_univ_const {v : ℕ} [NeZero v] (A B : Finset (ZMod v)) :
    (∑ δ : ZMod v, Finset.addDiffCount A B δ) = #A * #B :=
  Finset.sum_addDiffCount A B

private lemma zmod_zmultiples_iff_exists_mul {v a : ℕ} [NeZero v] (ha : a ∣ v) (t : ZMod v) :
    (t ∈ AddSubgroup.zmultiples (a : ZMod v)) ↔
      ∃ l < v / a, t = ((l * a : ℕ) : ZMod v) := by
  have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha (NeZero.pos v)
  rw [mem_zmultiples_natCast_iff_dvd ha]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_, ?_⟩
    · have hlt : l * a < (v / a) * a := by
        rw [Nat.div_mul_cancel ha, ← mul_comm a l, ← hl]
        exact ZMod.val_lt t
      exact Nat.lt_of_mul_lt_mul_right hlt
    · conv_lhs => rw [← ZMod.natCast_zmod_val t, hl, mul_comm]
  · rintro ⟨l, hl, rfl⟩
    have hlt : l * a < v := by
      calc l * a < (v / a) * a := Nat.mul_lt_mul_of_pos_right hl ha_pos
        _ = v := Nat.div_mul_cancel ha
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact dvd_mul_left a l

private lemma addDiffCount_zmultiples_div_self {v a : ℕ} [NeZero v] (ha : a ∣ v)
    (δ : ZMod v) :
    Finset.addDiffCount
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod v)))
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a : ZMod v))) δ =
      if δ ∈ AddSubgroup.zmultiples (a : ZMod v) then v / a else 0 := by
  classical
  let H := AddSubgroup.zmultiples (a : ZMod v)
  let Ha := Finset.univ.filter (· ∈ H)
  have hcard : #Ha = v / a := by
    rw [card_filter_addSubgroup]; exact card_zmultiples_of_dvd ha
  split_ifs with hδ
  · have hbij : (Ha ×ˢ Ha).filter (fun p ↦ p.1 - p.2 = δ) =
        Ha.map ⟨fun y ↦ (δ + y, y), fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_map, Prod.ext_iff, Ha]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨y, hy, (eq_add_of_sub_eq hxy).symm, rfl⟩
      · rintro ⟨y', hy', rfl, rfl⟩
        exact ⟨⟨H.add_mem hδ hy', hy'⟩, add_sub_cancel_right δ y'⟩
    rw [Finset.addDiffCount_eq_card_filter_sub, hbij, Finset.card_map, hcard]
  · rw [Finset.addDiffCount_eq_card_filter_sub, Finset.card_eq_zero]
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy heq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hxy
    exact hδ (heq ▸ H.sub_mem hxy.1.2 hxy.2.2)

private lemma lcm_div_distinct_primes {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    {i j : Fin m} (hij : i ≠ j) :
    let v := ∏ r : Fin m, p r
    Nat.lcm (v / p i) (v / p j) = v := by
  intro v
  have hi_dvd : v / p i ∣ v := Nat.div_dvd_of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  have hj_dvd : v / p j ∣ v := Nat.div_dvd_of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ j))
  have hlcm_dvd : Nat.lcm (v / p i) (v / p j) ∣ v := Nat.lcm_dvd hi_dvd hj_dvd
  have hvi : p i * (v / p i) = v :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  have hvj : p j * (v / p j) = v :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p (Finset.mem_univ j))
  have hva_pos : 0 < v / p j := Nat.div_pos
    (Nat.le_of_dvd (Finset.prod_pos fun r _ ↦ (hp r).pos)
      (Finset.dvd_prod_of_mem p (Finset.mem_univ j))) (hp j).pos
  obtain ⟨t, ht⟩ := Nat.dvd_lcm_right (v / p i) (v / p j)
  have ht_dvd : t ∣ p j := by
    obtain ⟨c, hc⟩ := hlcm_dvd
    have hmul : (v / p j) * (t * c) = (v / p j) * p j := by
      calc (v / p j) * (t * c) = ((v / p j) * t) * c := by ring
        _ = Nat.lcm (v / p i) (v / p j) * c := by rw [← ht]
        _ = v := hc.symm
        _ = p j * (v / p j) := hvj.symm
        _ = (v / p j) * p j := mul_comm _ _
    exact ⟨c, (Nat.eq_of_mul_eq_mul_left hva_pos hmul).symm⟩
  rcases (hp j).eq_one_or_self_of_dvd t ht_dvd with rfl | rfl
  · exfalso
    rw [mul_one] at ht
    have hdiv : v / p i ∣ v / p j := ht ▸ Nat.dvd_lcm_left (v / p i) (v / p j)
    obtain ⟨u, hu⟩ := hdiv
    have hpi : p i * (v / p i) = (p j * u) * (v / p i) := by
      calc p i * (v / p i) = v := hvi
        _ = p j * (v / p j) := hvj.symm
        _ = p j * ((v / p i) * u) := by rw [hu]
        _ = (p j * u) * (v / p i) := by ring
    have hvi_pos : 0 < v / p i := Nat.div_pos
      (Nat.le_of_dvd (Finset.prod_pos fun r _ ↦ (hp r).pos)
        (Finset.dvd_prod_of_mem p (Finset.mem_univ i))) (hp i).pos
    have hpu : p i = p j * u := Nat.eq_of_mul_eq_mul_right hvi_pos hpi
    rcases (hp i).eq_one_or_self_of_dvd (p j) ⟨u, hpu⟩ with h1 | heq
    · exact (hp j).ne_one h1
    · exact hij (hinj heq.symm)
  · rw [ht, mul_comm, hvj]

end PrivateHelpers

public section

/-! ### Constant-Weight Optical Orthogonal Codes (`def:CWOOC`, `prop:optimalOOC`) -/

section ConstantWeightOOC

/-- A family `C : ι → ZMod v → ℕ` of `N` binary sequences of length `v` and weight `w` is a
constant-weight `(v, w, lamA, lamC)`-OOC of size `N` (`\label{def:CWOOC}`, `main.tex:974-980`) if
all non-zero autocorrelations are at most `lamA` and all pairwise cross-correlations are at most
`lamC`. -/
def IsCWOOC {ι : Type*} [Fintype ι] (v N w lamA lamC : ℕ) [NeZero v]
    (C : ι → ZMod v → ℕ) : Prop :=
  2 ≤ v ∧ 1 ≤ N ∧ 1 ≤ w ∧ Fintype.card ι = N ∧
    (∀ i : ι, IsBinarySeq (C i) ∧ seqWeight (C i) = w) ∧
    (∀ i : ι, ∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (C i) (C i) δ ≤ lamA) ∧
    (∀ ⦃i j : ι⦄, i ≠ j → ∀ δ : ZMod v, seqCrossCorr (C i) (C j) δ ≤ lamC)

theorem isCWOOC_def {ι : Type*} [Fintype ι] (v N w lamA lamC : ℕ) [NeZero v]
    (C : ι → ZMod v → ℕ) :
    IsCWOOC v N w lamA lamC C = (2 ≤ v ∧ 1 ≤ N ∧ 1 ≤ w ∧ Fintype.card ι = N ∧
      (∀ i : ι, IsBinarySeq (C i) ∧ seqWeight (C i) = w) ∧
      (∀ i : ι, ∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (C i) (C i) δ ≤ lamA) ∧
      (∀ ⦃i j : ι⦄, i ≠ j → ∀ δ : ZMod v, seqCrossCorr (C i) (C j) δ ≤ lamC)) := by
  rfl

@[simp]
theorem isCWOOC_iff {ι : Type*} [Fintype ι] {v N w lamA lamC : ℕ} [NeZero v]
    {C : ι → ZMod v → ℕ} :
    IsCWOOC v N w lamA lamC C ↔ 2 ≤ v ∧ 1 ≤ N ∧ 1 ≤ w ∧ Fintype.card ι = N ∧
      (∀ i : ι, IsBinarySeq (C i) ∧ seqWeight (C i) = w) ∧
      (∀ i : ι, ∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (C i) (C i) δ ≤ lamA) ∧
      (∀ ⦃i j : ι⦄, i ≠ j → ∀ δ : ZMod v, seqCrossCorr (C i) (C j) δ ≤ lamC) := by
  rfl

/-- Subset intersection characterization of `IsCWOOC` (`main.tex:983-988`): for binary sequences
`C i` corresponding to subsets `A i = finsetOfSeq (C i) ⊆ ZMod v`, autocorrelation `≤ lamA` and
cross-correlation `≤ lamC` correspond to `|A i ∩ (A i + δ)| ≤ lamA` (`δ ≠ 0`) and
`|A i ∩ (A j + δ)| ≤ lamC` (`i ≠ j`, all `δ`). -/
theorem isCWOOC_iff_finsets {ι : Type*} [Fintype ι] {v N w lamA lamC : ℕ} [NeZero v]
    {C : ι → ZMod v → ℕ} (hbin : ∀ i : ι, IsBinarySeq (C i)) :
    let A : ι → Finset (ZMod v) := fun i ↦ finsetOfSeq (C i)
    IsCWOOC v N w lamA lamC C ↔
      2 ≤ v ∧ 1 ≤ N ∧ 1 ≤ w ∧ Fintype.card ι = N ∧
        (∀ i : ι, #(A i) = w) ∧
        (∀ i : ι, ∀ δ : ZMod v, δ ≠ 0 → #(A i ∩ (A i).image (· + δ)) ≤ lamA) ∧
        (∀ ⦃i j : ι⦄, i ≠ j → ∀ δ : ZMod v, #(A i ∩ (A j).image (· + δ)) ≤ lamC) := by
  intro A
  have hwt : ∀ i : ι, seqWeight (C i) = #(A i) := fun i ↦ (card_finsetOfSeq (hbin i)).symm
  have hauto : ∀ i : ι, (∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (C i) (C i) δ ≤ lamA) ↔
      ∀ δ : ZMod v, δ ≠ 0 → #(A i ∩ (A i).image (· + δ)) ≤ lamA := fun i ↦ by
    refine forall_congr' fun δ ↦ ?_
    rw [card_inter_image_add_eq_addDiffCount, (thm_bin_seq_sets (hbin i) (hbin i)).1 δ]
  have hcross : (∀ ⦃i j : ι⦄, i ≠ j → ∀ δ : ZMod v, seqCrossCorr (C i) (C j) δ ≤ lamC) ↔
      (∀ ⦃i j : ι⦄, i ≠ j → ∀ δ : ZMod v, #(A i ∩ (A j).image (· + δ)) ≤ lamC) := by
    constructor
    · intro h i j hij δ
      rw [card_inter_image_add_eq_addDiffCount,
        ← (thm_bin_seq_sets (hbin j) (hbin i)).1 δ]
      exact h hij.symm δ
    · intro h i j hij δ
      rw [(thm_bin_seq_sets (hbin i) (hbin j)).1 δ,
        ← card_inter_image_add_eq_addDiffCount]
      exact h hij.symm δ
  rw [isCWOOC_iff]
  simp only [hbin, true_and, hwt, hauto, hcross]

/-- Difference-multiplicity characterization of `IsCWOOC` (`main.tex:985-989`): equivalently
stated in terms of `Finset.addDiffCount (A i) (A j) δ`. -/
theorem isCWOOC_iff_addDiffCount {ι : Type*} [Fintype ι] {v N w lamA lamC : ℕ} [NeZero v]
    {C : ι → ZMod v → ℕ} (hbin : ∀ i : ι, IsBinarySeq (C i)) :
    let A : ι → Finset (ZMod v) := fun i ↦ finsetOfSeq (C i)
    IsCWOOC v N w lamA lamC C ↔
      2 ≤ v ∧ 1 ≤ N ∧ 1 ≤ w ∧ Fintype.card ι = N ∧
        (∀ i : ι, #(A i) = w) ∧
        (∀ i : ι, ∀ δ : ZMod v, δ ≠ 0 → Finset.addDiffCount (A i) (A i) δ ≤ lamA) ∧
        (∀ ⦃i j : ι⦄, i ≠ j → ∀ δ : ZMod v, Finset.addDiffCount (A i) (A j) δ ≤ lamC) := by
  simpa only [card_inter_image_add_eq_addDiffCount] using isCWOOC_iff_finsets hbin

/-- Proposition (`\label{prop:optimalOOC}`, `main.tex:991-994`, Huczynska–Ng): if `C` is a
`(v, w, lamA, lamC)`-OOC of size `N ≥ 2`, then `lamC ≥ w^2 / v`; moreover, meeting equality
`v * lamC = w^2` implies that `fun i ↦ finsetOfSeq (C i)` is a non-disjoint `(v, N, w, lamC)`-PSEDF
in `ZMod v`. -/
theorem prop_optimalOOC {ι : Type*} [Fintype ι] {v N w lamA lamC : ℕ} [NeZero v]
    {C : ι → ZMod v → ℕ} (hC : IsCWOOC v N w lamA lamC C) (hN : 2 ≤ N) :
    w ^ 2 ≤ v * lamC ∧ (w : ℚ) ^ 2 / (v : ℚ) ≤ (lamC : ℚ) ∧
      (v * lamC = w ^ 2 → IsNonDisjointPSEDF v N w lamC (fun i ↦ finsetOfSeq (C i))) := by
  rcases isCWOOC_iff.mp hC with ⟨hv2, _, _, hcard_ι, hwt, _, hcross⟩
  let A : ι → Finset (ZMod v) := fun i ↦ finsetOfSeq (C i)
  have hA_card : ∀ i : ι, #(A i) = w := fun i ↦ by
    rw [card_finsetOfSeq (hwt i).1, (hwt i).2]
  have hsum_pair : ∀ ⦃i j : ι⦄, i ≠ j →
      (∑ δ : ZMod v, seqCrossCorr (C i) (C j) δ) = w ^ 2 := fun i j _ ↦ by
    have h1 : ∀ δ : ZMod v, seqCrossCorr (C i) (C j) δ = Finset.addDiffCount (A j) (A i) δ :=
      (thm_bin_seq_sets (hwt i).1 (hwt j).1).1
    rw [Finset.sum_congr rfl fun δ _ ↦ h1 δ, addDiffCount_sum_univ_const, hA_card j, hA_card i,
      sq]
  obtain ⟨i₀, j₀, hij₀⟩ := exists_ne_pair_of_two_le (hcard_ι ▸ hN)
  have hbound : w ^ 2 ≤ v * lamC := by
    calc w ^ 2 = ∑ δ : ZMod v, seqCrossCorr (C i₀) (C j₀) δ := (hsum_pair hij₀).symm
      _ ≤ ∑ _δ : ZMod v, lamC := Finset.sum_le_sum fun δ _ ↦ hcross hij₀ δ
      _ = v * lamC := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hv_pos : (0 : ℚ) < (v : ℚ) := Nat.cast_pos.mpr (by omega)
  have hq : (w : ℚ) ^ 2 / (v : ℚ) ≤ (lamC : ℚ) := by
    rw [div_le_iff₀ hv_pos]
    exact_mod_cast (by simpa [mul_comm] using hbound : w ^ 2 ≤ lamC * v)
  refine ⟨hbound, hq, fun heq ↦ ?_⟩
  rw [isNonDisjointPSEDF_iff, ZMod.card]
  refine ⟨rfl, hcard_ι, hA_card, fun i j hij δ ↦ ?_⟩
  have hle : ∀ x ∈ (Finset.univ : Finset (ZMod v)), seqCrossCorr (C j) (C i) x ≤ lamC :=
    fun x _ ↦ hcross hij.symm x
  have hsum_eq : ∑ x ∈ (Finset.univ : Finset (ZMod v)), seqCrossCorr (C j) (C i) x =
      ∑ _x ∈ (Finset.univ : Finset (ZMod v)), lamC := by
    rw [hsum_pair hij.symm, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, heq]
  have hconst := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq δ (Finset.mem_univ δ)
  rwa [(thm_bin_seq_sets (hwt j).1 (hwt i).1).1 δ] at hconst

/-- Every non-disjoint `(v, m, k, lam)`-PSEDF with `2 ≤ v`, `1 ≤ m`, `1 ≤ k` yields a
constant-weight `(v, k, k, lam)`-OOC of size `m` via `seqOfFinset` (with distinct codewords when
`lam < k`, and attaining the bound `v * lam = k^2` of `prop_optimalOOC` when `2 ≤ m`). -/
theorem isNonDisjointPSEDF_isCWOOC {ι : Type*} [Fintype ι] {v m k lam : ℕ} [NeZero v]
    {F : ι → Finset (ZMod v)} (hF : IsNonDisjointPSEDF v m k lam F)
    (hv2 : 2 ≤ v) (hm1 : 1 ≤ m) (hk1 : 1 ≤ k) :
    let C : ι → ZMod v → ℕ := fun i ↦ seqOfFinset (F i)
    IsCWOOC v m k k lam C ∧
      (lam < k → Function.Injective C) ∧
      (2 ≤ m → v * lam = k ^ 2) := by
  intro C
  rw [isNonDisjointPSEDF_iff] at hF
  have hC : IsCWOOC v m k k lam C := by
    rw [isCWOOC_iff]
    refine ⟨hv2, hm1, hk1, hF.2.1, fun i ↦ ?_, fun i δ _ ↦ ?_, fun i j hij δ ↦ ?_⟩
    · exact ⟨isBinarySeq_seqOfFinset (F i), by rw [seqWeight_seqOfFinset, hF.2.2.1 i]⟩
    · rw [seqCrossCorr_seqOfFinset, Finset.addDiffCount_eq_card_filter_sub]
      calc #((F i ×ˢ F i).filter fun p ↦ p.1 - p.2 = δ)
          ≤ #(F i) := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ (Finset.mem_product.mp
              (Finset.mem_filter.mp hp).1).1) fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
            rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext heq (by linear_combination hp₂.2 - hp₁.2 + heq)
        _ = k := hF.2.2.1 i
    · rw [seqCrossCorr_seqOfFinset, hF.2.2.2 hij.symm δ]
  refine ⟨hC, fun hlt i j hij ↦ ?_, fun hm2 ↦ ?_⟩
  · by_contra hne
    have heq0 : seqCrossCorr (C i) (C j) 0 = k := by
      rw [hij, seqCrossCorr_seqOfFinset, Finset.addDiffCount_self_zero, hF.2.2.1 j]
    have hlam0 : seqCrossCorr (C i) (C j) 0 = lam := by
      rw [seqCrossCorr_seqOfFinset, hF.2.2.2 (Ne.symm hne) 0]
    omega
  · obtain ⟨i₀, j₀, hij₀⟩ := exists_ne_pair_of_two_le (hF.2.1 ▸ hm2)
    have hsum := addDiffCount_sum_univ_const (F i₀) (F j₀)
    rw [Finset.sum_congr rfl fun δ _ ↦ hF.2.2.2 hij₀ δ, Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul, hF.2.2.1 i₀, hF.2.2.1 j₀] at hsum
    simpa [sq] using hsum

/-- Application (`main.tex:996`): all non-disjoint PSEDFs produced by Theorem `thm_general_psedf`
yield optimal constant-weight `(v, k, k, lam)`-OOCs of size `m` satisfying `v * lam = k^2` and
pairwise distinct codewords. -/
theorem thm_general_psedf_optimalOOC {m : ℕ} (hm : 2 ≤ m)
    (d : Fin m → ℕ) (c : Fin (m + 1) → ℕ) (hc : ∀ j : Fin (m + 1), 1 ≤ c j)
    {z : ℚ} (hz0 : 0 < z) (hz1 : z < 1)
    (hfrac : ∀ i : Fin m, (d i : ℚ) / (c i.castSucc : ℚ) = z) :
    let v := ∏ j : Fin (m + 1), c j
    let _ : NeZero v := ⟨(Finset.prod_pos fun j _ ↦ hc j).ne'⟩
    ∃ k lam : ℕ, ∃ C : Fin m → ZMod v → ℕ,
      (k : ℚ) = (v : ℚ) * z ∧ (lam : ℚ) = (v : ℚ) * z ^ 2 ∧
        Function.Injective C ∧ IsCWOOC v m k k lam C ∧ v * lam = k ^ 2 := by
  intro v _
  obtain ⟨k, lam, hk, hlam, F, hF⟩ := thm_general_psedf hm d c hc hz0 hz1 hfrac
  let i0 : Fin m := ⟨0, by omega⟩
  have hi0 : i0.castSucc = 0 := rfl
  have hc0 : 2 ≤ c 0 := by
    have hci : (0 : ℚ) < (c i0.castSucc : ℚ) := Nat.cast_pos.mpr (hc _)
    have hd1 : 1 ≤ d i0 := Nat.cast_pos.mp ((div_eq_iff hci.ne').mp (hfrac i0) ▸ mul_pos hz0 hci)
    have hdl : d i0 < c 0 := by
      rw [← hi0]
      exact Nat.cast_lt.mp ((div_eq_iff hci.ne').mp (hfrac i0) ▸ mul_lt_of_lt_one_left hci hz1)
    omega
  have hc0_dvd : c 0 ∣ v := Finset.dvd_prod_of_mem c (Finset.mem_univ 0)
  have hv2 : 2 ≤ v := le_trans hc0 (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ hc j) hc0_dvd)
  have hv_pos : (0 : ℚ) < (v : ℚ) := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ k := Nat.cast_pos.mp (hk ▸ mul_pos hv_pos hz0)
  have hlam_lt : lam < k := by
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
    have hmul : (lam : ℚ) = (k : ℚ) * z := by
      rw [hlam, hk]; ring
    exact Nat.cast_lt.mp (hmul ▸ mul_lt_of_lt_one_right hk_pos hz1)
  have hooc := isNonDisjointPSEDF_isCWOOC hF hv2 (by omega) hk1
  exact ⟨k, lam, fun i ↦ seqOfFinset (F i), hk, hlam, hooc.2.1 hlam_lt, hooc.1, hooc.2.2 hm⟩

end ConstantWeightOOC

/-! ### Variable-Weight Optical Orthogonal Codes (`thm:VW`, `main.tex:1001-1035`) -/

section VariableWeightOOC

/-- A family `C : ι → ZMod v → ℕ` of `N` binary sequences of length `v` is a variable-weight
`(v, W, LambdaA, lamC, R)`-OOC (`VW-OOC`, `main.tex:1001-1014`, Chung–Yang / Yang) with weight
classes indexed by `κ` if `W` is injective, `∑ j, R j = 1` with `0 ≤ R j`, each weight `W j` has
`R j * N` codewords, autocorrelations of weight-`W j` codewords are at most `LambdaA j ≥ 1`, and
all off-pair cross-correlations are at most `lamC ≥ 1`. -/
def IsVWOOC {ι κ : Type*} [Fintype ι] [Fintype κ] (v N : ℕ) [NeZero v]
    (W LambdaA : κ → ℕ) (lamC : ℕ) (R : κ → ℚ) (C : ι → ZMod v → ℕ) : Prop :=
  1 ≤ N ∧ 1 ≤ lamC ∧ Fintype.card ι = N ∧
    Function.Injective W ∧
    (∀ j : κ, 0 ≤ R j ∧ 1 ≤ W j ∧ 1 ≤ LambdaA j) ∧
    (∑ j : κ, R j) = 1 ∧
    (∀ a : ι, IsBinarySeq (C a) ∧ ∃ j : κ, seqWeight (C a) = W j) ∧
    (∀ j : κ, ((Finset.univ.filter fun a : ι ↦ seqWeight (C a) = W j).card : ℚ) =
      R j * (N : ℚ)) ∧
    (∀ a : ι, ∀ j : κ, seqWeight (C a) = W j →
      ∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (C a) (C a) δ ≤ LambdaA j) ∧
    (∀ ⦃a b : ι⦄, a ≠ b → ∀ δ : ZMod v, seqCrossCorr (C a) (C b) δ ≤ lamC)

theorem isVWOOC_def {ι κ : Type*} [Fintype ι] [Fintype κ] (v N : ℕ) [NeZero v]
    (W LambdaA : κ → ℕ) (lamC : ℕ) (R : κ → ℚ) (C : ι → ZMod v → ℕ) :
    IsVWOOC v N W LambdaA lamC R C =
      (1 ≤ N ∧ 1 ≤ lamC ∧ Fintype.card ι = N ∧
        Function.Injective W ∧
        (∀ j : κ, 0 ≤ R j ∧ 1 ≤ W j ∧ 1 ≤ LambdaA j) ∧
        (∑ j : κ, R j) = 1 ∧
        (∀ a : ι, IsBinarySeq (C a) ∧ ∃ j : κ, seqWeight (C a) = W j) ∧
        (∀ j : κ, ((Finset.univ.filter fun a : ι ↦ seqWeight (C a) = W j).card : ℚ) =
          R j * (N : ℚ)) ∧
        (∀ a : ι, ∀ j : κ, seqWeight (C a) = W j →
          ∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (C a) (C a) δ ≤ LambdaA j) ∧
        (∀ ⦃a b : ι⦄, a ≠ b → ∀ δ : ZMod v, seqCrossCorr (C a) (C b) δ ≤ lamC)) := by
  rfl

@[simp]
theorem isVWOOC_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {v N : ℕ} [NeZero v]
    {W LambdaA : κ → ℕ} {lamC : ℕ} {R : κ → ℚ} {C : ι → ZMod v → ℕ} :
    IsVWOOC v N W LambdaA lamC R C ↔
      1 ≤ N ∧ 1 ≤ lamC ∧ Fintype.card ι = N ∧
        Function.Injective W ∧
        (∀ j : κ, 0 ≤ R j ∧ 1 ≤ W j ∧ 1 ≤ LambdaA j) ∧
        (∑ j : κ, R j) = 1 ∧
        (∀ a : ι, IsBinarySeq (C a) ∧ ∃ j : κ, seqWeight (C a) = W j) ∧
        (∀ j : κ, ((Finset.univ.filter fun a : ι ↦ seqWeight (C a) = W j).card : ℚ) =
          R j * (N : ℚ)) ∧
        (∀ a : ι, ∀ j : κ, seqWeight (C a) = W j →
          ∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (C a) (C a) δ ≤ LambdaA j) ∧
        (∀ ⦃a b : ι⦄, a ≠ b → ∀ δ : ZMod v, seqCrossCorr (C a) (C b) δ ≤ lamC) := by
  rfl

/-- All non-disjoint GPSEDFs in `ZMod v` with `2 ≤ m` and positive block sizes yield
corresponding VW-OOCs (`main.tex:1016`) indexed over the distinct block-size classes. -/
theorem isNonDisjointGPSEDF_isVWOOC {ι : Type*} [Fintype ι] [DecidableEq ι] {v m : ℕ}
    [NeZero v] {k : ι → ℕ} {F : ι → Finset (ZMod v)}
    (hF : IsNonDisjointGPSEDF v m k F) (hm1 : 1 ≤ m) (hk : ∀ i : ι, 1 ≤ k i) :
    let S := Finset.univ.image k
    let W : ↥S → ℕ := Subtype.val
    let R : ↥S → ℚ := fun j ↦
      ((Finset.univ.filter fun i : ι ↦ k i = j.1).card : ℚ) / (m : ℚ)
    let lamC : ℕ := Finset.univ.sup fun p : ι × ι ↦ if p.1 = p.2 then 1 else (k p.1 * k p.2) / v
    IsVWOOC v m W W lamC R (fun i ↦ seqOfFinset (F i)) := by
  intro S W R lamC
  have hF' := isNonDisjointGPSEDF_iff.mp hF
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlamC1 : 1 ≤ lamC := by
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by rw [hF'.2.1]; omega : 0 < Fintype.card ι)
    have hle := Finset.le_sup (f := fun p : ι × ι ↦ if p.1 = p.2 then 1 else (k p.1 * k p.2) / v)
      (Finset.mem_univ (i₀, i₀))
    simpa [lamC] using hle
  have hsum_R : (∑ j : ↥S, R j) = 1 := by
    have hpart : (∑ j ∈ S, (Finset.univ.filter fun i : ι ↦ k i = j).card) = Fintype.card ι := by
      have := Finset.card_eq_sum_card_fiberwise (f := k) (s := Finset.univ) (t := S)
        (fun i _ ↦ Finset.mem_image_of_mem k (Finset.mem_univ i))
      exact this.symm
    calc ∑ j : ↥S, R j
        = (∑ j : ↥S, ((Finset.univ.filter fun i : ι ↦ k i = j.1).card : ℚ)) / (m : ℚ) := by
          simp only [R, Finset.sum_div]
      _ = ((∑ j ∈ S, (Finset.univ.filter fun i : ι ↦ k i = j).card : ℕ) : ℚ) / (m : ℚ) := by
          congr 1
          rw [Nat.cast_sum]
          exact Finset.sum_coe_sort S
            (fun j ↦ ((Finset.univ.filter fun i : ι ↦ k i = j).card : ℚ))
      _ = (m : ℚ) / (m : ℚ) := by rw [hpart, hF'.2.1]
      _ = 1 := div_self hm_ne
  rw [isVWOOC_iff]
  refine ⟨by omega, hlamC1, hF'.2.1, Subtype.val_injective, fun j ↦ ?_, hsum_R,
    fun a ↦ ?_, fun j ↦ ?_, fun a j hwt δ _ ↦ ?_, fun a b hab δ ↦ ?_⟩
  · obtain ⟨i, _, hij⟩ := Finset.mem_image.mp j.2
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩ <;>
      · dsimp only [W]; rw [← hij]; exact hk i
  · refine ⟨isBinarySeq_seqOfFinset (F a),
      ⟨⟨k a, Finset.mem_image_of_mem k (Finset.mem_univ a)⟩, ?_⟩⟩
    rw [seqWeight_seqOfFinset, hF'.2.2.1 a]
  · simp only [seqWeight_seqOfFinset, hF'.2.2.1]
    change ((Finset.univ.filter fun i : ι ↦ k i = j.1).card : ℚ) =
      (((Finset.univ.filter fun i : ι ↦ k i = j.1).card : ℚ) / (m : ℚ)) * (m : ℚ)
    rw [div_mul_cancel₀ _ hm_ne]
  · rw [seqWeight_seqOfFinset, hF'.2.2.1 a] at hwt
    rw [seqCrossCorr_seqOfFinset, Finset.addDiffCount_eq_card_filter_sub, ← hwt, ← hF'.2.2.1 a]
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext heq (by linear_combination hp₂.2 - hp₁.2 + heq)
  · rw [seqCrossCorr_seqOfFinset, hF'.2.2.2 hab.symm δ]
    have hle := Finset.le_sup (f := fun p : ι × ι ↦ if p.1 = p.2 then 1 else (k p.1 * k p.2) / v)
      (Finset.mem_univ (b, a))
    simpa [hab.symm, lamC] using hle

/-- Theorem (`\label{thm:VW}`, `main.tex:1018-1028`): if `a : Fin m → ℕ` (`1 ≤ m`) are distinct
divisors of `v` (`1 ≤ v`) such that `Nat.lcm (a i) (a j) = v` for all `i ≠ j`, then the indicator
sequences `X i t = 1` iff `t = l * a i` (`0 ≤ l < v / a i`) form a VW-OOC with `N = m`,
`r j = 1 / m`, `W j = v / a j`, `LambdaA j = v / a j`, and `lamC = 1`. -/
theorem thm_vw {v m : ℕ} (hv : 1 ≤ v) (hm : 1 ≤ m) (a : Fin m → ℕ)
    (ha_inj : Function.Injective a) (ha_dvd : ∀ i : Fin m, a i ∣ v)
    (hlcm : ∀ ⦃i j : Fin m⦄, i ≠ j → Nat.lcm (a i) (a j) = v) :
    let _ : NeZero v := ⟨by omega⟩
    let X : Fin m → ZMod v → ℕ :=
      fun i t ↦ if ∃ l < v / a i, t = ((l * a i : ℕ) : ZMod v) then 1 else 0
    let W : Fin m → ℕ := fun i ↦ v / a i
    IsVWOOC v m W W 1 (fun _ ↦ 1 / (m : ℚ)) X := by
  intro _ X W
  let Ha : Fin m → Finset (ZMod v) := fun i ↦
    Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod v))
  have hX_seq : ∀ i : Fin m, X i = seqOfFinset (Ha i) := fun i ↦ by
    ext t
    simp only [X, Ha, seqOfFinset_apply, Finset.mem_filter, Finset.mem_univ, true_and,
      zmod_zmultiples_iff_exists_mul (ha_dvd i)]
  have ha_pos : ∀ i : Fin m, 0 < a i := fun i ↦ Nat.pos_of_dvd_of_pos (ha_dvd i) hv
  have hW_pos : ∀ i : Fin m, 1 ≤ W i := fun i ↦
    Nat.div_pos (Nat.le_of_dvd hv (ha_dvd i)) (ha_pos i)
  have hW_inj : Function.Injective W := fun i j hij ↦ ha_inj <| by
    dsimp only [W] at hij
    have hmul : (v / a i) * a i = (v / a i) * a j := by
      rw [Nat.div_mul_cancel (ha_dvd i), hij, Nat.div_mul_cancel (ha_dvd j)]
    exact Nat.eq_of_mul_eq_mul_left (hW_pos i) hmul
  have hwt : ∀ i : Fin m, seqWeight (X i) = W i := fun i ↦ by
    rw [hX_seq i, seqWeight_seqOfFinset, card_filter_addSubgroup, card_zmultiples_of_dvd (ha_dvd i)]
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isVWOOC_iff]
  refine ⟨hm, le_refl 1, Fintype.card_fin m, hW_inj,
    fun j ↦ ⟨by positivity, hW_pos j, hW_pos j⟩, ?_, fun i ↦ ?_, fun j ↦ ?_,
    fun i j hwt_ij δ _ ↦ ?_, fun i j hij δ ↦ ?_⟩
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hm_ne]
  · exact ⟨hX_seq i ▸ isBinarySeq_seqOfFinset (Ha i), i, hwt i⟩
  · have hfilt : (Finset.univ.filter fun i : Fin m ↦ seqWeight (X i) = W j) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hwt i]
      exact ⟨fun h ↦ hW_inj h, fun h ↦ h ▸ rfl⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div_mul_cancel hm_ne]
  · rw [hX_seq i, seqCrossCorr_seqOfFinset, addDiffCount_zmultiples_div_self (ha_dvd i) δ]
    have hwij : v / a i = W j := (hwt i).symm.trans hwt_ij
    rw [hwij]
    split_ifs <;> omega
  · rw [hX_seq i, hX_seq j, seqCrossCorr_seqOfFinset]
    have hlem := (lem_gcd hv (ha_dvd j) (ha_dvd i) (ha_inj.ne hij.symm)).1 δ
    rw [hlcm hij.symm, Nat.div_self hv] at hlem
    change Finset.addDiffCount (Ha j) (Ha i) δ ≤ 1
    dsimp only [Ha]
    rw [hlem]
    split_ifs <;> omega

/-- When some pair `i ≠ j` in `thm_vw` has `1 < gcd(a i, a j)`, the resulting family is not a
non-disjoint GPSEDF (`main.tex:1016-1017`). -/
theorem thm_vw_not_gpsedf_of_gcd_gt_one {v m : ℕ} (hv : 1 ≤ v) (a : Fin m → ℕ)
    (ha_inj : Function.Injective a) (ha_dvd : ∀ i : Fin m, a i ∣ v)
    (hlcm : ∀ ⦃i j : Fin m⦄, i ≠ j → Nat.lcm (a i) (a j) = v)
    {i j : Fin m} (hij : i ≠ j) (hgcd : 1 < Nat.gcd (a i) (a j)) :
    let _ : NeZero v := ⟨by omega⟩
    let A : Fin m → Finset (ZMod v) := fun r ↦
      Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a r : ZMod v))
    ¬ ∃ k : Fin m → ℕ, IsNonDisjointGPSEDF v m k A := by
  intro _ A ⟨k, hk⟩
  have h1 := (lem_gcd hv (ha_dvd i) (ha_dvd j) (ha_inj.ne hij)).1
  have hd_dvd : Nat.gcd (a i) (a j) ∣ v := (Nat.gcd_dvd_left _ _).trans (ha_dvd i)
  have hv_gt1 : 1 < v := lt_of_lt_of_le hgcd (Nat.le_of_dvd hv hd_dvd)
  have hval1 : (1 : ZMod v).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hv_gt1]
  have h0_mem : (0 : ZMod v) ∈ Finset.univ.filter
      (· ∈ AddSubgroup.zmultiples ((Nat.gcd (a i) (a j) : ℕ) : ZMod v)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact AddSubgroup.zero_mem _
  have h1_not : (1 : ZMod v) ∉ Finset.univ.filter
      (· ∈ AddSubgroup.zmultiples ((Nat.gcd (a i) (a j) : ℕ) : ZMod v)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zmultiples_natCast_iff_dvd hd_dvd,
      hval1]
    intro hd1
    have := Nat.le_of_dvd Nat.one_pos hd1
    omega
  have hc0 := h1 0
  have hc1 := h1 1
  simp only [h0_mem, ↓reduceIte, h1_not, hlcm hij, Nat.div_self hv] at hc0 hc1
  have hgp0 := (isNonDisjointGPSEDF_iff.mp hk).2.2.2 hij 0
  have hgp1 := (isNonDisjointGPSEDF_iff.mp hk).2.2.2 hij 1
  dsimp only [A] at hgp0 hgp1
  omega

/-- Example (`main.tex:1030-1031`): for `m ≥ 1` distinct primes `p : Fin m → ℕ`, setting
`v = ∏ r, p r` and `a i = v / p i` yields a `(v, p, p, 1, fun _ ↦ 1 / m)`-VW-OOC. -/
theorem example_vw_prime_prod {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℕ)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p) :
    let v := ∏ r : Fin m, p r
    let _ : NeZero v := ⟨(Finset.prod_pos fun r _ ↦ (hp r).pos).ne'⟩
    let a : Fin m → ℕ := fun i ↦ v / p i
    let X : Fin m → ZMod v → ℕ :=
      fun i t ↦ if ∃ l < v / a i, t = ((l * a i : ℕ) : ZMod v) then 1 else 0
    IsVWOOC v m p p 1 (fun _ ↦ 1 / (m : ℚ)) X := by
  intro v _ a X
  have hv1 : 1 ≤ v := Finset.prod_pos fun r _ ↦ (hp r).pos
  have ha_dvd : ∀ i : Fin m, a i ∣ v := fun i ↦
    Nat.div_dvd_of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  have ha_inj : Function.Injective a := fun i j hij ↦ hinj <| by
    have hvi_pos : 0 < a i := Nat.div_pos
      (Nat.le_of_dvd hv1 (Finset.dvd_prod_of_mem p (Finset.mem_univ i))) (hp i).pos
    have hmul : p i * a i = p j * a i := by
      calc p i * a i = v := Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
        _ = p j * a j := (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p (Finset.mem_univ j))).symm
        _ = p j * a i := by rw [hij]
    exact Nat.eq_of_mul_eq_mul_right hvi_pos hmul
  have hlcm : ∀ ⦃i j : Fin m⦄, i ≠ j → Nat.lcm (a i) (a j) = v :=
    fun i j hij ↦ lcm_div_distinct_primes p hp hinj hij
  have hW : (fun i : Fin m ↦ v / a i) = p := funext fun i ↦ by
    exact Nat.div_eq_of_eq_mul_left
      (Nat.div_pos (Nat.le_of_dvd hv1 (Finset.dvd_prod_of_mem p (Finset.mem_univ i))) (hp i).pos)
      (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p (Finset.mem_univ i))).symm
  have hvw := thm_vw hv1 hm a ha_inj ha_dvd hlcm
  rwa [hW] at hvw

/-- Example (`main.tex:1032`): `v = 30` with `a = ![6, 10, 15]` gives a
`(30, {2, 3, 5}, {2, 3, 5}, 1, {1/3, 1/3, 1/3})`-VW-OOC that is NOT a non-disjoint GPSEDF. -/
theorem example_vw_30 :
    let a : Fin 3 → ℕ := ![6, 10, 15]
    let X : Fin 3 → ZMod 30 → ℕ :=
      fun i t ↦ if ∃ l < 30 / a i, t = ((l * a i : ℕ) : ZMod 30) then 1 else 0
    let A : Fin 3 → Finset (ZMod 30) :=
      fun i ↦ Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod 30))
    IsVWOOC 30 3 ![5, 3, 2] ![5, 3, 2] 1 ![1 / 3, 1 / 3, 1 / 3] X ∧
      Finset.univ.image ![5, 3, 2] = ({2, 3, 5} : Finset ℕ) ∧
      ¬ ∃ k : Fin 3 → ℕ, IsNonDisjointGPSEDF 30 3 k A := by
  intro a X A
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have ha_dvd : ∀ i : Fin 3, a i ∣ 30 := fun i ↦ by fin_cases i <;> decide
  have hlcm : ∀ ⦃i j : Fin 3⦄, i ≠ j → Nat.lcm (a i) (a j) = 30 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hvw := thm_vw (by decide : 1 ≤ 30) (by decide : 1 ≤ 3) a ha_inj ha_dvd hlcm
  have hW : (fun i : Fin 3 ↦ 30 / a i) = ![5, 3, 2] := by
    ext i; fin_cases i <;> decide
  have hR : (fun _ : Fin 3 ↦ (1 : ℚ) / (3 : ℕ)) = ![1 / 3, 1 / 3, 1 / 3] := by
    ext i; fin_cases i <;> norm_num
  rw [hW, hR] at hvw
  refine ⟨hvw, by decide, thm_vw_not_gpsedf_of_gcd_gt_one (by decide : 1 ≤ 30) a ha_inj ha_dvd hlcm
    (i := 0) (j := 1) (by decide) (by decide)⟩

end VariableWeightOOC

/-! ### Shift-Invariant Protocol Sequences and Zhang–Shum–Wong (`thm:duty`) -/

section ShiftInvariant

open scoped ZMod Polynomial

/-- Duty factor `(1 / L) * ∑ t : ZMod L, S t` of an `L`-periodic sequence `S`
(`main.tex:1051`). -/
def dutyFactor {L : ℕ} [NeZero L] (S : ZMod L → ℕ) : ℚ :=
  ((∑ t : ZMod L, S t : ℕ) : ℚ) / (L : ℚ)

theorem dutyFactor_def {L : ℕ} [NeZero L] (S : ZMod L → ℕ) :
    dutyFactor S = ((∑ t : ZMod L, S t : ℕ) : ℚ) / (L : ℚ) := by
  rfl

@[simp]
theorem dutyFactor_eq_seqWeight_div {L : ℕ} [NeZero L] (S : ZMod L → ℕ) :
    dutyFactor S = (seqWeight S : ℚ) / (L : ℚ) := by
  rw [dutyFactor_def, seqWeight_def]

/-- Minimal period `L` for a single sequence `S : ZMod L → ℕ` (`main.tex:1037`). -/
def IsMinimalPeriod (L : ℕ) (S : ZMod L → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d < L → ¬ ∀ t : ZMod L, S (t + (d : ZMod L)) = S t

theorem isMinimalPeriod_def (L : ℕ) (S : ZMod L → ℕ) :
    IsMinimalPeriod L S =
      ∀ d : ℕ, 0 < d → d < L → ¬ ∀ t : ZMod L, S (t + (d : ZMod L)) = S t := by
  rfl

@[simp]
theorem isMinimalPeriod_iff {L : ℕ} {S : ZMod L → ℕ} :
    IsMinimalPeriod L S ↔
      ∀ d : ℕ, 0 < d → d < L → ¬ ∀ t : ZMod L, S (t + (d : ZMod L)) = S t := by
  rfl

/-- Common minimal period `L` for a family of sequences `S : ι → ZMod L → ℕ`
(`main.tex:1052`). -/
def IsMinimalCommonPeriod {ι : Type*} (L : ℕ) (S : ι → ZMod L → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d < L → ¬ ∀ (i : ι) (t : ZMod L), S i (t + (d : ZMod L)) = S i t

theorem isMinimalCommonPeriod_def {ι : Type*} (L : ℕ) (S : ι → ZMod L → ℕ) :
    IsMinimalCommonPeriod L S =
      ∀ d : ℕ, 0 < d → d < L → ¬ ∀ (i : ι) (t : ZMod L), S i (t + (d : ZMod L)) = S i t := by
  rfl

@[simp]
theorem isMinimalCommonPeriod_iff {ι : Type*} {L : ℕ} {S : ι → ZMod L → ℕ} :
    IsMinimalCommonPeriod L S ↔
      ∀ d : ℕ, 0 < d → d < L → ¬ ∀ (i : ι) (t : ZMod L), S i (t + (d : ZMod L)) = S i t := by
  rfl

/-- Unnormalized `k`-wise Hamming cross-correlation `∑ t, ∏ r, S r (t + shift r)`
(`main.tex:1040-1041`). -/
def kWiseCrossCorr {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ) (shift : Fin k → ZMod L) : ℕ :=
  ∑ t : ZMod L, ∏ r : Fin k, S r (t + shift r)

theorem kWiseCrossCorr_def {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ)
    (shift : Fin k → ZMod L) :
    kWiseCrossCorr S shift = ∑ t : ZMod L, ∏ r : Fin k, S r (t + shift r) := by
  rfl

@[simp]
theorem kWiseCrossCorr_apply {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ)
    (shift : Fin k → ZMod L) :
    kWiseCrossCorr S shift = ∑ t : ZMod L, ∏ r : Fin k, S r (t + shift r) := by
  rfl

/-- Normalized `k`-wise Hamming cross-correlation `(1 / L) * kWiseCrossCorr S shift`
(`main.tex:1042`). -/
def kWiseNormCrossCorr {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ)
    (shift : Fin k → ZMod L) : ℚ :=
  (kWiseCrossCorr S shift : ℚ) / (L : ℚ)

theorem kWiseNormCrossCorr_def {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ)
    (shift : Fin k → ZMod L) :
    kWiseNormCrossCorr S shift = (kWiseCrossCorr S shift : ℚ) / (L : ℚ) := by
  rfl

@[simp]
theorem kWiseNormCrossCorr_apply {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ)
    (shift : Fin k → ZMod L) :
    kWiseNormCrossCorr S shift = (kWiseCrossCorr S shift : ℚ) / (L : ℚ) := by
  rfl

/-- Shift invariance of `S : Fin k → ZMod L → ℕ`: `kWiseNormCrossCorr S shift` is constant over
all shift vectors `shift : Fin k → ZMod L` (`main.tex:1044`). -/
def IsShiftInvariant {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ) : Prop :=
  ∃ c : ℚ, ∀ shift : Fin k → ZMod L, kWiseNormCrossCorr S shift = c

theorem isShiftInvariant_def {L k : ℕ} [NeZero L] (S : Fin k → ZMod L → ℕ) :
    IsShiftInvariant S = ∃ c : ℚ, ∀ shift : Fin k → ZMod L, kWiseNormCrossCorr S shift = c := by
  rfl

@[simp]
theorem isShiftInvariant_iff {L k : ℕ} [NeZero L] {S : Fin k → ZMod L → ℕ} :
    IsShiftInvariant S ↔ ∃ c : ℚ, ∀ shift : Fin k → ZMod L, kWiseNormCrossCorr S shift = c := by
  rfl

/-- For `k = 2`, `kWiseCrossCorr ![S₀, S₁] ![0, τ]` equals `seqCrossCorr S₀ S₁ τ`. -/
theorem kWiseCrossCorr_two_eq_seqCrossCorr {L : ℕ} [NeZero L] (S₀ S₁ : ZMod L → ℕ) (τ : ZMod L) :
    kWiseCrossCorr ![S₀, S₁] ![0, τ] = seqCrossCorr S₀ S₁ τ := by
  simp [kWiseCrossCorr, seqCrossCorr_def, Fin.prod_univ_two]

/-- Translation invariance shows `IsShiftInvariant S` (`1 ≤ k`) is equivalent to constancy under
shifts with `shift 0 = 0`, matching `H_{S_1, ..., S_k}(τ_1, ..., τ_{k-1})` in `main.tex:1041`. -/
theorem isShiftInvariant_iff_head_zero {L k : ℕ} [NeZero L] (hk : 1 ≤ k)
    {S : Fin k → ZMod L → ℕ} :
    IsShiftInvariant S ↔
      ∃ c : ℚ, ∀ shift : Fin k → ZMod L, shift ⟨0, hk⟩ = 0 →
        kWiseNormCrossCorr S shift = c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun shift _ ↦ hc shift⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun shift ↦ ?_⟩
    let i0 : Fin k := ⟨0, hk⟩
    let shift' : Fin k → ZMod L := fun r ↦ shift r - shift i0
    have h0 : shift' i0 = 0 := sub_self _
    have hsum : kWiseCrossCorr S shift = kWiseCrossCorr S shift' := by
      rw [kWiseCrossCorr_apply, kWiseCrossCorr_apply]
      refine Fintype.sum_equiv (Equiv.addRight (shift i0)) _ _ fun t ↦ ?_
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [shift', add_sub_cancel, add_assoc]
    rw [kWiseNormCrossCorr_apply, hsum]
    exact hc shift' h0

/-- Pairwise shift invariance of `S : ι → ZMod L → ℕ` (`main.tex:1044-1045`). -/
def IsPairwiseSI {L : ℕ} [NeZero L] {ι : Type*} (S : ι → ZMod L → ℕ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → IsShiftInvariant (L := L) (k := 2) ![S i, S j]

theorem isPairwiseSI_def {L : ℕ} [NeZero L] {ι : Type*} (S : ι → ZMod L → ℕ) :
    IsPairwiseSI S = ∀ ⦃i j : ι⦄, i ≠ j → IsShiftInvariant (L := L) (k := 2) ![S i, S j] := by
  rfl

@[simp]
theorem isPairwiseSI_iff {L : ℕ} [NeZero L] {ι : Type*} {S : ι → ZMod L → ℕ} :
    IsPairwiseSI S ↔ ∀ ⦃i j : ι⦄, i ≠ j → IsShiftInvariant (L := L) (k := 2) ![S i, S j] := by
  rfl

/-- `IsPairwiseSI S` holds iff every distinct pair `i ≠ j` has constant `seqCrossCorr`. -/
theorem isPairwiseSI_iff_seqCrossCorr {L : ℕ} [NeZero L] {ι : Type*} {S : ι → ZMod L → ℕ} :
    IsPairwiseSI S ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ∃ c : ℕ, ∀ τ : ZMod L, seqCrossCorr (S i) (S j) τ = c := by
  have hL : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  constructor
  · intro h i j hij
    obtain ⟨c, hc⟩ := (isShiftInvariant_iff_head_zero (by decide : 1 ≤ 2)).mp (h hij)
    refine ⟨kWiseCrossCorr ![S i, S j] ![0, 0], fun τ ↦ ?_⟩
    have hτ := hc ![0, τ] rfl
    have h0 := hc ![0, 0] rfl
    have heq : kWiseCrossCorr ![S i, S j] ![0, τ] = kWiseCrossCorr ![S i, S j] ![0, 0] := by
      exact Nat.cast_inj.mp (mul_right_cancel₀ (inv_ne_zero hL) <| by
        simpa [kWiseNormCrossCorr_apply, div_eq_mul_inv] using hτ.trans h0.symm)
    rw [← kWiseCrossCorr_two_eq_seqCrossCorr]
    exact heq
  · intro h i j hij
    obtain ⟨c, hc⟩ := h hij
    rw [isShiftInvariant_iff_head_zero (by decide : 1 ≤ 2)]
    refine ⟨(c : ℚ) / (L : ℚ), fun shift h0 ↦ ?_⟩
    have hsh : shift = ![0, shift 1] := by
      ext r; fin_cases r
      · exact h0
      · rfl
    rw [kWiseNormCrossCorr_apply, hsh, kWiseCrossCorr_two_eq_seqCrossCorr, hc (shift 1)]

/-- Complete shift invariance of `S : ι → ZMod L → ℕ` (`main.tex:1044`): every nonempty family
`fun r ↦ S (idx r)` of distinct sequences (`Function.Injective idx`) is shift invariant. -/
def IsCompletelySI {L : ℕ} [NeZero L] {ι : Type*} (S : ι → ZMod L → ℕ) : Prop :=
  ∀ (k : ℕ) (_ : 1 ≤ k) (idx : Fin k → ι), Function.Injective idx →
    IsShiftInvariant (L := L) (k := k) (fun r ↦ S (idx r))

theorem isCompletelySI_def {L : ℕ} [NeZero L] {ι : Type*} (S : ι → ZMod L → ℕ) :
    IsCompletelySI S =
      ∀ (k : ℕ) (_ : 1 ≤ k) (idx : Fin k → ι), Function.Injective idx →
        IsShiftInvariant (L := L) (k := k) (fun r ↦ S (idx r)) := by
  rfl

@[simp]
theorem isCompletelySI_iff {L : ℕ} [NeZero L] {ι : Type*} {S : ι → ZMod L → ℕ} :
    IsCompletelySI S ↔
      ∀ (k : ℕ) (_ : 1 ≤ k) (idx : Fin k → ι), Function.Injective idx →
        IsShiftInvariant (L := L) (k := k) (fun r ↦ S (idx r)) := by
  rfl

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ r ∈ s, f r) = ∏ r ∈ s, ψ (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma dft_natSeq_unit_invariant {L : ℕ} [NeZero L] (g : ZMod L → ℕ)
    (u : (ZMod L)ˣ) (ξ : ZMod L) :
    𝓕 (fun t ↦ (g t : ℂ)) ξ = 0 ↔ 𝓕 (fun t ↦ (g t : ℂ)) (u.val * ξ) = 0 := by
  let gℂ : ZMod L → ℂ := fun t ↦ (g t : ℂ)
  let Q : ℚ[X] := ∑ t : Fin L, Polynomial.C (g (t.1 : ZMod L) : ℚ) * Polynomial.X ^ t.1
  have haeval : ∀ η : ZMod L, 𝓕 gℂ η = Polynomial.aeval (ZMod.stdAddChar (-η) : ℂ) Q := by
    intro η
    rw [ZMod.dft_apply, map_sum]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast,
      Rat.cast_natCast, smul_eq_mul, gℂ]
    let e : Fin L ≃ ZMod L :=
      ⟨fun t ↦ (t.1 : ZMod L), fun z ↦ ⟨z.val, ZMod.val_lt z⟩,
        fun t ↦ Fin.ext (by simp [Nat.mod_eq_of_lt t.2]), fun z ↦ by simp⟩
    refine (Fintype.sum_equiv e _ _ fun t ↦ ?_).symm
    have hchar : ZMod.stdAddChar (-(((t.1 : ℕ) : ZMod L) * η)) =
        (ZMod.stdAddChar (-η)) ^ t.1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg]
    change (g (t.1 : ZMod L) : ℂ) * (ZMod.stdAddChar (-η)) ^ t.1 =
      ZMod.stdAddChar (-(((t.1 : ℕ) : ZMod L) * η)) * (g (t.1 : ZMod L) : ℂ)
    rw [hchar, mul_comm]
  let ω : ℂ := ZMod.stdAddChar (-ξ)
  have hωL : ω ^ L = 1 := by
    dsimp only [ω]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfin : IsOfFinOrder ω := isOfFinOrder_iff_pow_eq_one.mpr ⟨L, NeZero.pos L, hωL⟩
  let d := orderOf ω
  have hd_pos : 0 < d := hfin.orderOf_pos
  have hd_dvd : d ∣ L := orderOf_dvd_iff_pow_eq_one.mpr hωL
  have hω_prim : IsPrimitiveRoot ω d := IsPrimitiveRoot.orderOf ω
  have hcop : Nat.Coprime u.val.val d := (ZMod.val_coe_unit_coprime u).coprime_dvd_right hd_dvd
  have hωu_prim : IsPrimitiveRoot (ω ^ u.val.val) d := hω_prim.pow_of_coprime u.val.val hcop
  have hmin : minpoly ℚ ω = minpoly ℚ (ω ^ u.val.val) := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hω_prim hd_pos,
      ← Polynomial.cyclotomic_eq_minpoly_rat hωu_prim hd_pos]
  have hpow : (ZMod.stdAddChar (-(u.val * ξ)) : ℂ) = ω ^ u.val.val := by
    dsimp only [ω]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_neg]
  rw [haeval ξ, haeval (u.val * ξ), hpow, ← minpoly.dvd_iff, ← minpoly.dvd_iff, hmin]

private lemma dft_natSeq_disjoint_of_pairwiseSI {L : ℕ} [NeZero L] {ι : Type*}
    {S : ι → ZMod L → ℕ} (hpair : IsPairwiseSI S) {i j : ι} (hij : i ≠ j)
    {ξ : ZMod L} (hξ : ξ ≠ 0) :
    𝓕 (fun t ↦ (S i t : ℂ)) ξ = 0 ∨ 𝓕 (fun t ↦ (S j t : ℂ)) ξ = 0 := by
  obtain ⟨c, hc⟩ := isPairwiseSI_iff_seqCrossCorr.mp hpair hij
  let x : ZMod L → ℂ := fun t ↦ (S i t : ℂ)
  let y : ZMod L → ℂ := fun t ↦ (S j t : ℂ)
  have hprod : 𝓕 x ξ * 𝓕 y (-ξ) = 0 := by
    rw [ZMod.dft_apply, ZMod.dft_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_eq_mul]
    have hreindex : ∀ t : ZMod L,
        (∑ u : ZMod L, (ZMod.stdAddChar (-(t * ξ)) * x t) *
          (ZMod.stdAddChar (-(u * -ξ)) * y u)) =
        ∑ δ : ZMod L, ZMod.stdAddChar (δ * ξ) * (x t * y (t + δ)) := by
      intro t
      refine (Fintype.sum_equiv (Equiv.addLeft t) _ _ fun δ ↦ ?_).symm
      rw [show (Equiv.addLeft t) δ = t + δ from rfl]
      have hchar : ZMod.stdAddChar (-(t * ξ)) * ZMod.stdAddChar (-((t + δ) * -ξ)) =
          ZMod.stdAddChar (δ * ξ) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc ZMod.stdAddChar (δ * ξ) * (x t * y (t + δ))
          = (ZMod.stdAddChar (-(t * ξ)) * ZMod.stdAddChar (-((t + δ) * -ξ))) *
              (x t * y (t + δ)) := by rw [hchar]
        _ = (ZMod.stdAddChar (-(t * ξ)) * x t) *
              (ZMod.stdAddChar (-((t + δ) * -ξ)) * y (t + δ)) := by ring
    simp_rw [hreindex]
    rw [Finset.sum_comm]
    have hinner : ∀ δ : ZMod L,
        (∑ t : ZMod L, ZMod.stdAddChar (δ * ξ) * (x t * y (t + δ))) =
          ZMod.stdAddChar (δ * ξ) * (c : ℂ) := by
      intro δ
      rw [← Finset.mul_sum]
      congr 1
      have hsum : (∑ t : ZMod L, x t * y (t + δ)) = ((seqCrossCorr (S i) (S j) δ : ℕ) : ℂ) := by
        simp only [x, y, seqCrossCorr_def, Nat.cast_sum, Nat.cast_mul]
      rw [hsum, hc δ]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [AddChar.sum_mulShift ξ (ZMod.isPrimitive_stdAddChar L)]
    simp [hξ]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl h
  · right
    have hneg : (-ξ) = ((-1 : (ZMod L)ˣ).val * ξ) := by simp
    rw [hneg] at h
    exact (dft_natSeq_unit_invariant (S j) (-1) ξ).mpr h

private lemma zmod_exists_unit_mul_of_multiplicity_eq {p K : ℕ} (hp : p.Prime)
    {ξ₁ ξ₂ : ZMod (p ^ K)} (h₁ : ξ₁ ≠ 0) (h₂ : ξ₂ ≠ 0)
    (heq : multiplicity p ξ₁.val = multiplicity p ξ₂.val) :
    ∃ u : (ZMod (p ^ K))ˣ, u.val * ξ₁ = ξ₂ := by
  let _ : NeZero (p ^ K) := ⟨(pow_pos hp.pos K).ne'⟩
  have h₁_val : ξ₁.val ≠ 0 := fun h ↦ h₁ (by simpa [h] using (ZMod.natCast_zmod_val ξ₁).symm)
  have h₂_val : ξ₂.val ≠ 0 := fun h ↦ h₂ (by simpa [h] using (ZMod.natCast_zmod_val ξ₂).symm)
  let e := multiplicity p ξ₁.val
  let m₁ := ξ₁.val.divMaxPow p
  let m₂ := ξ₂.val.divMaxPow p
  have hm₁_cop : Nat.Coprime m₁ (p ^ K) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt h₁_val)).symm.pow_right K
  have hm₂_cop : Nat.Coprime m₂ (p ^ K) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt h₂_val)).symm.pow_right K
  let u₁ := ZMod.unitOfCoprime m₁ hm₁_cop
  let u₂ := ZMod.unitOfCoprime m₂ hm₂_cop
  refine ⟨u₂ * u₁⁻¹, ?_⟩
  have hdecomp₁ : (u₁.val : ZMod (p ^ K)) * ((p ^ e : ℕ) : ZMod (p ^ K)) = ξ₁ := by
    have hmul : m₁ * p ^ e = ξ₁.val := by
      dsimp only [m₁, e]
      rw [mul_comm, Nat.pow_multiplicity_mul_divMaxPow]
    calc (u₁.val : ZMod (p ^ K)) * ((p ^ e : ℕ) : ZMod (p ^ K))
        = (m₁ : ZMod (p ^ K)) * ((p ^ e : ℕ) : ZMod (p ^ K)) := by
          rw [ZMod.coe_unitOfCoprime]
      _ = ((m₁ * p ^ e : ℕ) : ZMod (p ^ K)) := by push_cast; rfl
      _ = (ξ₁.val : ZMod (p ^ K)) := by rw [hmul]
      _ = ξ₁ := ZMod.natCast_zmod_val ξ₁
  have hdecomp₂ : (u₂.val : ZMod (p ^ K)) * ((p ^ e : ℕ) : ZMod (p ^ K)) = ξ₂ := by
    have hmul : m₂ * p ^ e = ξ₂.val := by
      dsimp only [m₂, e]
      rw [heq, mul_comm, Nat.pow_multiplicity_mul_divMaxPow]
    calc (u₂.val : ZMod (p ^ K)) * ((p ^ e : ℕ) : ZMod (p ^ K))
        = (m₂ : ZMod (p ^ K)) * ((p ^ e : ℕ) : ZMod (p ^ K)) := by
          rw [ZMod.coe_unitOfCoprime]
      _ = ((m₂ * p ^ e : ℕ) : ZMod (p ^ K)) := by push_cast; rfl
      _ = (ξ₂.val : ZMod (p ^ K)) := by rw [hmul]
      _ = ξ₂ := ZMod.natCast_zmod_val ξ₂
  calc ((u₂ * u₁⁻¹).val : ZMod (p ^ K)) * ξ₁
      = u₂.val * u₁⁻¹.val * (u₁.val * ((p ^ e : ℕ) : ZMod (p ^ K))) := by
        rw [Units.val_mul, hdecomp₁]
    _ = u₂.val * ((u₁⁻¹.val * u₁.val) * ((p ^ e : ℕ) : ZMod (p ^ K))) := by ring
    _ = u₂.val * ((p ^ e : ℕ) : ZMod (p ^ K)) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ξ₂ := hdecomp₂

private lemma zmod_primePow_sum_eq_zero_of_distinct_multiplicity {p K k : ℕ}
    (hp : p.Prime) {ξ : Fin k → ZMod (p ^ K)}
    (hdistinct : Pairwise fun r₁ r₂ ↦
      ξ r₁ ≠ 0 → ξ r₂ ≠ 0 → multiplicity p (ξ r₁).val ≠ multiplicity p (ξ r₂).val)
    (hsum : ∑ r : Fin k, ξ r = 0) :
    ∀ r : Fin k, ξ r = 0 := by
  let _ : NeZero (p ^ K) := ⟨(pow_pos hp.pos K).ne'⟩
  by_contra hnot
  push Not at hnot
  let s : Finset (Fin k) := Finset.univ.filter fun r ↦ ξ r ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨r, hr⟩ := hnot
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    Finset.exists_min_image s (fun r ↦ multiplicity p (ξ r).val) hs
  have hr₀_ne : ξ r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hr₀_val : (ξ r₀).val ≠ 0 :=
    fun h ↦ hr₀_ne (by simpa [h] using (ZMod.natCast_zmod_val (ξ r₀)).symm)
  let e₀ := multiplicity p (ξ r₀).val
  have he₀_lt_K : e₀ < K := by
    have hpow_le : p ^ e₀ ≤ (ξ r₀).val :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hr₀_val) (pow_multiplicity_dvd p (ξ r₀).val)
    have hlt_pow : p ^ e₀ < p ^ K := lt_of_le_of_lt hpow_le (ZMod.val_lt (ξ r₀))
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_pow
  have hpK_dvd : p ^ (e₀ + 1) ∣ p ^ K := Nat.pow_dvd_pow p he₀_lt_K
  have hsum_dvd : p ^ K ∣ ∑ r : Fin k, (ξ r).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hsum
  have htot_dvd : p ^ (e₀ + 1) ∣ ∑ r : Fin k, (ξ r).val := hpK_dvd.trans hsum_dvd
  have hother_dvd : ∀ r ∈ (Finset.univ : Finset (Fin k)).erase r₀, p ^ (e₀ + 1) ∣ (ξ r).val := by
    intro r hr
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    by_cases hrz : ξ r = 0
    · simp [hrz]
    · have hrs : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrz⟩
      have hle : e₀ ≤ multiplicity p (ξ r).val := hr₀_min r hrs
      have hne_e : multiplicity p (ξ r).val ≠ e₀ := hdistinct hne hrz hr₀_ne
      have hge : e₀ + 1 ≤ multiplicity p (ξ r).val := Nat.lt_of_le_of_ne hle hne_e.symm
      exact (Nat.pow_dvd_pow p hge).trans (pow_multiplicity_dvd p (ξ r).val)
  have herase_dvd : p ^ (e₀ + 1) ∣ ∑ r ∈ (Finset.univ : Finset (Fin k)).erase r₀, (ξ r).val :=
    Finset.dvd_sum hother_dvd
  rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (ξ r).val) (Finset.mem_univ r₀)] at htot_dvd
  have hr₀_dvd : p ^ (e₀ + 1) ∣ (ξ r₀).val := (Nat.dvd_add_left herase_dvd).mp htot_dvd
  have hle' : e₀ + 1 ≤ e₀ :=
    (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hr₀_val).mp hr₀_dvd
  omega

private lemma dft_primePow_supp_prod_zero {p K k : ℕ} (hp : p.Prime)
    {S : Fin K → ZMod (p ^ K) → ℕ} (idx : Fin k → Fin K) (hidx : Function.Injective idx)
    (ξ : Fin k → ZMod (p ^ K)) :
    let _ : NeZero (p ^ K) := ⟨(pow_pos hp.pos K).ne'⟩
    IsPairwiseSI S →
    (∏ r : Fin k, 𝓕 (fun t ↦ (S (idx r) t : ℂ)) (ξ r)) ≠ 0 →
    ∑ r : Fin k, ξ r = 0 →
    ∀ r : Fin k, ξ r = 0 := by
  intro _ hpair hprod hsum
  refine zmod_primePow_sum_eq_zero_of_distinct_multiplicity hp
    (fun r₁ r₂ hr hne₁ hne₂ heq ↦ ?_) hsum
  obtain ⟨u, hu⟩ := zmod_exists_unit_mul_of_multiplicity_eq hp hne₁ hne₂ heq
  have h1_ne : 𝓕 (fun t ↦ (S (idx r₁) t : ℂ)) (ξ r₁) ≠ 0 :=
    fun hz ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ r₁) hz)
  have h2_ne : 𝓕 (fun t ↦ (S (idx r₂) t : ℂ)) (ξ r₂) ≠ 0 :=
    fun hz ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ r₂) hz)
  have h1_ne' : 𝓕 (fun t ↦ (S (idx r₁) t : ℂ)) (ξ r₂) ≠ 0 := by
    rw [← hu]
    exact fun hz ↦ h1_ne ((dft_natSeq_unit_invariant (S (idx r₁)) u (ξ r₁)).mpr hz)
  rcases dft_natSeq_disjoint_of_pairwiseSI hpair (hidx.ne hr) hne₂ with hz1 | hz2
  · exact h1_ne' hz1
  · exact h2_ne hz2

/-- Core Fourier–cyclotomic–ultrametric shift-invariance theorem on `ZMod (p ^ K)`: any family of
`ℕ`-valued `ZMod (p ^ K)` sequences satisfying pairwise shift invariance is completely shift
invariant, with `k`-wise normalized cross-correlation equal to the product of duty factors. -/
theorem pairwiseSI_primePow_completelySI {p K : ℕ} (hp : p.Prime)
    {S : Fin K → ZMod (p ^ K) → ℕ} :
    let _ : NeZero (p ^ K) := ⟨(pow_pos hp.pos K).ne'⟩
    IsPairwiseSI S →
    IsCompletelySI S ∧
      ∀ (k : ℕ) (_ : 1 ≤ k) (idx : Fin k → Fin K) (_ : Function.Injective idx)
        (shift : Fin k → ZMod (p ^ K)),
        kWiseNormCrossCorr (fun r ↦ S (idx r)) shift =
          ∏ r : Fin k, dutyFactor (S (idx r)) := by
  intro _ hpair
  let L := p ^ K
  have hval : ∀ (k : ℕ) (idx : Fin k → Fin K), Function.Injective idx →
      ∀ shift : Fin k → ZMod L,
        kWiseNormCrossCorr (fun r ↦ S (idx r)) shift =
          ∏ r : Fin k, dutyFactor (S (idx r)) := by
    intro k idx hidx shift
    let f : Fin k → ZMod L → ℂ := fun r t ↦ (S (idx r) t : ℂ)
    have hf_inv : ∀ (r : Fin k) (t : ZMod L),
        f r t = (L : ℂ)⁻¹ * ∑ ξ : ZMod L, ZMod.stdAddChar (ξ * t) * 𝓕 (f r) ξ := by
      intro r t
      have h := congr_fun (ZMod.dft.symm_apply_apply (f r)) t
      rw [ZMod.invDFT_apply, smul_eq_mul] at h
      simpa only [smul_eq_mul] using h.symm
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hexpand : ((kWiseCrossCorr (fun r ↦ S (idx r)) shift : ℕ) : ℂ) =
        ((L : ℂ)⁻¹) ^ k * ∑ ξ : Fin k → ZMod L,
          (∏ r : Fin k, ZMod.stdAddChar (ξ r * shift r) * 𝓕 (f r) (ξ r)) *
            ∑ t : ZMod L, ZMod.stdAddChar ((∑ r : Fin k, ξ r) * t) := by
      calc ((kWiseCrossCorr (fun r ↦ S (idx r)) shift : ℕ) : ℂ)
          = ∑ t : ZMod L, ∏ r : Fin k, f r (t + shift r) := by
            simp only [kWiseCrossCorr_apply, f, Nat.cast_sum, Nat.cast_prod, L]
        _ = ∑ t : ZMod L, ∏ r : Fin k, ((L : ℂ)⁻¹ *
              ∑ ξ : ZMod L, ZMod.stdAddChar (ξ * (t + shift r)) * 𝓕 (f r) ξ) := by
            refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun r _ ↦
              hf_inv r (t + shift r)
        _ = ∑ t : ZMod L, ((L : ℂ)⁻¹) ^ k *
              ∏ r : Fin k, ∑ ξ : ZMod L,
                (ZMod.stdAddChar (ξ * shift r) * 𝓕 (f r) ξ) * ZMod.stdAddChar (ξ * t) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
            congr 1
            refine Finset.prod_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [mul_add, AddChar.map_add_eq_mul]
            ring
        _ = ((L : ℂ)⁻¹) ^ k * ∑ t : ZMod L, ∑ ξ : Fin k → ZMod L,
              ∏ r : Fin k, (ZMod.stdAddChar (ξ r * shift r) * 𝓕 (f r) (ξ r)) *
                ZMod.stdAddChar (ξ r * t) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            exact Fintype.prod_sum fun r ξ ↦
              (ZMod.stdAddChar (ξ * shift r) * 𝓕 (f r) ξ) * ZMod.stdAddChar (ξ * t)
        _ = ((L : ℂ)⁻¹) ^ k * ∑ ξ : Fin k → ZMod L,
              (∏ r : Fin k, ZMod.stdAddChar (ξ r * shift r) * 𝓕 (f r) (ξ r)) *
                ∑ t : ZMod L, ZMod.stdAddChar ((∑ r : Fin k, ξ r) * t) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.prod_mul_distrib]
            congr 1
            have hchar : (∏ r : Fin k, ZMod.stdAddChar (ξ r * t)) =
                ZMod.stdAddChar ((∑ r : Fin k, ξ r) * t) := by
              rw [Finset.sum_mul, addChar_map_sum]
            rw [hchar]
    have hterm_zero : ∀ ξ : Fin k → ZMod L, ξ ≠ 0 →
        (∏ r : Fin k, ZMod.stdAddChar (ξ r * shift r) * 𝓕 (f r) (ξ r)) *
          (∑ t : ZMod L, ZMod.stdAddChar ((∑ r : Fin k, ξ r) * t)) = 0 := by
      intro ξ hξ
      by_cases hsum : ∑ r : Fin k, ξ r = 0
      · have hprod : (∏ r : Fin k, 𝓕 (f r) (ξ r)) = 0 := by
          by_contra hne
          exact hξ (funext (dft_primePow_supp_prod_zero hp idx hidx ξ hpair hne hsum))
        rw [Finset.prod_mul_distrib, hprod, mul_zero, zero_mul]
      · simp_rw [mul_comm (∑ r : Fin k, ξ r)]
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L)]
        simp [hsum]
    rw [Finset.sum_eq_single (0 : Fin k → ZMod L)
      (fun ξ _ hξ ↦ hterm_zero ξ hξ)
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)] at hexpand
    have hzero_term : (∏ r : Fin k, ZMod.stdAddChar ((0 : Fin k → ZMod L) r * shift r) *
        𝓕 (f r) ((0 : Fin k → ZMod L) r)) *
          (∑ t : ZMod L, ZMod.stdAddChar ((∑ r : Fin k, (0 : Fin k → ZMod L) r) * t)) =
        (∏ r : Fin k, ((∑ t : ZMod L, S (idx r) t : ℕ) : ℂ)) * (L : ℂ) := by
      simp only [Pi.zero_apply, zero_mul, AddChar.map_zero_eq_one, one_mul, ZMod.dft_apply_zero,
        Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, f, Nat.cast_sum]
    rw [hzero_term] at hexpand
    have hrat_c : ((kWiseNormCrossCorr (fun r ↦ S (idx r)) shift : ℚ) : ℂ) =
        ((∏ r : Fin k, dutyFactor (S (idx r)) : ℚ) : ℂ) := by
      rw [kWiseNormCrossCorr_apply]
      simp only [dutyFactor_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_prod]
      rw [hexpand]
      dsimp only [L] at hL_ne ⊢
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, inv_pow]
      field_simp
    exact Rat.cast_injective hrat_c
  refine ⟨fun k hk idx hidx ↦ ⟨∏ r : Fin k, dutyFactor (S (idx r)), hval k idx hidx⟩,
    fun k _ idx hidx shift ↦ hval k idx hidx shift⟩

/-- Theorem (`\label{thm:duty}`, `main.tex:1049-1053`, Theorem 3 of Zhang–Shum–Wong): if `p` is
prime, `1 ≤ K`, and `S : Fin K → ZMod (p ^ K) → ℕ` are `K` pairwise shift-invariant binary
sequences with duty factors `n i / p` and common minimum period `p ^ K`, then `S` is completely
shift invariant with `kWiseNormCrossCorr = ∏ r, (n (idx r) : ℚ) / p`, each `n i ≤ p`, and at
least one sequence has nonzero DFT at a unit frequency in `ZMod (p ^ K)`. -/
theorem thm_duty {p K : ℕ} (hp : p.Prime) (hK : 1 ≤ K)
    (S : Fin K → ZMod (p ^ K) → ℕ) (n : Fin K → ℕ) :
    let _ : NeZero (p ^ K) := ⟨(pow_pos hp.pos K).ne'⟩
    (∀ i : Fin K, IsBinarySeq (S i)) →
    (∀ i : Fin K, dutyFactor (S i) = (n i : ℚ) / (p : ℚ)) →
    IsMinimalCommonPeriod (p ^ K) S →
    IsPairwiseSI S →
    IsCompletelySI S ∧
      (∀ (k : ℕ) (_ : 1 ≤ k) (idx : Fin k → Fin K) (_ : Function.Injective idx)
        (shift : Fin k → ZMod (p ^ K)),
        kWiseNormCrossCorr (fun r ↦ S (idx r)) shift =
          ∏ r : Fin k, (n (idx r) : ℚ) / (p : ℚ)) ∧
      (∀ i : Fin K, n i ≤ p) ∧
      (∃ i : Fin K, ∃ ξ : ZMod (p ^ K), IsUnit ξ ∧ 𝓕 (fun t ↦ (S i t : ℂ)) ξ ≠ 0) := by
  intro _ hbin hduty hmin hpair
  obtain ⟨hcomp, hval⟩ := pairwiseSI_primePow_completelySI hp hpair
  have hn_le : ∀ i : Fin K, n i ≤ p := fun i ↦ by
    have hsum_le : (∑ t : ZMod (p ^ K), S i t) ≤ p ^ K := by
      have hterm : ∀ t : ZMod (p ^ K), S i t ≤ 1 := fun t ↦ by
        rcases (isBinarySeq_iff.mp (hbin i)) t with h0 | h1 <;> omega
      calc ∑ t : ZMod (p ^ K), S i t
          ≤ ∑ _t : ZMod (p ^ K), 1 := Finset.sum_le_sum fun t _ ↦ hterm t
        _ = p ^ K := by simp
    have hd_le : dutyFactor (S i) ≤ 1 := by
      rw [dutyFactor_def]
      exact (div_le_one (Nat.cast_pos.mpr (pow_pos hp.pos K))).mpr (by exact_mod_cast hsum_le)
    rw [hduty i, div_le_one (Nat.cast_pos.mpr hp.pos)] at hd_le
    exact Nat.cast_le.mp hd_le
  have hunit_dft : ∃ i : Fin K, ∃ ξ : ZMod (p ^ K),
      IsUnit ξ ∧ 𝓕 (fun t ↦ (S i t : ℂ)) ξ ≠ 0 := by
    by_contra hno
    push Not at hno
    have hnot_per := hmin (p ^ (K - 1)) (pow_pos hp.pos (K - 1))
      (Nat.pow_lt_pow_right hp.one_lt (by omega : K - 1 < K))
    apply hnot_per
    intro i t
    let f : ZMod (p ^ K) → ℂ := fun x ↦ (S i x : ℂ)
    have hL_ne : ((p ^ K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos K).ne'
    have hterm : ∀ ξ : ZMod (p ^ K),
        ZMod.stdAddChar (ξ * (t + ((p ^ (K - 1) : ℕ) : ZMod (p ^ K)))) * 𝓕 f ξ =
          ZMod.stdAddChar (ξ * t) * 𝓕 f ξ := fun ξ ↦ by
      by_cases hu : IsUnit ξ
      · simp [f, hno i ξ hu]
      · have hnot_cop : ¬ Nat.Coprime ξ.val (p ^ K) := by
          intro hcop
          have hunit : IsUnit ((ξ.val : ZMod (p ^ K))) := by
            rw [← ZMod.coe_unitOfCoprime ξ.val hcop]
            exact Units.isUnit _
          rw [ZMod.natCast_zmod_val] at hunit
          exact hu hunit
        have hdvd_p : p ∣ ξ.val :=
          hp.dvd_iff_not_coprime.mpr fun hcop ↦ hnot_cop (hcop.symm.pow_right K)
        have hmul0 : ξ * ((p ^ (K - 1) : ℕ) : ZMod (p ^ K)) = 0 := by
          obtain ⟨q, hq⟩ := hdvd_p
          have hval_mul : ξ.val * p ^ (K - 1) = p ^ K * q := by
            calc ξ.val * p ^ (K - 1) = (p * q) * p ^ (K - 1) := by rw [hq]
              _ = (p * p ^ (K - 1)) * q := by ring
              _ = p ^ K * q := by
                  conv_rhs => rw [← Nat.sub_add_cancel hK, pow_succ']
          rw [← ZMod.natCast_zmod_val ξ, ← Nat.cast_mul, hval_mul, Nat.cast_mul,
            ZMod.natCast_self, zero_mul]
        rw [mul_add, hmul0, add_zero]
    have hinv1 := congr_fun (ZMod.dft.symm_apply_apply f) (t + ((p ^ (K - 1) : ℕ) : ZMod (p ^ K)))
    have hinv2 := congr_fun (ZMod.dft.symm_apply_apply f) t
    rw [ZMod.invDFT_apply, smul_eq_mul] at hinv1 hinv2
    have hfeq : f (t + ((p ^ (K - 1) : ℕ) : ZMod (p ^ K))) = f t := by
      rw [← hinv1, ← hinv2]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simpa only [smul_eq_mul] using hterm ξ
    exact Nat.cast_inj.mp hfeq
  refine ⟨hcomp, fun k hk idx hidx shift ↦ ?_, hn_le, hunit_dft⟩
  rw [hval k hk idx hidx shift]
  exact Finset.prod_congr rfl fun r _ ↦ hduty (idx r)

/-- All non-disjoint GPSEDFs in `ZMod v` yield pairwise shift-invariant binary sequences with
common period dividing `v` (`main.tex:1055`). -/
theorem isNonDisjointGPSEDF_isPairwiseSI {ι : Type*} [Fintype ι] {v m : ℕ} [NeZero v]
    {k : ι → ℕ} {F : ι → Finset (ZMod v)} (hF : IsNonDisjointGPSEDF v m k F) :
    IsPairwiseSI (fun i ↦ seqOfFinset (F i)) := by
  rw [isNonDisjointGPSEDF_iff] at hF
  rw [isPairwiseSI_iff_seqCrossCorr]
  intro i j hij
  exact ⟨(k j * k i) / v, fun τ ↦ by rw [seqCrossCorr_seqOfFinset, hF.2.2.2 hij.symm τ]⟩

/-- Converse correspondence (`main.tex:1055`): any pairwise shift-invariant family of binary
sequences `S : ι → ZMod L → ℕ` yields a non-disjoint GPSEDF `fun i ↦ finsetOfSeq (S i)` in
`ZMod L` with set sizes `seqWeight (S i)`. -/
theorem isPairwiseSI_isNonDisjointGPSEDF {ι : Type*} [Fintype ι] {L : ℕ} [NeZero L]
    {S : ι → ZMod L → ℕ} (hbin : ∀ i : ι, IsBinarySeq (S i)) (hpair : IsPairwiseSI S) :
    IsNonDisjointGPSEDF L (Fintype.card ι) (fun i ↦ seqWeight (S i))
      (fun i ↦ finsetOfSeq (S i)) := by
  refine IsNonDisjointGPSEDF.of_const (ZMod.card L) rfl (fun i ↦ card_finsetOfSeq (hbin i)) ?_
  intro i j hij
  obtain ⟨c, hc⟩ := isPairwiseSI_iff_seqCrossCorr.mp hpair hij.symm
  refine ⟨c, fun g ↦ ?_⟩
  rw [← (thm_bin_seq_sets (hbin j) (hbin i)).1 g, hc g]

/-- Application (`main.tex:1055`): for prime `p` and `2 < K`, the explicit `gpsedfBlockSeq`
sequences from Corollary `cor_powers_i` (`a j = p ^ (K - j)`, `b = p`, `η = 1`) form a
non-disjoint `(p ^ K, K, p ^ (K - 1), p ^ (K - 2))`-PSEDF, have binary entries, duty factors
`1 / p`, common minimum period `p ^ K`, pairwise shift invariance, and hence by `thm_duty` are
completely shift invariant with normalized `k`-wise cross-correlation `(1 / p) ^ k`. -/
theorem cor_powers_i_completelySI {p K : ℕ} (hp : p.Prime) (hK : 2 < K) :
    let _ : NeZero (p ^ K) := ⟨(pow_pos hp.pos K).ne'⟩
    let S : Fin K → ZMod (p ^ K) → ℕ :=
      fun i ↦ gpsedfBlockSeq (p ^ K) (p ^ (K - i.1)) (p ^ (K - (i.1 + 1))) 1
    let A : Fin K → Finset (ZMod (p ^ K)) := fun i ↦ finsetOfSeq (S i)
    IsNonDisjointPSEDF (p ^ K) K (p ^ (K - 1)) (p ^ (K - 2)) A ∧
      IsMinimalCommonPeriod (p ^ K) S ∧
      (∀ i : Fin K, dutyFactor (S i) = 1 / (p : ℚ)) ∧
      IsPairwiseSI S ∧
      IsCompletelySI S ∧
      (∀ (k : ℕ) (_ : 1 ≤ k) (idx : Fin k → Fin K) (_ : Function.Injective idx)
        (shift : Fin k → ZMod (p ^ K)),
        kWiseNormCrossCorr (fun r ↦ S (idx r)) shift = (1 / (p : ℚ)) ^ k) := by
  intro _ S A
  let a : Fin (K + 1) → ℕ := fun j ↦ p ^ (K - j.1)
  let b : Fin K → ℕ := fun _ ↦ p
  let η : Fin K → ℕ := fun _ ↦ 1
  have ha : ∀ j : Fin (K + 1), 0 < a j := fun j ↦ pow_pos hp.pos _
  have hb : ∀ i : Fin K, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ := fun i ↦ by
    refine ⟨hp.two_le, ?_⟩
    dsimp [a, b]
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ K - i.1), pow_succ']
    rfl
  have hη : ∀ i : Fin K, 1 ≤ η i ∧ η i ≤ b i - 1 := fun i ↦ by
    have := hp.two_le; dsimp [η, b]; omega
  obtain ⟨hgp, _⟩ := gpsedfBlockSet_isNonDisjointGPSEDF a b η ha hb hη
  have hk_eq : (fun i : Fin K ↦ η i * a i.succ * (a 0 / a i.castSucc)) = fun _ ↦ p ^ (K - 1) := by
    ext i
    dsimp [η, a]
    rw [one_mul, Nat.div_eq_of_eq_mul_left (pow_pos hp.pos (K - i.1))
      (Nat.pow_sub_mul_pow p (Nat.sub_le K i.1)).symm, ← pow_add]
    congr 1; omega
  have hgp' : IsNonDisjointGPSEDF (p ^ K) K (fun _ ↦ p ^ (K - 1)) A := by
    have : NeZero (a 0) := ⟨(ha 0).ne'⟩
    rw [isNonDisjointGPSEDF_iff] at hgp ⊢
    refine ⟨ZMod.card _, Fintype.card_fin K, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
    · have h1 := hgp.2.2.1 i
      rw [congrFun hk_eq i, gpsedfBlockSet_def] at h1
      dsimp only [a, η] at h1
      exact h1
    · have h2 := hgp.2.2.2 hij g
      rw [congrFun hk_eq i, congrFun hk_eq j, gpsedfBlockSet_def, gpsedfBlockSet_def] at h2
      dsimp only [a, η] at h2
      exact h2
  have hlam : (p ^ (K - 1) * p ^ (K - 1)) / p ^ K = p ^ (K - 2) := by
    have h2 : p ^ (K - 1) * p ^ (K - 1) = p ^ (K - 2) * p ^ K := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h2, Nat.mul_div_cancel _ (pow_pos hp.pos K)]
  have hpse : IsNonDisjointPSEDF (p ^ K) K (p ^ (K - 1)) (p ^ (K - 2)) A := by
    rw [isNonDisjointGPSEDF_iff] at hgp'
    rw [isNonDisjointPSEDF_iff]
    refine ⟨hgp'.1, hgp'.2.1, hgp'.2.2.1, fun i j hij g ↦ ?_⟩
    rw [hgp'.2.2.2 hij g, hlam]
  have hbin : ∀ i : Fin K, IsBinarySeq (S i) := fun i ↦
    isBinarySeq_gpsedfBlockSeq (p ^ K) (p ^ (K - i.1)) (p ^ (K - (i.1 + 1))) 1
  have hS_seq : (fun i : Fin K ↦ seqOfFinset (A i)) = S := funext fun i ↦
    seqOfFinset_finsetOfSeq (hbin i)
  have hpair : IsPairwiseSI S := by
    rw [← hS_seq]
    exact isNonDisjointGPSEDF_isPairwiseSI hgp'
  have hduty : ∀ i : Fin K, dutyFactor (S i) = (1 : ℕ) / (p : ℚ) := fun i ↦ by
    rw [dutyFactor_eq_seqWeight_div, ← card_finsetOfSeq (hbin i),
      (isNonDisjointPSEDF_iff.mp hpse).2.2.1 i]
    have hpK : p ^ K = p * p ^ (K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ K), pow_succ']
    have hpk1_ne : ((p ^ (K - 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_pos hp.pos (K - 1)).ne'
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [hpK, Nat.cast_mul, Nat.cast_one]
    field_simp
  have hmin : IsMinimalCommonPeriod (p ^ K) S := by
    intro d hd0 hd_lt hper
    let i0 : Fin K := ⟨0, by omega⟩
    have hper0 := hper i0
    have hS0 : ∀ t : ZMod (p ^ K), S i0 t = if t.val < p ^ (K - 1) then 1 else 0 := fun t ↦ by
      simp [S, gpsedfBlockSeq_apply, i0, Nat.mod_eq_of_lt (ZMod.val_lt t)]
    have h0_eq := hper0 0
    rw [zero_add, hS0, hS0, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt] at h0_eq
    have hp1_pos : 0 < p ^ (K - 1) := pow_pos hp.pos (K - 1)
    simp only [hp1_pos, ↓reduceIte] at h0_eq
    have hd_lt1 : d < p ^ (K - 1) := by
      by_contra hge
      simp only [hge, ↓reduceIte] at h0_eq
      exact zero_ne_one h0_eq
    let t₀ : ZMod (p ^ K) := ((p ^ (K - 1) - 1 : ℕ) : ZMod (p ^ K))
    have ht0_lt : p ^ (K - 1) - 1 < p ^ K :=
      lt_of_lt_of_le (Nat.sub_lt hp1_pos Nat.one_pos)
        (Nat.pow_le_pow_right hp.pos (by omega))
    have hsum_ge : p ^ (K - 1) ≤ (p ^ (K - 1) - 1) + d := by omega
    have hsum_lt : (p ^ (K - 1) - 1) + d < p ^ K := by
      have h2p : 2 * p ^ (K - 1) ≤ p * p ^ (K - 1) :=
        Nat.mul_le_mul_right _ hp.two_le
      have hpK : p * p ^ (K - 1) = p ^ K := by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ K), pow_succ']
      omega
    have hper_t0 := hper0 t₀
    rw [hS0, hS0] at hper_t0
    have hv1 : t₀.val = p ^ (K - 1) - 1 := by
      dsimp only [t₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht0_lt]
    have hv2 : (t₀ + (d : ZMod (p ^ K))).val = (p ^ (K - 1) - 1) + d := by
      dsimp only [t₀]; rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
    rw [hv1, hv2] at hper_t0
    simp only [show p ^ (K - 1) - 1 < p ^ (K - 1) from Nat.sub_lt hp1_pos Nat.one_pos,
      ↓reduceIte, show ¬ ((p ^ (K - 1) - 1) + d < p ^ (K - 1)) by omega] at hper_t0
    exact zero_ne_one hper_t0
  obtain ⟨hcomp, hval, _, _⟩ := thm_duty hp (by omega) S (fun _ ↦ 1) hbin hduty hmin hpair
  refine ⟨hpse, hmin, ?_, hpair, hcomp, fun k hk idx hidx shift ↦ ?_⟩
  · simpa using hduty
  · simpa using hval k hk idx hidx shift

/-- Example (`main.tex:1057-1059`): applying `cor_3sets` in `ZMod 30` with `a = ![6, 15, 10]`
gives a non-disjoint `(30, 3; 15, 10, 6)`-GPSEDF with `λ`-matrix `!![0, 5, 3; 5, 0, 2; 3, 2, 0]`
and pairwise shift-invariant binary sequences (Example 1 of Zhang–Shum–Wong). -/
theorem example_zsw_30 :
    let a : Fin 3 → ℕ := ![6, 15, 10]
    let H : Fin 3 → Finset (ZMod 30) := fun i ↦
      (Finset.range (Nat.gcd (a i) (a (i + 1)))).biUnion fun r : ℕ ↦
        (Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod 30))).image
          (((r : ℕ) : ZMod 30) + ·)
    IsNonDisjointGPSEDF 30 3 ![15, 10, 6] H ∧
      Finset.gpsedfLambdaMatrix 30 ![15, 10, 6] = !![0, 5, 3; 5, 0, 2; 3, 2, 0] ∧
      IsPairwiseSI (fun i ↦ seqOfFinset (H i)) := by
  intro a H
  have hcor := (cor_3sets (by decide : 1 ≤ 30) a
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a])
    (fun i ↦ by fin_cases i <;> decide)).1
  have hk_eq : (fun i : Fin 3 ↦ (30 / a i) * Nat.gcd (a i) (a (i + 1))) = ![15, 10, 6] := by
    ext i; fin_cases i <;> decide
  rw [hk_eq] at hcor
  have hmat : Finset.gpsedfLambdaMatrix 30 ![15, 10, 6] = !![0, 5, 3; 5, 0, 2; 3, 2, 0] := by
    ext i j; simp only [Finset.gpsedfLambdaMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  exact ⟨hcor, hmat, isNonDisjointGPSEDF_isPairwiseSI hcor⟩

end ShiftInvariant

/-! ### Strong Circular External Difference Families (`main.tex:1062`) -/

section SCEDFApplications

/-- Every classical `2`-set `(v, 2, k, lam)`-SEDF is a classical `(v, 2, k; lam)`-SCEDF
(`main.tex:1062`), applied in particular to `cor_classical_sedf` and
`thm_classical_sedf_hucJefNep`. -/
theorem thm_classical_sedf_to_scedf_two {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k lam : ℕ} {F : Fin 2 → Finset G} (hF : IsStrongEDF v 2 k lam F) :
    IsStrongCircularEDF v 2 k lam F := by
  rw [Finset.isStrongEDF_iff] at hF
  rw [Finset.isStrongCircularEDF_iff]
  refine ⟨hF.1, hF.2.2.1, hF.2.2.2.1, fun j g hg ↦ ?_⟩
  rcases finTwo_eq j with rfl | rfl
  · have hsucc : Finset.finSuccMod (0 : Fin 2) = 1 := by
      rw [Finset.finSuccMod_eq_add_one]; decide
    have h1 : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
    have hdiff := hF.2.2.2.2 1 g hg
    rw [h1, Finset.sum_singleton] at hdiff
    rwa [hsucc]
  · have hsucc : Finset.finSuccMod (1 : Fin 2) = 0 := by
      rw [Finset.finSuccMod_eq_add_one]; decide
    have h0 : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have hdiff := hF.2.2.2.2 0 g hg
    rw [h0, Finset.sum_singleton] at hdiff
    rwa [hsucc]

/-- Explicit classical `2`-set SCEDF instances arising from `cor_classical_sedf` and
`thm_classical_sedf_hucJefNep` (`main.tex:1062`). -/
theorem cor_classical_scedf_families :
    (∀ {h₁ h₂ h₃ h₄ : ℕ}, 1 ≤ h₁ → 1 ≤ h₂ → 1 ≤ h₃ → 1 ≤ h₄ → h₁ * h₃ = h₂ * h₄ →
      let v := (h₁ * h₃) ^ 2 + 1
      let A : Finset (ZMod v) := (Finset.range h₃).biUnion fun i ↦
        (Finset.range h₁).image fun α ↦ ((i * h₁ * h₂ + α : ℕ) : ZMod v)
      let B : Finset (ZMod v) := (Finset.range h₄).biUnion fun i ↦
        (Finset.Icc 1 h₂).image fun β ↦
          ((i * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁ : ℕ) : ZMod v)
      IsStrongCircularEDF v 2 (h₁ * h₃) 1 ![A, B]) ∧
    (∀ {a : ℕ}, 1 ≤ a →
      let v := 4 * a ^ 2 + 1
      let A : Finset (ZMod v) :=
        ((Finset.range a).image (Nat.cast : ℕ → ZMod v)) ∪
          ((Finset.Ico (2 * a) (3 * a)).image (Nat.cast : ℕ → ZMod v))
      let B : Finset (ZMod v) := (Finset.Icc 1 a).biUnion fun i ↦
        {(((4 * i - 1) * a : ℕ) : ZMod v), ((4 * i * a : ℕ) : ZMod v)}
      IsStrongCircularEDF v 2 (2 * a) 1 ![A, B]) :=
  ⟨fun hh₁ hh₂ hh₃ hh₄ heq ↦ thm_classical_sedf_to_scedf_two
      (cor_classical_sedf hh₁ hh₂ hh₃ hh₄ heq),
    fun ha ↦ thm_classical_sedf_to_scedf_two (thm_classical_sedf_hucJefNep ha)⟩

/-- Any non-disjoint `(v, m, k, lam)`-PSEDF with `2 ≤ m` is a non-disjoint `(v, m, k; lam)`-SCEDF
(`main.tex:1062`). -/
theorem thm_nondisjoint_psedf_to_scedf {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v m k lam : ℕ} (hm : 2 ≤ m) {F : Fin m → Finset G} (hF : IsNonDisjointPSEDF v m k lam F) :
    IsNonDisjointSCEDF v m k lam F :=
  hF.isNonDisjointSCEDF hm

/-- Corollary (`main.tex:1062`): in contrast with classical abelian SCEDFs (which cannot exist
with `m ≥ 3` and `k ≥ 1`), non-disjoint SCEDFs exist in cyclic groups `ZMod (2 ^ m)` for every
number of sets `m ≥ 2`. -/
theorem cor_nondisjoint_scedf_exists {m : ℕ} (hm : 2 ≤ m) :
    let _ : NeZero (2 ^ m) := ⟨(pow_pos (by decide : 0 < 2) m).ne'⟩
    ∃ F : Fin m → Finset (ZMod (2 ^ m)),
      IsNonDisjointSCEDF (2 ^ m) m (2 ^ (m - 1)) (2 ^ (m - 2)) F := by
  intro _
  obtain ⟨F, hF, _⟩ := thm_hucNg_ii (N := m) (by omega)
  exact ⟨F, thm_nondisjoint_psedf_to_scedf hm hF⟩

end SCEDFApplications

end

end Papers.arxiv_2403_16284
