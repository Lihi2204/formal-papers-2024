module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Tuvi Etzion, Ron M.
   Roth, "On Nearly Perfect Covering Codes", arXiv:2405.00258, https://arxiv.org/abs/2405.00258,
   DOI: https://doi.org/10.1109/tit.2025.3528303. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00258.Structure

/-!
# Elementary Constructions of Nearly Perfect 1-Covering Codes and Type A Characterization

This module formalizes Section III and Erratum 2 of Boruchovsky, Etzion,
and Roth, *On Nearly Perfect Covering Codes* (`main.tex`), on
canonical `TauCeti` and `PaperLib` carriers:

1. **Extended zeroed `1`-perfect codes and odd/even translates**:
   Instantiates `\label{lem:puncturePer}` (`lem_puncturePer`),
   `\label{lem:dist_x_ExHammE}` (`lem_dist_x_ExHammE_one`, `_two`, `_three`),
   weight parity of odd/even translates (`odd_hammingNorm_of_mem_isOddTranslateOf`,
   `even_hammingNorm_of_mem_isEvenTranslateOf`), and the weight-`1` / weight-`2`
   counts `card_weight_one_of_isOddTranslateOf` and
   `card_weight_two_of_isEvenTranslateOf` from `NonlinearPerfect`.
2. **General construction `\label{thm:Con_general}` and Erratum 2a**:
   Defines `conGeneralCode`, proves `erratum_thm_Con_general_disproof`
   (showing `Nat.card (conGeneralCode C₁ C₂) = 2 * M ≠ M`), and proves the repaired
   `thm_Con_general`.
3. **Three types constructions, Type I pair count, and existence of all three types**:
   `cor_con_three_types_one`, `cor_con_three_types_two`,
   `cor_con_three_types_three`, `cor_number_inter`, and
   `exists_np1cc_all_three_types`.
4. **Full characterization of Type A NP1CCs and Erratum 2b**:
   `thm_typeA_twoEx`, `cor_typeA_from_twoEx_one`,
   `cor_typeA_from_twoEx_two`, the explicit bijection
   `zeroedTypeAEquiv`, the Erratum 2b refutation
   `erratum_cor_typeA_from_twoEx_four_disproof`, and the repaired bijection
   `nonZeroedTypeATranslateEquiv`.

## Main declarations

* `lem_puncturePer`, `lem_dist_x_ExHammE_one`,
  `lem_dist_x_ExHammE_two`, `lem_dist_x_ExHammE_three`,
  `odd_hammingNorm_of_mem_isOddTranslateOf`,
  `even_hammingNorm_of_mem_isEvenTranslateOf`,
  `card_weight_one_of_isOddTranslateOf`,
  `card_weight_two_of_isEvenTranslateOf`.
* `conGeneralCode`, `conGeneralCode_def`,
  `mem_conGeneralCode`, `natCard_conGeneralCode`,
  `erratum_thm_Con_general_disproof`, `thm_Con_general`.
* `cor_con_three_types_one`, `cor_con_three_types_two`,
  `cor_con_three_types_three`, `cor_number_inter`,
  `exists_np1cc_all_three_types`.
* `thm_typeA_twoEx`, `cor_typeA_from_twoEx_one`,
  `cor_typeA_from_twoEx_two`, `zeroedTypeAEquiv`,
  `zeroedTypeAEquiv_apply`,
  `zeroedTypeAEquiv_symm_apply`,
  `erratum_cor_typeA_from_twoEx_four_disproof`,
  `nonZeroedTypeATranslateEquiv`, `nonZeroedTypeATranslateEquiv_apply`,
  `nonZeroedTypeATranslateEquiv_symm_apply`,
  `constructions_witness`.

## Source correspondence

* `main.tex` (`\label{sec:construct}`, lines 762–998):
  * Preliminaries (lines 786–795): `odd_hammingNorm_of_mem_isOddTranslateOf`,
    `even_hammingNorm_of_mem_isEvenTranslateOf`, `card_weight_one_of_isOddTranslateOf`,
    `card_weight_two_of_isEvenTranslateOf`.
  * `\label{lem:puncturePer}` (lines 798–802): `lem_puncturePer`.
  * `\label{lem:dist_x_ExHammE}` (lines 804–821): `lem_dist_x_ExHammE_one`,
    `lem_dist_x_ExHammE_two`, `lem_dist_x_ExHammE_three`.
  * `\label{thm:Con_general}` (lines 826–837): `conGeneralCode`, `natCard_conGeneralCode`,
    `erratum_thm_Con_general_disproof`, `thm_Con_general` (with Erratum 2a repair).
  * `\label{cor:con_three_types}` (lines 849–869): `cor_con_three_types_one`,
    `cor_con_three_types_two`, `cor_con_three_types_three`.
  * `\label{cor:number_inter}` (lines 893–898): `cor_number_inter`.
  * Unlabelled existence corollary (lines 920–922): `exists_np1cc_all_three_types`.
  * `\label{thm:typeA_twoEx}` (lines 927–934): `thm_typeA_twoEx`.
  * `\label{cor:typeA_from_twoEx}` (lines 965–994): `cor_typeA_from_twoEx_one`,
    `cor_typeA_from_twoEx_two`, `zeroedTypeAEquiv`,
    `erratum_cor_typeA_from_twoEx_four_disproof`, `nonZeroedTypeATranslateEquiv`
    (with Erratum 2b repair).

## Formalization Notes

* **Erratum 2a (`\label{thm:Con_general}`, lines 826–837)**: The theorem sets `M = 2 ^ (n - r - 1)`
  as the cardinality of the length-`(n - 1)` `1`-perfect codes `C₁` and `C₂` (where `n = 2 ^ r`),
  and then literally claims that `C = conGeneralCode C₁ C₂` is an `(n, M)` NP1CC. Because `C` is
  the disjoint union of `{ (c, 0) | c ∈ C₁ }` and `{ (c, 1) | c ∈ C₂ }`, its cardinality is
  `2 * M = 2 ^ (n - r) ≠ M` (as also used in the source proof line 840). This is refuted by
  `erratum_thm_Con_general_disproof` and repaired in `thm_Con_general`.
* **Erratum 2b (`\label{cor:typeA_from_twoEx}`(4), lines 987–993)**: Item (4) omits the
  "non-zeroed" restriction present in item (1), claiming a one-to-one correspondence between pairs
  `(T₁, T₂)` (even non-code translate + odd translate of extended zeroed perfect codes) and *all*
  translates of zeroed Type A NP1CCs. Every zeroed Type A NP1CC `C` (such as `linearTypeACode 1`)
  is a translate `translateCode 0 C` containing `0`, whereas `0 ∉ T₁` and `0 ∉ T₂` for every such
  pair `(T₁, T₂)`, preventing both union representation and any bijection between the two finite
  types (`erratum_cor_typeA_from_twoEx_four_disproof`). Restricting the codomain to non-zeroed
  translates repairs the bijection (`nonZeroedTypeATranslateEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Set

/-! ### Elementary binary, parity, and perfect-code helpers -/

section Helpers

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide

private lemma zmod2_pi_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)

private lemma zmod2_pi_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]

private lemma hammingDist_zmod2_eq_hammingNorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]; congr 1; ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, zmod2_neg_eq]

private lemma hammingDist_add_left_zmod2 {ι : Type*} [Fintype ι] (e x y : ι → ZMod 2) :
    hammingDist (e + x) (e + y) = hammingDist x y := by
  rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]; congr 1; abel

private lemma even_hammingNorm_add_iff {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingNorm (x + y)) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  have h := hammingNorm_add_add_two_mul_card_support_inter x y
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega

private lemma odd_hammingNorm_add_of_odd_of_even {ι : Type*} [Fintype ι] {x y : ι → ZMod 2}
    (hx : Odd (hammingNorm x)) (hy : Even (hammingNorm y)) : Odd (hammingNorm (x + y)) := by
  rw [← Nat.not_even_iff_odd] at hx ⊢
  rw [even_hammingNorm_add_iff]
  exact fun h ↦ hx (h.mpr hy)

private lemma even_hammingNorm_add_of_odd_of_odd {ι : Type*} [Fintype ι] {x y : ι → ZMod 2}
    (hx : Odd (hammingNorm x)) (hy : Odd (hammingNorm y)) : Even (hammingNorm (x + y)) := by
  rw [← Nat.not_even_iff_odd] at hx hy
  rw [even_hammingNorm_add_iff]
  exact iff_of_false hx hy

private lemma even_hammingDist_iff_even_hammingNorm {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingDist x y) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  rw [hammingDist_zmod2_eq_hammingNorm_add, even_hammingNorm_add_iff]

private lemma hammingDist_option {ι : Type*} [Fintype ι] (w w' : Option ι → ZMod 2) :
    hammingDist w w' =
      (if w none = w' none then 0 else 1) + hammingDist (w ∘ some) (w' ∘ some) := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter, Fintype.sum_option]
  congr 1
  by_cases h : w none = w' none <;> simp [h]

private lemma hammingDist_option_elim {ι : Type*} [Fintype ι] (b b' : ZMod 2)
    (c c' : ι → ZMod 2) :
    hammingDist (fun o : Option ι ↦ o.elim b c) (fun o : Option ι ↦ o.elim b' c') =
      (if b = b' then 0 else 1) + hammingDist c c' :=
  hammingDist_option _ _

private lemma filter_even_union_odd {ι : Type*} [Fintype ι] {S₁ S₂ : Set (ι → ZMod 2)}
    (h₁ : ∀ x ∈ S₁, Even (hammingNorm x)) (h₂ : ∀ x ∈ S₂, Odd (hammingNorm x)) :
    {x ∈ S₁ ∪ S₂ | Even (hammingNorm x)} = S₁ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun ⟨hx, hx_ev⟩ ↦ hx.elim id fun hx₂ ↦
      False.elim ((Nat.not_even_iff_odd.mpr (h₂ x hx₂)) hx_ev),
    fun hx₁ ↦ ⟨Or.inl hx₁, h₁ x hx₁⟩⟩

private lemma filter_odd_union_even {ι : Type*} [Fintype ι] {S₁ S₂ : Set (ι → ZMod 2)}
    (h₁ : ∀ x ∈ S₁, Even (hammingNorm x)) (h₂ : ∀ x ∈ S₂, Odd (hammingNorm x)) :
    {x ∈ S₁ ∪ S₂ | Odd (hammingNorm x)} = S₂ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun ⟨hx, hx_odd⟩ ↦ hx.elim (fun hx₁ ↦
      False.elim ((Nat.not_even_iff_odd.mpr hx_odd) (h₁ x hx₁))) id,
    fun hx₂ ↦ ⟨Or.inr hx₂, h₂ x hx₂⟩⟩

private lemma union_even_odd {ι : Type*} [Fintype ι] (S : Set (ι → ZMod 2)) :
    {x ∈ S | Even (hammingNorm x)} ∪ {x ∈ S | Odd (hammingNorm x)} = S := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hx ↦ (Nat.even_or_odd (hammingNorm x)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩

private lemma three_le_hammingDist_of_isPerfectCode_one {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 2)} (hC : IsPerfectCode C 1) {c c' : ι → ZMod 2}
    (hc : c ∈ C) (hc' : c' ∈ C) (hne : c ≠ c') : 3 ≤ hammingDist c c' := by
  have hnt : C.Nontrivial := ⟨c, hc, c', hc', hne⟩
  have hmin := (two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hnt 1).mpr
    (isPerfectCode_iff.mp hC).1
  exact hmin.trans (Set.hammingMinDist_le hc hc' hne)

private lemma natCard_of_isPerfectCode_one {ι : Type*} [Fintype ι] {r : ℕ}
    (hn : Fintype.card ι = 2 ^ r - 1) {C : Set (ι → ZMod 2)} (hC : IsPerfectCode C 1) :
    Nat.card C = 2 ^ (2 ^ r - 1 - r) := by
  have heq := (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hC).2
  have hvol : hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card ι) 1 = 2 ^ r := by
    rw [ZMod.card, hn, hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
    have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    omega
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self
  have hr_le : r ≤ 2 ^ r - 1 := by omega
  have hpow : 2 ^ (2 ^ r - 1 - r) * 2 ^ r = 2 ^ (2 ^ r - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hr_le]
  rw [hvol, ZMod.card, hn] at heq
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ r) (heq.trans hpow.symm)

private lemma isExtendedZeroedPerfect_of_card_eq {ι : Type*} [Fintype ι]
    {r : ℕ} (hn : Fintype.card ι = 2 ^ r) {S : Set (ι → ZMod 2)}
    (h0 : (0 : ι → ZMod 2) ∈ S) (heven : ∀ x ∈ S, Even (hammingNorm x))
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 ≤ hammingDist x y)
    (hcard : Nat.card S = 2 ^ (2 ^ r - 1 - r)) : IsExtendedZeroedPerfect S := by
  let _ := Classical.decEq ι
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨j, ?_, h0, heven⟩
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hpne
    have h4 := hdist x hx y hy (fun h ↦ hpne (h ▸ rfl))
    have hle := hammingDist_le_hammingDist_punctureWordAt_add_one j x y; dsimp only at hle
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [mem_hammingBall] at hz₁ hz₂
    have htri := hammingDist_triangle (punctureWordAt j x) z (punctureWordAt j y)
    rw [hammingDist_comm z (punctureWordAt j y)] at htri
    omega
  · have hcard_j : Fintype.card ({j}ᶜ : Set ι) = 2 ^ r - 1 := by
      rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton, hn]
    have hvol : hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card ({j}ᶜ : Set ι)) 1 =
        2 ^ r := by
      rw [ZMod.card, hcard_j, hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
      omega
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have hr_le : r ≤ 2 ^ r - 1 := by omega
    rw [natCard_punctureCodeAt_of_even heven, hcard, hvol, ZMod.card, hcard_j, ← pow_add,
      Nat.sub_add_cancel hr_le]

end Helpers

/-! ### 1. Extended zeroed `1`-perfect codes and odd/even translates -/

section ExtendedZeroedPrelims

variable {ι : Type*} [Fintype ι]

/-- Puncturing an extended zeroed `1`-perfect code at any coordinate `i` yields a zeroed
`1`-perfect code. -/
theorem lem_puncturePer {C : Set (ι → ZMod 2)} (hC : IsExtendedZeroedPerfect C) (i : ι) :
    IsZeroedCode (punctureCodeAt i C) ∧
      (let _ := Classical.decEq ι; IsPerfectCode (punctureCodeAt i C) 1) :=
  ⟨isZeroedCode_punctureCodeAt_of_isExtendedZeroedPerfect hC i,
   isPerfectCode_punctureCodeAt_of_isExtendedZeroedPerfect hC i⟩

/-- For an extended zeroed `1`-perfect code `C` and any odd-weight word `x`, there is a unique
codeword `c ∈ C` at Hamming distance `1` from `x`. -/
theorem lem_dist_x_ExHammE_one {C : Set (ι → ZMod 2)} (hC : IsExtendedZeroedPerfect C)
    {x : ι → ZMod 2} (hx : Odd (hammingNorm x)) : ∃! c, c ∈ C ∧ hammingDist c x = 1 :=
  existsUnique_hammingDist_one_of_isExtendedZeroedPerfect hC hx

/-- For an odd translate `T` of an extended zeroed `1`-perfect code `C` and any even-weight word
`x`, there is a unique codeword `c ∈ T` at Hamming distance `1` from `x`. -/
theorem lem_dist_x_ExHammE_two {C T : Set (ι → ZMod 2)} (hC : IsExtendedZeroedPerfect C)
    (hT : IsOddTranslateOf C T) {x : ι → ZMod 2} (hx : Even (hammingNorm x)) :
    ∃! c, c ∈ T ∧ hammingDist c x = 1 :=
  existsUnique_hammingDist_one_of_isOddTranslateOf hC hT hx

/-- For an even non-code translate `T` of an extended zeroed `1`-perfect code `C` and any
odd-weight word `x`, there is a unique codeword `c ∈ T` at Hamming distance `1` from `x`. -/
theorem lem_dist_x_ExHammE_three {C T : Set (ι → ZMod 2)} (hC : IsExtendedZeroedPerfect C)
    (hT : IsEvenTranslateOf C T) {x : ι → ZMod 2} (hx : Odd (hammingNorm x)) :
    ∃! c, c ∈ T ∧ hammingDist c x = 1 :=
  existsUnique_hammingDist_one_of_isEvenTranslateOf hC hT hx

/-- Every word in an odd translate of an extended zeroed `1`-perfect code has odd Hamming weight. -/
theorem odd_hammingNorm_of_mem_isOddTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : ∀ c ∈ C, Even (hammingNorm c)) (hT : IsOddTranslateOf C T)
    {x : ι → ZMod 2} (hx : x ∈ T) : Odd (hammingNorm x) := by
  obtain ⟨e, he_odd, rfl⟩ := hT
  have hec : e + x ∈ C := mem_translateCode.mp hx
  have hx_eq : x = e + (e + x) := (zmod2_pi_add_cancel_left e x).symm
  rw [hx_eq]
  exact odd_hammingNorm_add_of_odd_of_even he_odd (hC (e + x) hec)

/-- Every word in an even non-code translate of an extended zeroed `1`-perfect code has even
Hamming weight. -/
theorem even_hammingNorm_of_mem_isEvenTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : ∀ c ∈ C, Even (hammingNorm c)) (hT : IsEvenTranslateOf C T)
    {x : ι → ZMod 2} (hx : x ∈ T) : Even (hammingNorm x) := by
  obtain ⟨e, -, he_even, rfl⟩ := hT
  have hec : e + x ∈ C := mem_translateCode.mp hx
  have hx_eq : x = e + (e + x) := (zmod2_pi_add_cancel_left e x).symm
  rw [hx_eq, even_hammingNorm_add_iff]
  exact iff_of_true he_even (hC (e + x) hec)

/-- An odd translate of an extended zeroed `1`-perfect code contains exactly one word of
Hamming weight `1`. -/
theorem card_weight_one_of_isOddTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hT : IsOddTranslateOf C T) :
    Nat.card ↥{x ∈ T | hammingNorm x = 1} = 1 :=
  InformationTheory.card_weight_one_of_isOddTranslateOf hC hT

/-- An even non-code translate of an extended zeroed `1`-perfect code of length `2 ^ r` (`1 ≤ r`)
contains exactly `2 ^ (r - 1)` words of Hamming weight `2`. -/
theorem card_weight_two_of_isEvenTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hT : IsEvenTranslateOf C T) {r : ℕ}
    (hn : Fintype.card ι = 2 ^ r) (hr : 1 ≤ r) :
    Nat.card ↥{x ∈ T | hammingNorm x = 2} = 2 ^ (r - 1) :=
  InformationTheory.card_weight_two_of_isEvenTranslateOf hC hT hn hr

end ExtendedZeroedPrelims

/-! ### 2. General construction `\label{thm:Con_general}` and Erratum 2a -/

section GeneralConstruction

/-- The general doubling-like construction combining `C₁` (tagged by `0` at `none`) and `C₂`
(tagged by `1` at `none`). -/
def conGeneralCode {ι : Type*} (C₁ C₂ : Set (ι → ZMod 2)) : Set (Option ι → ZMod 2) :=
  {w | (w none = 0 ∧ (w ∘ some) ∈ C₁) ∨ (w none = 1 ∧ (w ∘ some) ∈ C₂)}

/-- Definitional expansion of `conGeneralCode`. -/
theorem conGeneralCode_def {ι : Type*} (C₁ C₂ : Set (ι → ZMod 2)) :
    conGeneralCode C₁ C₂ =
      {w | (w none = 0 ∧ (w ∘ some) ∈ C₁) ∨ (w none = 1 ∧ (w ∘ some) ∈ C₂)} := rfl

/-- Membership characterization of `conGeneralCode`. -/
@[simp, grind =]
theorem mem_conGeneralCode {ι : Type*} {C₁ C₂ : Set (ι → ZMod 2)} {w : Option ι → ZMod 2} :
    w ∈ conGeneralCode C₁ C₂ ↔
      (w none = 0 ∧ (w ∘ some) ∈ C₁) ∨ (w none = 1 ∧ (w ∘ some) ∈ C₂) :=
  Iff.rfl

/-- On any finite coordinate type `ι`, `conGeneralCode C₁ C₂` has cardinality
`Nat.card C₁ + Nat.card C₂`. -/
theorem natCard_conGeneralCode {ι : Type*} [Finite ι] (C₁ C₂ : Set (ι → ZMod 2)) :
    Nat.card (conGeneralCode C₁ C₂) = Nat.card C₁ + Nat.card C₂ := by
  let e : ↥C₁ ⊕ ↥C₂ ≃ ↥(conGeneralCode C₁ C₂) :=
    { toFun := Sum.elim
        (fun c ↦ ⟨fun o ↦ o.elim 0 c.1, mem_conGeneralCode.mpr (Or.inl ⟨rfl, c.2⟩)⟩)
        (fun c ↦ ⟨fun o ↦ o.elim 1 c.1, mem_conGeneralCode.mpr (Or.inr ⟨rfl, c.2⟩)⟩)
      invFun := fun w ↦
        if h : w.1 none = 0 then
          Sum.inl ⟨w.1 ∘ some, by
            rcases mem_conGeneralCode.mp w.2 with ⟨_, hc₁⟩ | ⟨h1, _⟩
            · exact hc₁
            · exact absurd (h.symm.trans h1) (by decide)⟩
        else
          Sum.inr ⟨w.1 ∘ some, by
            rcases mem_conGeneralCode.mp w.2 with ⟨h0, _⟩ | ⟨_, hc₂⟩
            · exact absurd h0 h
            · exact hc₂⟩
      left_inv := fun s ↦ by
        cases s with
        | inl c => exact congrArg Sum.inl (Subtype.ext rfl)
        | inr c => exact congrArg Sum.inr (Subtype.ext rfl)
      right_inv := fun w ↦ by
        ext o
        by_cases h : w.1 none = 0
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          cases o with
          | none => exact h.symm
          | some i => rfl
        · have h1 : w.1 none = 1 := (zmod2_eq_zero_or_one (w.1 none)).resolve_left h
          simp only [h, ↓reduceDIte, Sum.elim_inr]
          cases o with
          | none => exact h1.symm
          | some i => rfl }
  rw [← Nat.card_sum]
  exact Nat.card_congr e.symm

/-- **Repaired `\label{thm:Con_general}`**: for any `r ≥ 1`, coordinate set `ι` of size
`2 ^ r - 1`, and `1`-perfect codes `C₁, C₂ ⊆ ι → ZMod 2`, `conGeneralCode C₁ C₂` is an NP1CC of
cardinality `2 * Nat.card C₁`. -/
theorem thm_Con_general {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r - 1) {C₁ C₂ : Set (ι → ZMod 2)}
    (hC₁ : IsPerfectCode C₁ 1) (hC₂ : IsPerfectCode C₂ 1) :
    IsNP1CC (conGeneralCode C₁ C₂) ∧ Nat.card (conGeneralCode C₁ C₂) = 2 * Nat.card C₁ := by
  have hc₁ : Nat.card C₁ = 2 ^ (2 ^ r - 1 - r) := natCard_of_isPerfectCode_one hn hC₁
  have hc₂ : Nat.card C₂ = 2 ^ (2 ^ r - 1 - r) := natCard_of_isPerfectCode_one hn hC₂
  have hcard : Nat.card (conGeneralCode C₁ C₂) = 2 * Nat.card C₁ := by
    rw [natCard_conGeneralCode, hc₁, hc₂, two_mul]
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self
  have hcard_pow : Nat.card (conGeneralCode C₁ C₂) = 2 ^ (2 ^ r - r) := by
    rw [hcard, hc₁, ← pow_succ', show 2 ^ r - 1 - r + 1 = 2 ^ r - r by omega]
  have hne : (conGeneralCode C₁ C₂).Nonempty := by
    obtain ⟨c₁, hc₁_mem⟩ := hC₁.nonempty
    exact ⟨fun o ↦ o.elim 0 c₁, mem_conGeneralCode.mpr (Or.inl ⟨rfl, hc₁_mem⟩)⟩
  have hcov : coveringRadius (conGeneralCode C₁ C₂) ≤ 1 := by
    rw [coveringRadius_le_iff hne]
    intro y
    rcases zmod2_eq_zero_or_one (y none) with hy0 | hy1
    · obtain ⟨c₁, hc₁_mem, hball⟩ := (isPerfectCode_iff.mp hC₁).2 (y ∘ some)
      refine ⟨fun o ↦ o.elim 0 c₁, mem_conGeneralCode.mpr (Or.inl ⟨rfl, hc₁_mem⟩),
        mem_hammingBall.mpr ?_⟩
      rw [hammingDist_option, hy0]
      simpa [Function.comp_def] using mem_hammingBall.mp hball
    · obtain ⟨c₂, hc₂_mem, hball⟩ := (isPerfectCode_iff.mp hC₂).2 (y ∘ some)
      refine ⟨fun o ↦ o.elim 1 c₂, mem_conGeneralCode.mpr (Or.inr ⟨rfl, hc₂_mem⟩),
        mem_hammingBall.mpr ?_⟩
      rw [hammingDist_option, hy1]
      simpa [Function.comp_def] using mem_hammingBall.mp hball
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hn_opt : Fintype.card (Option ι) = 2 ^ r := by
    rw [Fintype.card_option, hn]
    omega
  exact ⟨isNP1CC_iff.mpr ⟨hne, hcov, r, hr, hn_opt, hcard_pow⟩, hcard⟩

/-- **Erratum 2a disproof**: for any `1`-perfect codes `C₁, C₂` of
length `2 ^ r - 1` (`1 ≤ r`) and size `M = 2 ^ (2 ^ r - 1 - r)`, `conGeneralCode C₁ C₂` is an
NP1CC of cardinality `2 * M ≠ M`, refuting the literal `(n, M)` size claim. -/
theorem erratum_thm_Con_general_disproof {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r - 1) {C₁ C₂ : Set (ι → ZMod 2)}
    (hC₁ : IsPerfectCode C₁ 1) (hC₂ : IsPerfectCode C₂ 1) :
    let M : ℕ := 2 ^ (2 ^ r - 1 - r)
    Nat.card C₁ = M ∧ Nat.card C₂ = M ∧
      IsNP1CC (conGeneralCode C₁ C₂) ∧
      Nat.card (conGeneralCode C₁ C₂) = 2 * M ∧
      Nat.card (conGeneralCode C₁ C₂) ≠ M := by
  intro M
  have hc₁ : Nat.card C₁ = M := natCard_of_isPerfectCode_one hn hC₁
  have hc₂ : Nat.card C₂ = M := natCard_of_isPerfectCode_one hn hC₂
  obtain ⟨hNP, hcard⟩ := thm_Con_general hr hn hC₁ hC₂
  have h2M : Nat.card (conGeneralCode C₁ C₂) = 2 * M := by rw [hcard, hc₁]
  have hM_pos : 0 < M := by positivity
  exact ⟨hc₁, hc₂, hNP, h2M, by omega⟩

end GeneralConstruction

/-! ### 3. Three types constructions, Type I count, and existence corollary -/

section ThreeTypesConstructions

private lemma isPartner_conGeneralCode_elim {ι : Type*} [Fintype ι]
    {C₁ C₂ : Set (ι → ZMod 2)} (hC₁ : IsPerfectCode C₁ 1) (hC₂ : IsPerfectCode C₂ 1)
    {w w' : Option ι → ZMod 2} (hp : IsPartner (conGeneralCode C₁ C₂) w w') :
    w none ≠ w' none ∧
      ((w none = 0 ∧ w' none = 1 ∧ (w ∘ some) ∈ C₁ ∧ (w' ∘ some) ∈ C₂) ∨
       (w none = 1 ∧ w' none = 0 ∧ (w ∘ some) ∈ C₂ ∧ (w' ∘ some) ∈ C₁)) ∧
      hammingDist w w' = 1 + hammingDist (w ∘ some) (w' ∘ some) ∧
      hammingDist (w ∘ some) (w' ∘ some) ≤ 1 := by
  have hw := mem_conGeneralCode.mp hp.1
  have hw' := mem_conGeneralCode.mp hp.2.1
  have hne : w ≠ w' := hp.2.2.1
  have hd : hammingDist w w' ≤ 2 := hp.2.2.2
  have hnone : w none ≠ w' none := by
    intro heq
    have hcomp_ne : w ∘ some ≠ w' ∘ some := fun hcomp ↦ hne <| funext fun o ↦ by
      cases o with
      | none => exact heq
      | some i => exact congrFun hcomp i
    have hdist_le : hammingDist (w ∘ some) (w' ∘ some) ≤ 2 := by
      have hopt := hammingDist_option w w'
      simp only [heq, ↓reduceIte, zero_add] at hopt
      omega
    rcases hw with ⟨hw0, hwC₁⟩ | ⟨hw1, hwC₂⟩ <;> rcases hw' with ⟨hw'0, hw'C₁⟩ | ⟨hw'1, hw'C₂⟩
    · have := three_le_hammingDist_of_isPerfectCode_one hC₁ hwC₁ hw'C₁ hcomp_ne; omega
    · exact absurd (hw0.symm.trans (heq.trans hw'1)) (by decide)
    · exact absurd (hw'0.symm.trans (heq.symm.trans hw1)) (by decide)
    · have := three_le_hammingDist_of_isPerfectCode_one hC₂ hwC₂ hw'C₂ hcomp_ne; omega
  have hdist_eq : hammingDist w w' = 1 + hammingDist (w ∘ some) (w' ∘ some) := by
    rw [hammingDist_option]
    simp [hnone]
  have hcases :
      (w none = 0 ∧ w' none = 1 ∧ (w ∘ some) ∈ C₁ ∧ (w' ∘ some) ∈ C₂) ∨
      (w none = 1 ∧ w' none = 0 ∧ (w ∘ some) ∈ C₂ ∧ (w' ∘ some) ∈ C₁) := by
    rcases hw with ⟨hw0, hwC₁⟩ | ⟨hw1, hwC₂⟩ <;> rcases hw' with ⟨hw'0, hw'C₁⟩ | ⟨hw'1, hw'C₂⟩
    · exact False.elim (hnone (hw0.trans hw'0.symm))
    · exact Or.inl ⟨hw0, hw'1, hwC₁, hw'C₂⟩
    · exact Or.inr ⟨hw1, hw'0, hwC₂, hw'C₁⟩
    · exact False.elim (hnone (hw1.trans hw'1.symm))
  exact ⟨hnone, hcases, hdist_eq, by omega⟩

/-- When `C₁` is `1`-perfect of length `2 ^ r - 1` (`1 ≤ r`), `conGeneralCode C₁ C₁` is a
Type A NP1CC. -/
theorem cor_con_three_types_one {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r - 1) {C₁ : Set (ι → ZMod 2)} (hC₁ : IsPerfectCode C₁ 1) :
    IsTypeA (conGeneralCode C₁ C₁) := by
  refine isTypeA_iff.mpr ⟨(thm_Con_general hr hn hC₁ hC₁).1, fun w _ w' _ hp ↦ ?_⟩
  obtain ⟨-, hcases, hdist_eq, hle1⟩ := isPartner_conGeneralCode_elim hC₁ hC₁ hp
  have hw_mem : w ∘ some ∈ C₁ := by rcases hcases with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
  have hw'_mem : w' ∘ some ∈ C₁ := by rcases hcases with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h
  have hcomp_eq : w ∘ some = w' ∘ some := by
    by_contra hne
    have := three_le_hammingDist_of_isPerfectCode_one hC₁ hw_mem hw'_mem hne
    omega
  rw [hdist_eq, hcomp_eq, hammingDist_self, add_zero]

/-- When `C₁, C₂` are disjoint `1`-perfect codes of length `2 ^ r - 1` (`1 ≤ r`),
`conGeneralCode C₁ C₂` is a Type B NP1CC. -/
theorem cor_con_three_types_two {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r - 1) {C₁ C₂ : Set (ι → ZMod 2)}
    (hC₁ : IsPerfectCode C₁ 1) (hC₂ : IsPerfectCode C₂ 1) (hdisj : Disjoint C₁ C₂) :
    IsTypeB (conGeneralCode C₁ C₂) := by
  refine isTypeB_iff.mpr ⟨(thm_Con_general hr hn hC₁ hC₂).1, fun w _ w' _ hp ↦ ?_⟩
  obtain ⟨-, hcases, hdist_eq, hle1⟩ := isPartner_conGeneralCode_elim hC₁ hC₂ hp
  have hcomp_ne : w ∘ some ≠ w' ∘ some := by
    intro heq
    rcases hcases with ⟨_, _, hw, hw'⟩ | ⟨_, _, hw, hw'⟩
    · exact Set.disjoint_left.mp hdisj hw (heq ▸ hw')
    · exact Set.disjoint_left.mp hdisj hw' (heq ▸ hw)
  have hpos : 1 ≤ hammingDist (w ∘ some) (w' ∘ some) := hammingDist_pos.mpr hcomp_ne
  omega

/-- When `C₁, C₂` are distinct `1`-perfect codes of length `2 ^ r - 1` (`1 ≤ r`) with nonempty
intersection, `conGeneralCode C₁ C₂` is a Type C NP1CC. -/
theorem cor_con_three_types_three {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r - 1) {C₁ C₂ : Set (ι → ZMod 2)}
    (hC₁ : IsPerfectCode C₁ 1) (hC₂ : IsPerfectCode C₂ 1)
    (hne : C₁ ≠ C₂) (hinter : (C₁ ∩ C₂).Nonempty) :
    IsTypeC (conGeneralCode C₁ C₂) := by
  classical
  have hNP : IsNP1CC (conGeneralCode C₁ C₂) := (thm_Con_general hr hn hC₁ hC₂).1
  refine isTypeC_iff_exists_typeI_and_typeII.mpr ⟨hNP, ?_, ?_⟩
  · obtain ⟨c, hc₁, hc₂⟩ := hinter
    let w₀ : Option ι → ZMod 2 := fun o ↦ o.elim 0 c
    let w₁ : Option ι → ZMod 2 := fun o ↦ o.elim 1 c
    have hw₀ : w₀ ∈ conGeneralCode C₁ C₂ := mem_conGeneralCode.mpr (Or.inl ⟨rfl, hc₁⟩)
    have hw₁ : w₁ ∈ conGeneralCode C₁ C₂ := mem_conGeneralCode.mpr (Or.inr ⟨rfl, hc₂⟩)
    have hd1 : hammingDist w₀ w₁ = 1 := by
      simp [w₀, w₁, hammingDist_option_elim]
    exact ⟨w₀, w₁, isTypeIPair_iff.mpr
      ⟨isPartner_iff.mpr ⟨hw₀, hw₁, fun h ↦ by simpa [w₀, w₁] using congrFun h none, by omega⟩,
       hd1⟩⟩
  · have hdiff : (C₁ \ C₂).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hcard_eq : C₁.toFinset.card = C₂.toFinset.card := by
        rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card, natCard_of_isPerfectCode_one hn hC₁,
          natCard_of_isPerfectCode_one hn hC₂]
      have hsub : C₁.toFinset ⊆ C₂.toFinset := Set.toFinset_subset_toFinset.mpr hemp
      have hfeq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      exact hne (Set.toFinset_inj.mp hfeq)
    obtain ⟨c₁, hc₁, hc₁_not⟩ := hdiff
    obtain ⟨c₂, hc₂, hball⟩ := (isPerfectCode_iff.mp hC₂).2 c₁
    have hc12 : c₁ ≠ c₂ := fun h ↦ hc₁_not (h ▸ hc₂)
    have hd_c : hammingDist c₁ c₂ = 1 := by
      have h1 : 1 ≤ hammingDist c₁ c₂ := hammingDist_pos.mpr hc12
      have hle : hammingDist c₂ c₁ ≤ 1 := mem_hammingBall.mp hball
      rw [hammingDist_comm] at hle
      omega
    let w₀ : Option ι → ZMod 2 := fun o ↦ o.elim 0 c₁
    let w₁ : Option ι → ZMod 2 := fun o ↦ o.elim 1 c₂
    have hw₀ : w₀ ∈ conGeneralCode C₁ C₂ := mem_conGeneralCode.mpr (Or.inl ⟨rfl, hc₁⟩)
    have hw₁ : w₁ ∈ conGeneralCode C₁ C₂ := mem_conGeneralCode.mpr (Or.inr ⟨rfl, hc₂⟩)
    have hd2 : hammingDist w₀ w₁ = 2 := by
      simp [w₀, w₁, hammingDist_option_elim, hd_c]
    exact ⟨w₀, w₁, isTypeIIPair_iff.mpr
      ⟨isPartner_iff.mpr ⟨hw₀, hw₁, fun h ↦ by simpa [w₀, w₁] using congrFun h none, by omega⟩,
       hd2⟩⟩

/-- If `C₁, C₂` are distinct zeroed `1`-perfect codes of length `2 ^ r - 1` (`1 ≤ r`) with
`|C₁ ∩ C₂| = k`, then `conGeneralCode C₁ C₂` is a Type C NP1CC whose unique partner partition
contains exactly `k` Type I pairs. -/
theorem cor_number_inter {ι : Type*} [Fintype ι] {r k : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r - 1) {C₁ C₂ : Set (ι → ZMod 2)}
    (h0₁ : IsZeroedCode C₁) (hC₁ : IsPerfectCode C₁ 1)
    (h0₂ : IsZeroedCode C₂) (hC₂ : IsPerfectCode C₂ 1)
    (hne : C₁ ≠ C₂) (hk : Nat.card ↥(C₁ ∩ C₂) = k) :
    IsTypeC (conGeneralCode C₁ C₂) ∧
      ∃! P : Finset (Finset (Option ι → ZMod 2)),
        (∀ p ∈ P, p.card = 2 ∧ ∃ c c', IsPartner (conGeneralCode C₁ C₂) c c' ∧ p = {c, c'}) ∧
        (P : Set (Finset (Option ι → ZMod 2))).PairwiseDisjoint id ∧
        (P.biUnion id : Set (Option ι → ZMod 2)) = conGeneralCode C₁ C₂ ∧
        Nat.card ↥{p : Finset (Option ι → ZMod 2) | p ∈ P ∧ ∃ c c', p = {c, c'} ∧
          IsTypeIPair (conGeneralCode C₁ C₂) c c'} = k := by
  classical
  have hinter : (C₁ ∩ C₂).Nonempty := ⟨0, isZeroedCode_iff.mp h0₁, isZeroedCode_iff.mp h0₂⟩
  have hTypeC : IsTypeC (conGeneralCode C₁ C₂) :=
    cor_con_three_types_three hr hn hC₁ hC₂ hne hinter
  have hNP : IsNP1CC (conGeneralCode C₁ C₂) := hTypeC.isNP1CC
  obtain ⟨P, ⟨hP_pairs, hP_disj, hP_union⟩, hP_uniq⟩ := existsUnique_partner_partition hNP
  let f : (ι → ZMod 2) → Finset (Option ι → ZMod 2) :=
    fun c ↦ {fun o ↦ o.elim 0 c, fun o ↦ o.elim 1 c}
  have hf_inj : Function.Injective f := fun c c' heq ↦ by
    have hmem : (fun o : Option ι ↦ o.elim 0 c) ∈ f c' := by
      rw [← heq]
      simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · exact funext fun i ↦ by simpa using congrFun h0 (some i)
    · exact absurd (by simpa using congrFun h1 none : (0 : ZMod 2) = 1) (by decide)
  have hf_typeI : ∀ c ∈ C₁ ∩ C₂,
      IsTypeIPair (conGeneralCode C₁ C₂) (fun o ↦ o.elim 0 c) (fun o ↦ o.elim 1 c) := by
    intro c ⟨hc₁, hc₂⟩
    have hw₀ : (fun o : Option ι ↦ o.elim 0 c) ∈ conGeneralCode C₁ C₂ :=
      mem_conGeneralCode.mpr (Or.inl ⟨rfl, hc₁⟩)
    have hw₁ : (fun o : Option ι ↦ o.elim 1 c) ∈ conGeneralCode C₁ C₂ :=
      mem_conGeneralCode.mpr (Or.inr ⟨rfl, hc₂⟩)
    have hd1 : hammingDist (fun o : Option ι ↦ o.elim 0 c) (fun o ↦ o.elim 1 c) = 1 := by
      simp [hammingDist_option_elim]
    exact isTypeIPair_iff.mpr ⟨isPartner_iff.mpr
      ⟨hw₀, hw₁, fun h ↦ by simpa using congrFun h none, by omega⟩, hd1⟩
  let Q := P.filter fun p ↦ ∃ c c', p = {c, c'} ∧ IsTypeIPair (conGeneralCode C₁ C₂) c c'
  have hQ_eq : Q = (C₁ ∩ C₂).toFinset.image f := by
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨hpP, w, w', rfl, hI⟩
      obtain ⟨-, hcases, hdist_eq, -⟩ := isPartner_conGeneralCode_elim hC₁ hC₂ hI.isPartner
      have hdist1 : hammingDist w w' = 1 := hI.2
      have hcomp_eq : w ∘ some = w' ∘ some := hammingDist_eq_zero.mp (by omega)
      let c : ι → ZMod 2 := w ∘ some
      have hc_inter : c ∈ C₁ ∩ C₂ := by
        rcases hcases with ⟨_, _, hw1, hw'2⟩ | ⟨_, _, hw2, hw'1⟩
        · exact ⟨hw1, by change w ∘ some ∈ C₂; rwa [hcomp_eq]⟩
        · exact ⟨by change w ∘ some ∈ C₁; rwa [hcomp_eq], hw2⟩
      refine ⟨c, hc_inter, ?_⟩
      have hw_elim : ∀ u : Option ι → ZMod 2, ∀ b : ZMod 2,
          u none = b → u ∘ some = c → u = fun o ↦ o.elim b c := fun u b hb hcomp ↦
        funext fun o ↦ by
          cases o with
          | none => exact hb
          | some i => exact congrFun hcomp i
      rcases hcases with ⟨hw0, hw'1, _, _⟩ | ⟨hw1, hw'0, _, _⟩
      · rw [hw_elim w 0 hw0 rfl, hw_elim w' 1 hw'1 hcomp_eq.symm]
      · rw [hw_elim w 1 hw1 rfl, hw_elim w' 0 hw'0 hcomp_eq.symm, Finset.pair_comm]
    · rintro ⟨c, hc, rfl⟩
      have hI := hf_typeI c hc
      have hw₀_mem : (fun o : Option ι ↦ o.elim 0 c) ∈ conGeneralCode C₁ C₂ := hI.isPartner.1
      have hw₀_bi : (fun o : Option ι ↦ o.elim 0 c) ∈ P.biUnion id := by
        rw [← Finset.mem_coe, hP_union]
        exact hw₀_mem
      obtain ⟨q, hqP, hw₀_q⟩ := Finset.mem_biUnion.mp hw₀_bi
      obtain ⟨_, a, b, hab, rfl⟩ := hP_pairs q hqP
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hw₀_q
      have hpair_and_I : ({a, b} : Finset (Option ι → ZMod 2)) = f c ∧
          IsTypeIPair (conGeneralCode C₁ C₂) a b := by
        rcases hw₀_q with rfl | rfl
        · have hb_eq := (isPartner_iff_eq_partner hNP hw₀_mem).mp hab
          have hw₁_eq := (isPartner_iff_eq_partner hNP hw₀_mem).mp hI.isPartner
          have hb_val : b = fun o ↦ o.elim 1 c := hb_eq.trans hw₁_eq.symm
          exact ⟨by rw [hb_val], hb_val ▸ hI⟩
        · have ha_eq := (isPartner_iff_eq_partner hNP hw₀_mem).mp hab.symm
          have hw₁_eq := (isPartner_iff_eq_partner hNP hw₀_mem).mp hI.isPartner
          have ha_val : a = fun o ↦ o.elim 1 c := ha_eq.trans hw₁_eq.symm
          exact ⟨by rw [Finset.pair_comm, ha_val], ha_val ▸ hI.symm⟩
      rw [← hpair_and_I.1]
      exact ⟨hqP, a, b, rfl, hpair_and_I.2⟩
  have hQ_card : Nat.card ↥{p : Finset (Option ι → ZMod 2) | p ∈ P ∧ ∃ c c', p = {c, c'} ∧
      IsTypeIPair (conGeneralCode C₁ C₂) c c'} = k := by
    have hset : ({p : Finset (Option ι → ZMod 2) | p ∈ P ∧ ∃ c c', p = {c, c'} ∧
        IsTypeIPair (conGeneralCode C₁ C₂) c c'} : Set (Finset (Option ι → ZMod 2))) =
        (Q : Set (Finset (Option ι → ZMod 2))) := by
      ext p; simp [Q]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hQ_eq,
      Finset.card_image_of_injective _ hf_inj, Set.toFinset_card,
      ← Nat.card_eq_fintype_card, hk]
  exact ⟨hTypeC, P, ⟨hP_pairs, hP_disj, hP_union, hQ_card⟩, fun R ⟨hR1, hR2, hR3, _⟩ ↦
    hP_uniq R ⟨hR1, hR2, hR3⟩⟩

/-- There exist NP1CCs of Type A, of Type B, and of Type C. -/
theorem exists_np1cc_all_three_types :
    (∃ (n : ℕ) (C : Set (Fin n → ZMod 2)), IsTypeA C) ∧
    (∃ (n : ℕ) (C : Set (Fin n → ZMod 2)), IsTypeB C) ∧
    (∃ (n : ℕ) (C : Set (Fin n → ZMod 2)), IsTypeC C) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hA⟩ := exists_isTypeA (by decide : 1 ≤ 1)
    let e : Fin 2 ≃ Option (NonzeroBitVec 1) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, card_nonzeroBitVec]; decide)).symm
    exact ⟨2, (fun x : Option (NonzeroBitVec 1) → ZMod 2 ↦ x ∘ e) '' C,
      (isTypeA_equiv e C).mpr hA⟩
  · obtain ⟨C, hB⟩ := exists_isTypeB (by decide : 1 ≤ 2)
    let e : Fin 4 ≃ Option (NonzeroBitVec 2) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, card_nonzeroBitVec]; decide)).symm
    exact ⟨4, (fun x : Option (NonzeroBitVec 2) → ZMod 2 ↦ x ∘ e) '' C,
      (isTypeB_equiv e C).mpr hB⟩
  · obtain ⟨C₁, C₂, _, _, hC₁, _, hC₂, hne, hinter, -⟩ :=
      exists_two_zeroed_perfect_codes_diff_single_coord (by decide : 3 ≤ 3)
    have hTypeC := cor_con_three_types_three (by decide : 1 ≤ 3)
      (by simp : Fintype.card (Fin (2 ^ 3 - 1)) = 2 ^ 3 - 1) hC₁ hC₂ hne hinter
    let e : Fin 8 ≃ Option (Fin (2 ^ 3 - 1)) :=
      (Fintype.equivFinOfCardEq (by simp : Fintype.card (Option (Fin (2 ^ 3 - 1))) = 8)).symm
    exact ⟨8, (fun x : Option (Fin (2 ^ 3 - 1)) → ZMod 2 ↦ x ∘ e) '' conGeneralCode C₁ C₂,
      (isTypeC_equiv e (conGeneralCode C₁ C₂)).mpr hTypeC⟩

end ThreeTypesConstructions

/-! ### 4. Full characterization of Type A NP1CCs and Erratum 2b -/

section TypeACharacterization

private lemma isTypeA_of_union_extendedZeroedPerfect_oddTranslate
    {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r) {C₁ C₂ E₂ : Set (ι → ZMod 2)}
    (hC₁ : IsExtendedZeroedPerfect C₁) (hE₂ : IsExtendedZeroedPerfect E₂)
    (hC₂ : IsOddTranslateOf E₂ C₂) :
    IsZeroedCode (C₁ ∪ C₂) ∧ IsTypeA (C₁ ∪ C₂) := by
  classical
  have h0 : (0 : ι → ZMod 2) ∈ C₁ ∪ C₂ := Or.inl hC₁.zero_mem
  have hdisj : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    (Nat.not_even_iff_odd.mpr
      (odd_hammingNorm_of_mem_isOddTranslateOf (fun _ h ↦ hE₂.even_hammingNorm h) hC₂ hx₂))
      (hC₁.even_hammingNorm hx₁)
  have hcard₁ : Nat.card C₁ = 2 ^ (2 ^ r - 1 - r) :=
    natCard_eq_pow_of_isExtendedZeroedPerfect hC₁ hn
  have hcard₂ : Nat.card C₂ = 2 ^ (2 ^ r - 1 - r) := by
    obtain ⟨e, -, rfl⟩ := hC₂
    rw [natCard_translateCode, natCard_eq_pow_of_isExtendedZeroedPerfect hE₂ hn]
  have hcard_union : Nat.card ↥(C₁ ∪ C₂) = 2 ^ (2 ^ r - r) := by
    let s₁ := C₁.toFinset
    let s₂ := C₂.toFinset
    have hdisjF : Disjoint s₁ s₂ := Set.disjoint_toFinset.mpr hdisj
    have hto : (C₁ ∪ C₂).toFinset = s₁ ∪ s₂ := Set.toFinset_union C₁ C₂
    have hsum : Nat.card ↥(C₁ ∪ C₂) = Nat.card C₁ + Nat.card C₂ := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hto, Finset.card_union_of_disjoint hdisjF,
        Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    rw [hsum, hcard₁, hcard₂, ← two_mul, ← pow_succ', show 2 ^ r - 1 - r + 1 = 2 ^ r - r by omega]
  have hcov : coveringRadius (C₁ ∪ C₂) ≤ 1 := by
    rw [coveringRadius_le_iff ⟨0, h0⟩]
    intro x
    rcases Nat.even_or_odd (hammingNorm x) with hx_even | hx_odd
    · obtain ⟨c, ⟨hc₂, hdist⟩, -⟩ := lem_dist_x_ExHammE_two hE₂ hC₂ hx_even
      exact ⟨c, Or.inr hc₂, mem_hammingBall.mpr hdist.le⟩
    · obtain ⟨c, ⟨hc₁, hdist⟩, -⟩ := lem_dist_x_ExHammE_one hC₁ hx_odd
      exact ⟨c, Or.inl hc₁, mem_hammingBall.mpr hdist.le⟩
  have hNP : IsNP1CC (C₁ ∪ C₂) := isNP1CC_iff.mpr ⟨⟨0, h0⟩, hcov, r, hr, hn, hcard_union⟩
  refine ⟨isZeroedCode_iff.mpr h0, isTypeA_iff.mpr ⟨hNP, fun c _ c' _ hp ↦ ?_⟩⟩
  rcases hp.hammingDist_eq_one_or_two with h1 | h2
  · exact h1
  · exfalso
    have heven_diff : Even (hammingNorm c) ↔ Even (hammingNorm c') :=
      (even_hammingDist_iff_even_hammingNorm c c').mp (by rw [h2]; exact even_two)
    rcases Nat.even_or_odd (hammingNorm c) with hc_even | hc_odd
    · have hc'_even : Even (hammingNorm c') := heven_diff.mp hc_even
      have hc₁ : c ∈ C₁ := hp.1.resolve_right fun h ↦
        (Nat.not_even_iff_odd.mpr (odd_hammingNorm_of_mem_isOddTranslateOf
          (fun _ h' ↦ hE₂.even_hammingNorm h') hC₂ h)) hc_even
      have hc'₁ : c' ∈ C₁ := hp.2.1.resolve_right fun h ↦
        (Nat.not_even_iff_odd.mpr (odd_hammingNorm_of_mem_isOddTranslateOf
          (fun _ h' ↦ hE₂.even_hammingNorm h') hC₂ h)) hc'_even
      have h4 := four_le_hammingDist_of_isExtendedZeroedPerfect hC₁ hc₁ hc'₁ hp.2.2.1
      omega
    · have hc'_odd : Odd (hammingNorm c') :=
        Nat.not_even_iff_odd.mp fun h ↦ (Nat.not_even_iff_odd.mpr hc_odd) (heven_diff.mpr h)
      have hc₂ : c ∈ C₂ := hp.1.resolve_left fun h ↦
        (Nat.not_even_iff_odd.mpr hc_odd) (hC₁.even_hammingNorm h)
      have hc'₂ : c' ∈ C₂ := hp.2.1.resolve_left fun h ↦
        (Nat.not_even_iff_odd.mpr hc'_odd) (hC₁.even_hammingNorm h)
      obtain ⟨e, -, rfl⟩ := hC₂
      have hec : e + c ∈ E₂ := mem_translateCode.mp hc₂
      have hec' : e + c' ∈ E₂ := mem_translateCode.mp hc'₂
      have hne : e + c ≠ e + c' := fun h ↦ hp.2.2.1 (add_left_cancel h)
      have h4 := four_le_hammingDist_of_isExtendedZeroedPerfect hE₂ hec hec' hne
      rw [hammingDist_add_left_zmod2] at h4
      omega

/-- **Full characterization of zeroed Type A NP1CCs**: a code `C` of
length `2 ^ r` (`1 ≤ r`) is a zeroed Type A NP1CC if and only if `C = C₁ ∪ C₂` where `C₁` is an
extended zeroed `1`-perfect code and `C₂` is an odd translate of an extended zeroed `1`-perfect
code. -/
theorem thm_typeA_twoEx {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r) (C : Set (ι → ZMod 2)) :
    (IsZeroedCode C ∧ IsTypeA C) ↔
      ∃ C₁ C₂ : Set (ι → ZMod 2), IsExtendedZeroedPerfect C₁ ∧
        (∃ E₂, IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ C₂) ∧ C = C₁ ∪ C₂ := by
  classical
  constructor
  · rintro ⟨h0, hA⟩
    let C₁ : Set (ι → ZMod 2) := {c ∈ C | Even (hammingNorm c)}
    let C₂ : Set (ι → ZMod 2) := {c ∈ C | Odd (hammingNorm c)}
    have hunion : C = C₁ ∪ C₂ := by
      ext c
      simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hc ↦ (Nat.even_or_odd (hammingNorm c)).imp (fun h ↦ ⟨hc, h⟩) (fun h ↦ ⟨hc, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun c hc₁ hc₂ ↦
      (Nat.not_even_iff_odd.mpr hc₂.2) hc₁.2
    have hpartner_flip : ∀ c ∈ C, hammingDist c (partner C c) = 1 ∧
        (Even (hammingNorm c) ↔ Odd (hammingNorm (partner C c))) := fun c hc ↦ by
      have hp := partner_spec hA.isNP1CC hc
      have hd1 : hammingDist c (partner C c) = 1 := hA.hammingDist_eq_one hp
      have hne_ev : ¬ Even (hammingDist c (partner C c)) := hd1 ▸ Nat.not_even_one
      rw [even_hammingDist_iff_even_hammingNorm] at hne_ev
      exact ⟨hd1,
        ⟨fun hev ↦ Nat.not_even_iff_odd.mp fun h ↦ hne_ev (iff_of_true hev h),
         fun hodd ↦ by_contra fun hev ↦ hne_ev (iff_of_false hev (Nat.not_even_iff_odd.mpr hodd))⟩⟩
    let φ : ↥C₁ → ↥C₂ := fun c ↦
      ⟨partner C c.1, partner_mem hA.isNP1CC c.2.1,
        (hpartner_flip c.1 c.2.1).2.mp c.2.2⟩
    let ψ : ↥C₂ → ↥C₁ := fun c ↦
      ⟨partner C c.1, partner_mem hA.isNP1CC c.2.1, by_contra fun hne ↦
        (Nat.not_even_iff_odd.mpr c.2.2)
          ((hpartner_flip c.1 c.2.1).2.mpr (Nat.not_even_iff_odd.mp hne))⟩
    have hcard₁₂ : Nat.card C₁ = Nat.card C₂ := by
      refine Nat.card_congr
        { toFun := φ
          invFun := ψ
          left_inv := fun c ↦ Subtype.ext (partner_partner hA.isNP1CC c.2.1)
          right_inv := fun c ↦ Subtype.ext (partner_partner hA.isNP1CC c.2.1) }
    obtain ⟨r', _, hn', hcard'⟩ := hA.isNP1CC.exists_params
    have hr_eq : r' = r := Nat.pow_right_injective (by decide : 2 ≤ 2) (hn'.symm.trans hn)
    rw [hr_eq] at hcard'
    have hcard_sum : Nat.card C = Nat.card C₁ + Nat.card C₂ := by
      have hto : C.toFinset = C₁.toFinset ∪ C₂.toFinset := by
        ext x; simp [hunion]
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hto,
        Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hdisj),
        Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have hpow : 2 * 2 ^ (2 ^ r - 1 - r) = 2 ^ (2 ^ r - r) := by
      rw [← pow_succ', show 2 ^ r - 1 - r + 1 = 2 ^ r - r by omega]
    have hcard₁ : Nat.card C₁ = 2 ^ (2 ^ r - 1 - r) := by omega
    have hcard₂ : Nat.card C₂ = 2 ^ (2 ^ r - 1 - r) := by omega
    have hdist_same : ∀ {S : Set (ι → ZMod 2)},
        S ⊆ C → (∀ x ∈ S, ∀ y ∈ S, Even (hammingDist x y)) →
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 ≤ hammingDist x y := fun hSC hev x hx y hy hne ↦ by
      have hpos : 1 ≤ hammingDist x y := hammingDist_pos.mpr hne
      have hne2 : hammingDist x y ≠ 2 := fun h2 ↦ by
        have hd1 := hA.hammingDist_eq_one ⟨hSC hx, hSC hy, hne, by omega⟩
        omega
      obtain ⟨k, hk⟩ := hev x hx y hy
      omega
    have hC₁_ex : IsExtendedZeroedPerfect C₁ :=
      isExtendedZeroedPerfect_of_card_eq hn ⟨isZeroedCode_iff.mp h0, by simp⟩
        (fun _ hx ↦ hx.2)
        (hdist_same (fun _ hx ↦ hx.1) fun x hx y hy ↦
          (even_hammingDist_iff_even_hammingNorm x y).mpr (iff_of_true hx.2 hy.2))
        hcard₁
    have hC₂_ne : C₂.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hcard₂
      simp only [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty] at hcard₂
      exact (pow_pos (by decide : 0 < 2) _).ne hcard₂
    obtain ⟨e, heC₂⟩ := hC₂_ne
    let E₂ : Set (ι → ZMod 2) := translateCode e C₂
    have hE₂_even : ∀ x ∈ E₂, Even (hammingNorm x) := fun x hx ↦ by
      have hexc₂ : e + x ∈ C₂ := mem_translateCode.mp hx
      have he_odd : ¬ Even (hammingNorm e) := Nat.not_even_iff_odd.mpr heC₂.2
      have hex_odd : ¬ Even (hammingNorm (e + x)) := Nat.not_even_iff_odd.mpr hexc₂.2
      rw [← zmod2_pi_add_cancel_left e x, even_hammingNorm_add_iff]
      exact iff_of_false he_odd hex_odd
    have hE₂_ex : IsExtendedZeroedPerfect E₂ :=
      isExtendedZeroedPerfect_of_card_eq hn (isZeroedCode_translateCode_iff.mpr heC₂)
        hE₂_even
        (fun x hx y hy hne ↦ by
          rw [← hammingDist_add_left_zmod2 e x y]
          refine hdist_same (fun _ hz ↦ (Set.mem_ofPred_eq.mp hz).1) (fun a ha b hb ↦
            (even_hammingDist_iff_even_hammingNorm a b).mpr
              (iff_of_false (Nat.not_even_iff_odd.mpr (Set.mem_ofPred_eq.mp ha).2)
                (Nat.not_even_iff_odd.mpr (Set.mem_ofPred_eq.mp hb).2)))
            (e + x) (mem_translateCode.mp hx) (e + y) (mem_translateCode.mp hy)
            (fun h ↦ hne (add_left_cancel h)))
        (by rw [natCard_translateCode, hcard₂])
    have hC₂_odd : IsOddTranslateOf E₂ C₂ :=
      isOddTranslateOf_iff.mpr ⟨e, heC₂.2, by simp [E₂, zmod2_pi_add_self]⟩
    exact ⟨C₁, C₂, hC₁_ex, ⟨E₂, hE₂_ex, hC₂_odd⟩, hunion⟩
  · rintro ⟨C₁, C₂, hC₁, ⟨E₂, hE₂, hC₂⟩, rfl⟩
    exact isTypeA_of_union_extendedZeroedPerfect_oddTranslate hr hn hC₁ hE₂ hC₂

/-- A non-zeroed translate `T` of a zeroed Type A NP1CC of length `2 ^ r` (`1 ≤ r`) is the union
`T₁ ∪ T₂` of an even non-code translate `T₁` of an extended zeroed `1`-perfect code `E₁` and an
odd translate `T₂` of an extended zeroed `1`-perfect code `E₂`. -/
theorem cor_typeA_from_twoEx_one {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r) {C T : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (hA : IsTypeA C) (hT_trans : ∃ e, T = translateCode e C) (hT_nz : ¬ IsZeroedCode T) :
    ∃ E₁ T₁ E₂ T₂ : Set (ι → ZMod 2),
      IsExtendedZeroedPerfect E₁ ∧ IsEvenTranslateOf E₁ T₁ ∧
      IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ T₂ ∧ T = T₁ ∪ T₂ := by
  obtain ⟨C₁, C₂, hC₁, ⟨E₂, hE₂, e₂, he₂_odd, rfl⟩, rfl⟩ :=
    (thm_typeA_twoEx hr hn C).mp ⟨h0, hA⟩
  obtain ⟨e, rfl⟩ := hT_trans
  have he_not : e ∉ C₁ ∪ translateCode e₂ E₂ := by
    simpa [isZeroedCode_translateCode_iff] using hT_nz
  have he₁ : e ∉ C₁ := fun h ↦ he_not (Or.inl h)
  have he₂ : e ∉ translateCode e₂ E₂ := fun h ↦ he_not (Or.inr h)
  have hunion : translateCode e (C₁ ∪ translateCode e₂ E₂) =
      translateCode e C₁ ∪ translateCode (e + e₂) E₂ := by
    ext x
    simp [mem_translateCode, add_assoc, add_left_comm e₂ e x]
  rcases Nat.even_or_odd (hammingNorm e) with he_even | he_odd
  · refine ⟨C₁, translateCode e C₁, E₂, translateCode (e + e₂) E₂, hC₁,
      ⟨e, he₁, he_even, rfl⟩, hE₂,
      ⟨e + e₂, by rw [add_comm]; exact odd_hammingNorm_add_of_odd_of_even he₂_odd he_even, rfl⟩,
      hunion⟩
  · refine ⟨E₂, translateCode (e + e₂) E₂, C₁, translateCode e C₁, hE₂,
      ⟨e + e₂, by simpa [mem_translateCode, add_comm] using he₂,
        even_hammingNorm_add_of_odd_of_odd he_odd he₂_odd, rfl⟩,
      hC₁, ⟨e, he_odd, rfl⟩, ?_⟩
    rw [hunion, Set.union_comm]

/-- The union `T₁ ∪ T₂` of an even non-code translate `T₁` of an extended zeroed `1`-perfect
code `E₁` and an odd translate `T₂` of an extended zeroed `1`-perfect code `E₂` (of length
`2 ^ r`, `1 ≤ r`) is a non-zeroed translate of a zeroed Type A NP1CC. -/
theorem cor_typeA_from_twoEx_two {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r) {E₁ T₁ E₂ T₂ : Set (ι → ZMod 2)}
    (hE₁ : IsExtendedZeroedPerfect E₁) (hT₁ : IsEvenTranslateOf E₁ T₁)
    (hE₂ : IsExtendedZeroedPerfect E₂) (hT₂ : IsOddTranslateOf E₂ T₂) :
    ¬ IsZeroedCode (T₁ ∪ T₂) ∧
      ∃ C : Set (ι → ZMod 2), IsZeroedCode C ∧ IsTypeA C ∧ ∃ e, T₁ ∪ T₂ = translateCode e C := by
  obtain ⟨e₁, he₁_not, he₁_even, rfl⟩ := hT₁
  obtain ⟨e₂, he₂_odd, rfl⟩ := hT₂
  have hnz : ¬ IsZeroedCode (translateCode e₁ E₁ ∪ translateCode e₂ E₂) := by
    rw [isZeroedCode_iff, Set.mem_union]
    rintro (h0₁ | h0₂)
    · exact he₁_not (by simpa [mem_translateCode] using h0₁)
    · have hodd0 := odd_hammingNorm_of_mem_isOddTranslateOf
        (fun _ h ↦ hE₂.even_hammingNorm h) ⟨e₂, he₂_odd, rfl⟩ h0₂
      simp at hodd0
  let C : Set (ι → ZMod 2) := E₁ ∪ translateCode (e₁ + e₂) E₂
  have hodd12 : Odd (hammingNorm (e₁ + e₂)) := by
    rw [add_comm]
    exact odd_hammingNorm_add_of_odd_of_even he₂_odd he₁_even
  obtain ⟨hC0, hCA⟩ := (thm_typeA_twoEx hr hn C).mpr
    ⟨E₁, translateCode (e₁ + e₂) E₂, hE₁, ⟨E₂, hE₂, ⟨e₁ + e₂, hodd12, rfl⟩⟩, rfl⟩
  have htrans : translateCode e₁ E₁ ∪ translateCode e₂ E₂ = translateCode e₁ C := by
    ext x
    have hcancel : e₁ + e₂ + (e₁ + x) = e₂ + x := by
      rw [add_assoc, add_left_comm e₂ e₁ x, zmod2_pi_add_cancel_left]
    simp [C, mem_translateCode, hcancel]
  exact ⟨hnz, C, hC0, hCA, e₁, htrans⟩

/-- Explicit bijection between pairs `(C₁, C₂)` of an extended zeroed `1`-perfect code `C₁` and
an odd translate `C₂` of an extended zeroed `1`-perfect code, and zeroed Type A NP1CCs of length
`2 ^ r` (`1 ≤ r`). -/
noncomputable def zeroedTypeAEquiv {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r) :
    { p : Set (ι → ZMod 2) × Set (ι → ZMod 2) //
      IsExtendedZeroedPerfect p.1 ∧ ∃ E₂, IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ p.2 } ≃
      { C : Set (ι → ZMod 2) // IsZeroedCode C ∧ IsTypeA C } where
  toFun p := ⟨p.1.1 ∪ p.1.2,
    (thm_typeA_twoEx hr hn (p.1.1 ∪ p.1.2)).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  invFun C := ⟨({c ∈ C.1 | Even (hammingNorm c)}, {c ∈ C.1 | Odd (hammingNorm c)}), by
    dsimp only
    obtain ⟨C₁, C₂, hC₁, ⟨E₂, hE₂, hC₂⟩, hC_eq⟩ := (thm_typeA_twoEx hr hn C.1).mp C.2
    have h₁ : ∀ c ∈ C₁, Even (hammingNorm c) := fun _ hc ↦ hC₁.even_hammingNorm hc
    have h₂ : ∀ c ∈ C₂, Odd (hammingNorm c) := fun _ hc ↦
      odd_hammingNorm_of_mem_isOddTranslateOf (fun _ h ↦ hE₂.even_hammingNorm h) hC₂ hc
    rw [hC_eq, filter_even_union_odd h₁ h₂, filter_odd_union_even h₁ h₂]
    exact ⟨hC₁, E₂, hE₂, hC₂⟩⟩
  left_inv p := by
    obtain ⟨E₂, hE₂, hC₂⟩ := p.2.2
    have h₁ : ∀ c ∈ p.1.1, Even (hammingNorm c) := fun _ hc ↦ p.2.1.even_hammingNorm hc
    have h₂ : ∀ c ∈ p.1.2, Odd (hammingNorm c) := fun _ hc ↦
      odd_hammingNorm_of_mem_isOddTranslateOf (fun _ h ↦ hE₂.even_hammingNorm h) hC₂ hc
    dsimp only
    exact Subtype.ext (Prod.ext (filter_even_union_odd h₁ h₂) (filter_odd_union_even h₁ h₂))
  right_inv C := by
    exact Subtype.ext (union_even_odd C.1)

/-- Evaluation of `zeroedTypeAEquiv` on a pair `(C₁, C₂)`. -/
@[simp]
theorem zeroedTypeAEquiv_apply {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r)
    (p : { p : Set (ι → ZMod 2) × Set (ι → ZMod 2) //
      IsExtendedZeroedPerfect p.1 ∧ ∃ E₂, IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ p.2 }) :
    (zeroedTypeAEquiv hr hn p : Set (ι → ZMod 2)) = p.1.1 ∪ p.1.2 := rfl

/-- Evaluation of `(zeroedTypeAEquiv hr hn).symm` on a zeroed Type A NP1CC `C`. -/
@[simp]
theorem zeroedTypeAEquiv_symm_apply {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r)
    (C : { C : Set (ι → ZMod 2) // IsZeroedCode C ∧ IsTypeA C }) :
    ((zeroedTypeAEquiv hr hn).symm C : Set (ι → ZMod 2) × Set (ι → ZMod 2)) =
      ({c ∈ C.1 | Even (hammingNorm c)}, {c ∈ C.1 | Odd (hammingNorm c)}) := rfl

/-- **Repaired `\label{cor:typeA_from_twoEx}`(4)**: explicit bijection between pairs `(T₁, T₂)`
of an even non-code translate `T₁` of an extended zeroed `1`-perfect code and an odd translate
`T₂` of an extended zeroed `1`-perfect code, and **non-zeroed** translates of zeroed Type A
NP1CCs of length `2 ^ r` (`1 ≤ r`). -/
noncomputable def nonZeroedTypeATranslateEquiv {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r) :
    { p : Set (ι → ZMod 2) × Set (ι → ZMod 2) //
      (∃ E₁, IsExtendedZeroedPerfect E₁ ∧ IsEvenTranslateOf E₁ p.1) ∧
      (∃ E₂, IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ p.2) } ≃
      { T : Set (ι → ZMod 2) // ¬ IsZeroedCode T ∧
        ∃ C, IsZeroedCode C ∧ IsTypeA C ∧ ∃ e, T = translateCode e C } where
  toFun p := ⟨p.1.1 ∪ p.1.2,
    cor_typeA_from_twoEx_two hr hn p.2.1.choose_spec.1 p.2.1.choose_spec.2
      p.2.2.choose_spec.1 p.2.2.choose_spec.2⟩
  invFun T := ⟨({t ∈ T.1 | Even (hammingNorm t)}, {t ∈ T.1 | Odd (hammingNorm t)}), by
    dsimp only
    obtain ⟨C, hC0, hCA, htrans⟩ := T.2.2
    obtain ⟨E₁, T₁, E₂, T₂, hE₁, hT₁, hE₂, hT₂, hT_eq⟩ :=
      cor_typeA_from_twoEx_one hr hn hC0 hCA htrans T.2.1
    have h₁ : ∀ t ∈ T₁, Even (hammingNorm t) := fun _ ht ↦
      even_hammingNorm_of_mem_isEvenTranslateOf (fun _ h ↦ hE₁.even_hammingNorm h) hT₁ ht
    have h₂ : ∀ t ∈ T₂, Odd (hammingNorm t) := fun _ ht ↦
      odd_hammingNorm_of_mem_isOddTranslateOf (fun _ h ↦ hE₂.even_hammingNorm h) hT₂ ht
    rw [hT_eq, filter_even_union_odd h₁ h₂, filter_odd_union_even h₁ h₂]
    exact ⟨⟨E₁, hE₁, hT₁⟩, ⟨E₂, hE₂, hT₂⟩⟩⟩
  left_inv p := by
    obtain ⟨E₁, hE₁, hT₁⟩ := p.2.1
    obtain ⟨E₂, hE₂, hT₂⟩ := p.2.2
    have h₁ : ∀ t ∈ p.1.1, Even (hammingNorm t) := fun _ ht ↦
      even_hammingNorm_of_mem_isEvenTranslateOf (fun _ h ↦ hE₁.even_hammingNorm h) hT₁ ht
    have h₂ : ∀ t ∈ p.1.2, Odd (hammingNorm t) := fun _ ht ↦
      odd_hammingNorm_of_mem_isOddTranslateOf (fun _ h ↦ hE₂.even_hammingNorm h) hT₂ ht
    dsimp only
    exact Subtype.ext (Prod.ext (filter_even_union_odd h₁ h₂) (filter_odd_union_even h₁ h₂))
  right_inv T := by
    exact Subtype.ext (union_even_odd T.1)

/-- Evaluation of `nonZeroedTypeATranslateEquiv` on a pair `(T₁, T₂)`. -/
@[simp]
theorem nonZeroedTypeATranslateEquiv_apply {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r)
    (p : { p : Set (ι → ZMod 2) × Set (ι → ZMod 2) //
      (∃ E₁, IsExtendedZeroedPerfect E₁ ∧ IsEvenTranslateOf E₁ p.1) ∧
      (∃ E₂, IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ p.2) }) :
    (nonZeroedTypeATranslateEquiv hr hn p : Set (ι → ZMod 2)) = p.1.1 ∪ p.1.2 := rfl

/-- Evaluation of `(nonZeroedTypeATranslateEquiv hr hn).symm` on a non-zeroed translate `T`. -/
@[simp]
theorem nonZeroedTypeATranslateEquiv_symm_apply {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r)
    (T : { T : Set (ι → ZMod 2) // ¬ IsZeroedCode T ∧
      ∃ C, IsZeroedCode C ∧ IsTypeA C ∧ ∃ e, T = translateCode e C }) :
    ((nonZeroedTypeATranslateEquiv hr hn).symm T : Set (ι → ZMod 2) × Set (ι → ZMod 2)) =
      ({t ∈ T.1 | Even (hammingNorm t)}, {t ∈ T.1 | Odd (hammingNorm t)}) := rfl

/-- **Erratum 2b disproof (`\label{cor:typeA_from_twoEx}`(4))**: `linearTypeACode 1` is a
translate (`translateCode 0`) of a zeroed Type A NP1CC, yet cannot be written as `T₁ ∪ T₂` for
any even non-code translate `T₁` and odd translate `T₂` (since `0 ∈ linearTypeACode 1` while
`0 ∉ T₁ ∪ T₂`); moreover, no bijection exists between such pairs `(T₁, T₂)` and *all*
translates (zeroed and non-zeroed) of zeroed Type A NP1CCs. -/
theorem erratum_cor_typeA_from_twoEx_four_disproof :
    let ι := Option (NonzeroBitVec 1)
    let C : Set (ι → ZMod 2) := (linearTypeACode 1 : Set _)
    (IsZeroedCode C ∧ IsTypeA C ∧ C = translateCode 0 C) ∧
      (¬ ∃ (E₁ T₁ E₂ T₂ : Set (ι → ZMod 2)),
        IsExtendedZeroedPerfect E₁ ∧ IsEvenTranslateOf E₁ T₁ ∧
        IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ T₂ ∧ C = T₁ ∪ T₂) ∧
      IsEmpty ({ p : Set (ι → ZMod 2) × Set (ι → ZMod 2) //
        (∃ E₁, IsExtendedZeroedPerfect E₁ ∧ IsEvenTranslateOf E₁ p.1) ∧
        (∃ E₂, IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ p.2) } ≃
        { T : Set (ι → ZMod 2) // ∃ C₀, IsZeroedCode C₀ ∧ IsTypeA C₀ ∧
          ∃ e, T = translateCode e C₀ }) := by
  classical
  intro ι C
  have h0 : IsZeroedCode C := isZeroedCode_iff.mpr (linearTypeACode 1).zero_mem
  have hA : IsTypeA C := isTypeA_linearTypeACode (by decide : 1 ≤ 1)
  have hn : Fintype.card ι = 2 ^ 1 := by
    rw [Fintype.card_option, card_nonzeroBitVec]
    decide
  refine ⟨⟨h0, hA, (translateCode_zero C).symm⟩, ?_, ⟨fun f ↦ ?_⟩⟩
  · rintro ⟨E₁, T₁, E₂, T₂, hE₁, hT₁, hE₂, hT₂, hC_eq⟩
    have hnz := (cor_typeA_from_twoEx_two (by decide : 1 ≤ 1) hn hE₁ hT₁ hE₂ hT₂).1
    rw [← hC_eq] at hnz
    exact hnz h0
  · let NonZeroed := { T : Set (ι → ZMod 2) // ¬ IsZeroedCode T ∧
      ∃ C₀, IsZeroedCode C₀ ∧ IsTypeA C₀ ∧ ∃ e, T = translateCode e C₀ }
    let AllTrans := { T : Set (ι → ZMod 2) //
      ∃ C₀, IsZeroedCode C₀ ∧ IsTypeA C₀ ∧ ∃ e, T = translateCode e C₀ }
    have g : NonZeroed ≃ AllTrans :=
      (nonZeroedTypeATranslateEquiv (by decide : 1 ≤ 1) hn).symm.trans f
    have hcard_eq : Nat.card NonZeroed = Nat.card AllTrans := Nat.card_congr g
    let emb : NonZeroed → AllTrans := fun T ↦ ⟨T.1, T.2.2⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : AllTrans → _) h)
    let C_elt : AllTrans := ⟨C, C, h0, hA, 0, (translateCode_zero C).symm⟩
    have hC_not : C_elt ∉ Set.range emb := by
      rintro ⟨T, hT⟩
      have heq : T.1 = C := congrArg (Subtype.val : AllTrans → _) hT
      exact T.2.1 (heq ▸ h0)
    have hlt := Fintype.card_lt_of_injective_of_notMem emb hemb_inj hC_not
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hlt
    omega

end TypeACharacterization

/-! ### Concrete intended-domain witness -/

section Witness

/-- Concrete intended-domain witness: verifies `thm_Con_general` and `cor_number_inter` on
length-`8` Vasil'ev-switched codes, and `thm_typeA_twoEx` and `nonZeroedTypeATranslateEquiv` on
`linearTypeACode 2` and a non-zeroed translate of it at length `4`. -/
theorem constructions_witness :
    (∃ (C₁ C₂ : Set (Fin 7 → ZMod 2)), IsTypeC (conGeneralCode C₁ C₂) ∧
      Nat.card (conGeneralCode C₁ C₂) = 32) ∧
    (∃ (C : Set (Option (NonzeroBitVec 2) → ZMod 2)), IsZeroedCode C ∧ IsTypeA C ∧
      ∃ C₁ C₂ : Set (Option (NonzeroBitVec 2) → ZMod 2),
        IsExtendedZeroedPerfect C₁ ∧
        (∃ E₂, IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ C₂) ∧ C = C₁ ∪ C₂) ∧
    (∃ (T : Set (Option (NonzeroBitVec 2) → ZMod 2)),
      ¬ IsZeroedCode T ∧ ∃ E₁ T₁ E₂ T₂ : Set (Option (NonzeroBitVec 2) → ZMod 2),
        IsExtendedZeroedPerfect E₁ ∧ IsEvenTranslateOf E₁ T₁ ∧
        IsExtendedZeroedPerfect E₂ ∧ IsOddTranslateOf E₂ T₂ ∧ T = T₁ ∪ T₂) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C₁, C₂, _, h0₁, hC₁, h0₂, hC₂, hne, _, _, -⟩ :=
      exists_two_zeroed_perfect_codes_diff_single_coord (by decide : 3 ≤ 3)
    have hn : Fintype.card (Fin 7) = 2 ^ 3 - 1 := by simp
    obtain ⟨_, hcard⟩ := thm_Con_general (by decide : 1 ≤ 3) hn hC₁ hC₂
    have hc₁ : Nat.card C₁ = 16 := by
      have h := natCard_of_isPerfectCode_one hn hC₁
      simpa using h
    obtain ⟨hTypeC, _⟩ := cor_number_inter (by decide : 1 ≤ 3) hn h0₁ hC₁ h0₂ hC₂ hne rfl
    exact ⟨C₁, C₂, hTypeC, by rw [hcard, hc₁]⟩
  · let C : Set (Option (NonzeroBitVec 2) → ZMod 2) := (linearTypeACode 2 : Set _)
    have h0 : IsZeroedCode C := isZeroedCode_iff.mpr (linearTypeACode 2).zero_mem
    have hA : IsTypeA C := isTypeA_linearTypeACode (by decide : 1 ≤ 2)
    have hn : Fintype.card (Option (NonzeroBitVec 2)) = 2 ^ 2 := by
      rw [Fintype.card_option, card_nonzeroBitVec]; decide
    exact ⟨C, h0, hA, (thm_typeA_twoEx (by decide : 1 ≤ 2) hn C).mp ⟨h0, hA⟩⟩
  · let C : Set (Option (NonzeroBitVec 2) → ZMod 2) := (linearTypeACode 2 : Set _)
    have h0 : IsZeroedCode C := isZeroedCode_iff.mpr (linearTypeACode 2).zero_mem
    have hA : IsTypeA C := isTypeA_linearTypeACode (by decide : 1 ≤ 2)
    have hn : Fintype.card (Option (NonzeroBitVec 2)) = 2 ^ 2 := by
      rw [Fintype.card_option, card_nonzeroBitVec]; decide
    let v₀ : NonzeroBitVec 2 := ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0⟩
    let e : Option (NonzeroBitVec 2) → ZMod 2 := Pi.single (some v₀) 1
    have he_not : e ∉ C := fun heC ↦ v₀.2 <| by
      have hsum := mem_linearTypeACode_iff.mp heC
      rw [Fintype.sum_eq_single v₀ (fun v hv ↦ by simp [e, hv])] at hsum
      simpa [e] using hsum
    let T := translateCode e C
    have hT_nz : ¬ IsZeroedCode T := fun h0T ↦ he_not (isZeroedCode_translateCode_iff.mp h0T)
    let p := (nonZeroedTypeATranslateEquiv (by decide : 1 ≤ 2) hn).symm
      ⟨T, hT_nz, C, h0, hA, e, rfl⟩
    have hp_eq : T = p.1.1 ∪ p.1.2 := by
      have hr := (nonZeroedTypeATranslateEquiv (by decide : 1 ≤ 2) hn).apply_symm_apply
        ⟨T, hT_nz, C, h0, hA, e, rfl⟩
      exact (congrArg Subtype.val hr).symm
    obtain ⟨⟨E₁, hE₁, hT₁⟩, ⟨E₂, hE₂, hT₂⟩⟩ := p.2
    exact ⟨T, hT_nz, E₁, p.1.1, E₂, p.1.2, hE₁, hT₁, hE₂, hT₂, hp_eq⟩

end Witness

end Papers.arxiv_2405_00258
