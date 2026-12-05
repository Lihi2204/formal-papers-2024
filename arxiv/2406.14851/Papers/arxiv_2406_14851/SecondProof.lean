module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Roger Lin, Shu-Yen Pan, "A
   Recursive Relation for Bipartition Numbers", arXiv:2406.14851,
   https://arxiv.org/abs/2406.14851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14851.SymbolFamilies
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinatorial Proof of the Bipartition Recurrence via Special Symbols

Formalization of Section 3.3 (the second proof of Theorem `\ref{0101}`) of Yen-Chi Roger Lin and
Shu-Yen Pan, *A Recursive Relation for Bipartition Numbers* (`arXiv:2406.14851v1`):

- **Parity and binomial subsymbol counting**:
  `even_defect_iff_even_card_add`, `odd_defect_iff_odd_card_add`,
  `defect_swapSubsymbol_modEq_four_zero_iff`, `defect_swapSubsymbol_modEq_four_two_iff`,
  `card_subsymbol_card_add_eq`, `card_symbolFamily_inter_phiPlus`,
  `card_symbolFamily_inter_phiMinus`, and `sum_choose_even_sub_odd`.
- **Signed family cancellation (`\label{0301}`)**:
  `card_symbolFamily_inter_phiPlus_sub_phiMinus`,
  `card_symbolFamily_inter_phiPlus_sub_phiMinus_of_isSpecialClass`,
  `card_symbolFamily_inter_biUnion_modEq_four_sub`, and
  `card_symbolFamily_inter_biUnion_modEq_four_sub_of_isSpecialClass`.
- **Even-minus-odd unipotent parameter difference (`\label{0304}`)**:
  `card_phi_zero_special_degree_zero` and `card_phiPlus_sub_card_phiMinus`
  ($|\Phi_n^+| - |\Phi_n^-| = p(n / 2)$).
- **Second proof of the quadratic bipartition recurrence (`\label{0101}`)**:
  `card_phiPlus_eq_sum_Icc_bipartitionCountInt`, `card_phiPlus_eq_finsum_bipartitionCountInt`,
  `card_phiMinus_eq_sum_Icc_bipartitionCountInt`, `card_phiMinus_eq_finsum_bipartitionCountInt`,
  `bipartitionCount_recurrence_secondProof`, and
  `bipartitionCount_eq_halfPartitionCount_add_sum_Icc_secondProof`.

## Main declarations

- `even_defect_iff_even_card_add`, `odd_defect_iff_odd_card_add`,
  `defect_swapSubsymbol_modEq_four_zero_iff`, `defect_swapSubsymbol_modEq_four_two_iff`,
  `card_subsymbol_card_add_eq`, `card_symbolFamily_inter_phiPlus`,
  `card_symbolFamily_inter_phiMinus`, `sum_choose_even_sub_odd`.
- `card_symbolFamily_inter_phiPlus_sub_phiMinus`,
  `card_symbolFamily_inter_phiPlus_sub_phiMinus_of_isSpecialClass`,
  `card_symbolFamily_inter_biUnion_modEq_four_sub`,
  `card_symbolFamily_inter_biUnion_modEq_four_sub_of_isSpecialClass`.
- `card_phi_zero_special_degree_zero`, `card_phiPlus_sub_card_phiMinus`.
- `card_phiPlus_eq_sum_Icc_bipartitionCountInt`, `card_phiPlus_eq_finsum_bipartitionCountInt`,
  `card_phiMinus_eq_sum_Icc_bipartitionCountInt`, `card_phiMinus_eq_finsum_bipartitionCountInt`,
  `bipartitionCount_recurrence_secondProof`,
  `bipartitionCount_eq_halfPartitionCount_add_sum_Icc_secondProof`.

## Source correspondence

Source file: `bipartition.tex` (`arXiv:2406.14851v1`), Section 3.3:

- Lines 308–342 (`\label{0301}`): `even_defect_iff_even_card_add`,
  `defect_swapSubsymbol_modEq_four_zero_iff`, `defect_swapSubsymbol_modEq_four_two_iff`,
  `card_subsymbol_card_add_eq`, `card_symbolFamily_inter_phiPlus`,
  `card_symbolFamily_inter_phiMinus`, `sum_choose_even_sub_odd`,
  `card_symbolFamily_inter_phiPlus_sub_phiMinus`,
  `card_symbolFamily_inter_biUnion_modEq_four_sub`.
- Lines 344–356 (`\label{0304}`): `card_phi_zero_special_degree_zero`,
  `card_phiPlus_sub_card_phiMinus`.
- Lines 358–367 (`\label{0101}`): `card_phiPlus_eq_sum_Icc_bipartitionCountInt`,
  `card_phiPlus_eq_finsum_bipartitionCountInt`, `card_phiMinus_eq_sum_Icc_bipartitionCountInt`,
  `card_phiMinus_eq_finsum_bipartitionCountInt`, `bipartitionCount_recurrence_secondProof`,
  `bipartitionCount_eq_halfPartitionCount_add_sum_Icc_secondProof`.
-/

public section

namespace Papers.arxiv_2406_14851

open TauCeti.SymmetricFunction
open scoped Finset

private lemma fintype_card_eq_finite_toFinset_card {α : Type*} {s : Set α}
    [Fintype ↥s] (hs : s.Finite) : Fintype.card ↥s = hs.toFinset.card := by
  rw [← Fintype.card_coe hs.toFinset]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hs.mem_toFinset.symm)

/-! ### Parity, Subsymbol Binomial Counting, and Alternating Sums -/

/-- A Lusztig symbol has even defect if and only if its total entry count `|M*| + |M_*|` is
even. -/
theorem even_defect_iff_even_card_add (M : LusztigSymbol) :
    Even M.defect ↔ Even (M.fst.card + M.snd.card) := by
  rw [LusztigSymbol.defect_def, Int.even_iff, Nat.even_iff]
  omega

/-- A Lusztig symbol has odd defect if and only if its total entry count `|M*| + |M_*|` is
odd. -/
theorem odd_defect_iff_odd_card_add (M : LusztigSymbol) :
    Odd M.defect ↔ Odd (M.fst.card + M.snd.card) := by
  rw [← Int.not_even_iff_odd, ← Nat.not_even_iff_odd, even_defect_iff_even_card_add]

/-- For `Z` of defect `0` and `M ⊆ singles Z`, `swapSubsymbol Z M` has defect congruent to `0`
modulo `4` if and only if `|M*| + |M_*|` is even. -/
theorem defect_swapSubsymbol_modEq_four_zero_iff {Z M : LusztigSymbol} (hZ : Z.defect = 0)
    (hM : M ⊆ singles Z) :
    (swapSubsymbol Z M).defect ≡ 0 [ZMOD 4] ↔ Even (M.fst.card + M.snd.card) := by
  rw [defect_swapSubsymbol hZ hM, Int.ModEq, Int.zero_emod, ← even_defect_iff_even_card_add,
    Int.even_iff]
  omega

/-- For `Z` of defect `0` and `M ⊆ singles Z`, `swapSubsymbol Z M` has defect congruent to `2`
modulo `4` if and only if `|M*| + |M_*|` is odd. -/
theorem defect_swapSubsymbol_modEq_four_two_iff {Z M : LusztigSymbol} (hZ : Z.defect = 0)
    (hM : M ⊆ singles Z) :
    (swapSubsymbol Z M).defect ≡ 2 [ZMOD 4] ↔ Odd (M.fst.card + M.snd.card) := by
  rw [defect_swapSubsymbol hZ hM, Int.ModEq, show (2 : ℤ) % 4 = 2 by norm_num,
    ← odd_defect_iff_odd_card_add, Int.odd_iff]
  omega

/-- `Fintype` instance on subsymbols of `Z` of fixed total entry count `k`. -/
scoped instance instFintypeSubsymbolCardAdd (Z : LusztigSymbol) (k : ℕ) :
    Fintype {M : LusztigSymbol // M ⊆ Z ∧ M.fst.card + M.snd.card = k} :=
  Fintype.ofEquiv {M : {M : LusztigSymbol // M ⊆ Z} // M.1.fst.card + M.1.snd.card = k}
    { toFun := fun M ↦ ⟨M.1.1, M.1.2, M.2⟩
      invFun := fun M ↦ ⟨⟨M.1, M.2.1⟩, M.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_attach_filter_eq_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    (B.attach.filter (fun x ↦ x.1 ∈ A)).card = A.card := by
  have hmap : (B.attach.filter (fun x ↦ x.1 ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      A := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hAB hx⟩, hx, rfl⟩⟩
  calc
    (B.attach.filter (fun x ↦ x.1 ∈ A)).card
        = ((B.attach.filter (fun x ↦ x.1 ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
      (Finset.card_map _).symm
    _ = A.card := congrArg Finset.card hmap

private lemma subset_of_map_attach_filter (B : Finset ℕ) (P : ↥B → Prop) [DecidablePred P] :
    (B.attach.filter P).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ B := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
  exact y.2

private def subsymbolCardAddEquiv (Z : LusztigSymbol) (k : ℕ) :
    {M : LusztigSymbol // M ⊆ Z ∧ M.fst.card + M.snd.card = k} ≃
      {S : Finset (↥Z.fst ⊕ ↥Z.snd) // S.card = k} where
  toFun M :=
    ⟨(Z.fst.attach.filter (fun x ↦ x.1 ∈ M.1.fst)).disjSum
      (Z.snd.attach.filter (fun x ↦ x.1 ∈ M.1.snd)), by
      have hMZ := LusztigSymbol.subset_iff.mp M.2.1
      rw [Finset.card_disjSum, card_attach_filter_eq_of_subset hMZ.1,
        card_attach_filter_eq_of_subset hMZ.2, M.2.2]⟩
  invFun S :=
    ⟨⟨(Z.fst.attach.filter (fun x ↦ Sum.inl x ∈ S.1)).map
        ⟨Subtype.val, Subtype.val_injective⟩,
      (Z.snd.attach.filter (fun x ↦ Sum.inr x ∈ S.1)).map
        ⟨Subtype.val, Subtype.val_injective⟩⟩,
      ⟨LusztigSymbol.subset_iff.mpr
        ⟨subset_of_map_attach_filter Z.fst _, subset_of_map_attach_filter Z.snd _⟩, by
        have hS : (Z.fst.attach.filter (fun x ↦ Sum.inl x ∈ S.1)).disjSum
            (Z.snd.attach.filter (fun x ↦ Sum.inr x ∈ S.1)) = S.1 := by
          ext z; rcases z with x | y <;> simp
        dsimp only
        rw [Finset.card_map, Finset.card_map, ← Finset.card_disjSum, hS, S.2]⟩⟩
  left_inv M := by
    apply Subtype.ext; rw [LusztigSymbol.ext_iff]
    have hMZ := LusztigSymbol.subset_iff.mp M.2.1
    constructor <;> ext x <;>
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_disjSum]
    · constructor
      · rintro ⟨_, ⟨a, ha, hay⟩ | ⟨_, _, hby⟩, rfl⟩
        · cases hay; exact ha
        · cases hby
      · exact fun hx ↦ ⟨⟨x, hMZ.1 hx⟩, Or.inl ⟨⟨x, hMZ.1 hx⟩, hx, rfl⟩, rfl⟩
    · constructor
      · rintro ⟨_, ⟨_, _, hay⟩ | ⟨b, hb, hby⟩, rfl⟩
        · cases hay
        · cases hby; exact hb
      · exact fun hx ↦ ⟨⟨x, hMZ.2 hx⟩, Or.inr ⟨⟨x, hMZ.2 hx⟩, hx, rfl⟩, rfl⟩
  right_inv S := by
    apply Subtype.ext; ext z; rcases z with x | y <;> simp

/-- The number of subsymbols `M ⊆ Z` with `|M*| + |M_*| = k` equals
`Nat.choose (|Z*| + |Z_*|) k`. -/
theorem card_subsymbol_card_add_eq (Z : LusztigSymbol) (k : ℕ) :
    Fintype.card {M : LusztigSymbol // M ⊆ Z ∧ M.fst.card + M.snd.card = k} =
      Nat.choose (Z.fst.card + Z.snd.card) k := by
  rw [Fintype.card_congr (subsymbolCardAddEquiv Z k), Fintype.card_finset_len, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe]

private lemma card_subsymbol_filter_eq (Z : LusztigSymbol) (P : ℕ → Prop) [DecidablePred P] :
    Fintype.card {M : {M : LusztigSymbol // M ⊆ Z} // P (M.1.fst.card + M.1.snd.card)} =
      ∑ k ∈ (Finset.range (Z.fst.card + Z.snd.card + 1)).filter P,
        Nat.choose (Z.fst.card + Z.snd.card) k := by
  let s : Finset ℕ := (Finset.range (Z.fst.card + Z.snd.card + 1)).filter P
  let e : {M : {M : LusztigSymbol // M ⊆ Z} // P (M.1.fst.card + M.1.snd.card)} ≃
      Σ k : ↥s, {M : LusztigSymbol // M ⊆ Z ∧ M.fst.card + M.snd.card = k.1} :=
    { toFun := fun M ↦
        have hMZ := LusztigSymbol.subset_iff.mp M.1.2
        have hlt : M.1.1.fst.card + M.1.1.snd.card < Z.fst.card + Z.snd.card + 1 := by
          have h1 := Finset.card_le_card hMZ.1
          have h2 := Finset.card_le_card hMZ.2
          omega
        ⟨⟨M.1.1.fst.card + M.1.1.snd.card,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, M.2⟩⟩,
          ⟨M.1.1, M.1.2, rfl⟩⟩
      invFun := fun ⟨k, M⟩ ↦ ⟨⟨M.1, M.2.1⟩, M.2.2.symm ▸ (Finset.mem_filter.mp k.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨k, _⟩, ⟨M, hM, hcard⟩⟩ ↦ by
        dsimp only at hcard
        subst hcard
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma,
    Finset.sum_coe_sort s (fun k ↦
      Fintype.card {M : LusztigSymbol // M ⊆ Z ∧ M.fst.card + M.snd.card = k})]
  exact Finset.sum_congr rfl fun k _ ↦ card_subsymbol_card_add_eq Z k

private lemma card_symbolFamily_inter_eq_choose {c : LusztigSymbolClass} (hc : c.defect = 0)
    (T : Set LusztigSymbolClass) [Fintype ↥(symbolFamily c ∩ T)]
    (P : ℕ → Prop) [DecidablePred P]
    (hiff : ∀ M : {M : LusztigSymbol // M ⊆ singles c.rep},
      ((symbolFamilyEquiv c M : ↥(symbolFamily c)) : LusztigSymbolClass) ∈ T ↔
        P (M.1.fst.card + M.1.snd.card)) :
    Fintype.card ↥(symbolFamily c ∩ T) =
      ∑ k ∈ (Finset.range (2 * symbolClassDegree c + 1)).filter P,
        Nat.choose (2 * symbolClassDegree c) k := by
  let e : ↥(symbolFamily c ∩ T) ≃
      {M : {M : LusztigSymbol // M ⊆ singles c.rep} // P (M.1.fst.card + M.1.snd.card)} :=
    { toFun := fun x ↦
        ⟨(symbolFamilyEquiv c).symm ⟨x.1, x.2.1⟩,
          (hiff _).mp (by simpa only [Equiv.apply_symm_apply] using x.2.2)⟩
      invFun := fun M ↦
        ⟨(symbolFamilyEquiv c M.1 : LusztigSymbolClass),
          (symbolFamilyEquiv c M.1).2, (hiff M.1).mpr M.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp only [Equiv.apply_symm_apply])
      right_inv := fun _ ↦ Subtype.ext (by simp only [Subtype.coe_eta, Equiv.symm_apply_apply]) }
  have htwo : (singles c.rep).fst.card + (singles c.rep).snd.card = 2 * symbolClassDegree c := by
    rw [two_mul_symbolDegree (by rw [LusztigSymbolClass.defect_rep]; exact hc),
      symbolClassDegree_def]
  rw [Fintype.card_congr e, card_subsymbol_filter_eq (singles c.rep) P, htwo]

/-- For `c ∈ phi n 0`, `|symbolFamily c ∩ phiPlus n|` equals the sum of
`Nat.choose (2 * symbolClassDegree c) k` over even `k`. -/
theorem card_symbolFamily_inter_phiPlus {n : ℕ} {c : LusztigSymbolClass}
    (hc : c ∈ LusztigSymbolClass.phi n 0) :
    Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiPlus n) =
      ∑ k ∈ (Finset.range (2 * symbolClassDegree c + 1)).filter Even,
        Nat.choose (2 * symbolClassDegree c) k := by
  refine card_symbolFamily_inter_eq_choose hc.2 (LusztigSymbolClass.phiPlus n) Even fun M ↦ ?_
  have hrep : c.rep.defect = 0 := by rw [LusztigSymbolClass.defect_rep]; exact hc.2
  rw [symbolFamilyEquiv_apply, LusztigSymbolClass.mem_phiPlus_iff, LusztigSymbolClass.rank_mk,
    LusztigSymbolClass.defect_mk, rank_swapSubsymbol M.2, LusztigSymbolClass.rank_rep,
    defect_swapSubsymbol_modEq_four_zero_iff hrep M.2, and_iff_right hc.1]

/-- For `c ∈ phi n 0`, `|symbolFamily c ∩ phiMinus n|` equals the sum of
`Nat.choose (2 * symbolClassDegree c) k` over odd `k`. -/
theorem card_symbolFamily_inter_phiMinus {n : ℕ} {c : LusztigSymbolClass}
    (hc : c ∈ LusztigSymbolClass.phi n 0) :
    Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiMinus n) =
      ∑ k ∈ (Finset.range (2 * symbolClassDegree c + 1)).filter Odd,
        Nat.choose (2 * symbolClassDegree c) k := by
  refine card_symbolFamily_inter_eq_choose hc.2 (LusztigSymbolClass.phiMinus n) Odd fun M ↦ ?_
  have hrep : c.rep.defect = 0 := by rw [LusztigSymbolClass.defect_rep]; exact hc.2
  rw [symbolFamilyEquiv_apply, LusztigSymbolClass.mem_phiMinus_iff, LusztigSymbolClass.rank_mk,
    LusztigSymbolClass.defect_mk, rank_swapSubsymbol M.2, LusztigSymbolClass.rank_rep,
    defect_swapSubsymbol_modEq_four_two_iff hrep M.2, and_iff_right hc.1]

/-- Alternating binomial sum identity: the sum of `m.choose k` over even `k` minus the sum over
odd `k` equals `1` when `m = 0` and `0` when `m ≥ 1`. -/
theorem sum_choose_even_sub_odd (m : ℕ) :
    (∑ k ∈ (Finset.range (m + 1)).filter Even, (Nat.choose m k : ℤ)) -
      (∑ k ∈ (Finset.range (m + 1)).filter Odd, (Nat.choose m k : ℤ)) =
      if m = 0 then 1 else 0 := by
  have halt := Int.alternating_sum_range_choose (n := m)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Even] at halt
  have hev : ∑ k ∈ (Finset.range (m + 1)).filter Even, (-1 : ℤ) ^ k * (m.choose k : ℤ) =
      ∑ k ∈ (Finset.range (m + 1)).filter Even, (m.choose k : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.neg_one_pow, one_mul]
  have hodd : ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ Even k),
        (-1 : ℤ) ^ k * (m.choose k : ℤ) =
      -(∑ k ∈ (Finset.range (m + 1)).filter Odd, (m.choose k : ℤ)) := by
    have hfilt : (Finset.range (m + 1)).filter (fun k ↦ ¬ Even k) =
        (Finset.range (m + 1)).filter Odd := by ext k; simp [Nat.not_even_iff_odd]
    rw [hfilt, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [(Finset.mem_filter.mp hk).2.neg_one_pow, neg_one_mul]
  rw [hev, hodd, ← sub_eq_add_neg] at halt
  exact halt

/-! ### Signed Family Cancellation and Even-Minus-Odd Class Difference -/

/-- For `c ∈ phi n 0`, `|symbolFamily c ∩ phiPlus n| - |symbolFamily c ∩ phiMinus n|` equals `1`
if `symbolClassDegree c = 0` and `0` otherwise. -/
theorem card_symbolFamily_inter_phiPlus_sub_phiMinus {n : ℕ} {c : LusztigSymbolClass}
    (hc : c ∈ LusztigSymbolClass.phi n 0) :
    (Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiPlus n) : ℤ) -
      (Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiMinus n) : ℤ) =
      if symbolClassDegree c = 0 then 1 else 0 := by
  rw [card_symbolFamily_inter_phiPlus hc, card_symbolFamily_inter_phiMinus hc,
    Nat.cast_sum, Nat.cast_sum, sum_choose_even_sub_odd]
  have h0 : (2 * symbolClassDegree c = 0) ↔ symbolClassDegree c = 0 := by omega
  simp [h0]

/-- Signed family cancellation stated for any special class `c` of rank `n`. -/
theorem card_symbolFamily_inter_phiPlus_sub_phiMinus_of_isSpecialClass {n : ℕ}
    {c : LusztigSymbolClass} (hrank : c.rank = n) (hsp : IsSpecialClass c) :
    (Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiPlus n) : ℤ) -
      (Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiMinus n) : ℤ) =
      if symbolClassDegree c = 0 then 1 else 0 :=
  card_symbolFamily_inter_phiPlus_sub_phiMinus ⟨hrank, hsp.defect_eq_zero⟩

/-- Explicit indexed-union form of signed family cancellation for `c ∈ phi n 0`. -/
theorem card_symbolFamily_inter_biUnion_modEq_four_sub {n : ℕ} {c : LusztigSymbolClass}
    (hc : c ∈ LusztigSymbolClass.phi n 0) :
    ((symbolFamily c ∩
        ⋃ d ∈ {d : ℤ | d ≡ 0 [ZMOD 4]}, LusztigSymbolClass.phi n d).ncard : ℤ) -
      ((symbolFamily c ∩
        ⋃ d ∈ {d : ℤ | d ≡ 2 [ZMOD 4]}, LusztigSymbolClass.phi n d).ncard : ℤ) =
      if symbolClassDegree c = 0 then 1 else 0 := by
  rw [← LusztigSymbolClass.phiPlus_eq_biUnion n, ← LusztigSymbolClass.phiMinus_eq_biUnion n,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    ← fintype_card_eq_finite_toFinset_card (Set.toFinite _),
    ← fintype_card_eq_finite_toFinset_card (Set.toFinite _)]
  exact card_symbolFamily_inter_phiPlus_sub_phiMinus hc

/-- Explicit indexed-union form of signed family cancellation for any special class `c` of rank
`n`. -/
theorem card_symbolFamily_inter_biUnion_modEq_four_sub_of_isSpecialClass {n : ℕ}
    {c : LusztigSymbolClass} (hrank : c.rank = n) (hsp : IsSpecialClass c) :
    ((symbolFamily c ∩
        ⋃ d ∈ {d : ℤ | d ≡ 0 [ZMOD 4]}, LusztigSymbolClass.phi n d).ncard : ℤ) -
      ((symbolFamily c ∩
        ⋃ d ∈ {d : ℤ | d ≡ 2 [ZMOD 4]}, LusztigSymbolClass.phi n d).ncard : ℤ) =
      if symbolClassDegree c = 0 then 1 else 0 :=
  card_symbolFamily_inter_biUnion_modEq_four_sub ⟨hrank, hsp.defect_eq_zero⟩

/-- `Fintype` instance on degree-`0` special classes in `phi n 0`. -/
instance instFintypePhiZeroSpecialDegZero (n : ℕ) :
    Fintype {c : LusztigSymbolClass //
      c ∈ LusztigSymbolClass.phi n 0 ∧ IsSpecialClass c ∧ symbolClassDegree c = 0} :=
  Fintype.ofEquiv
    {c : ↥(LusztigSymbolClass.phi n 0) // IsSpecialClass c.1 ∧ symbolClassDegree c.1 = 0}
    { toFun := fun c ↦ ⟨c.1.1, c.1.2, c.2⟩
      invFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma isDegenerate_iff_isSpecialClass_and_degree_zero {c : LusztigSymbolClass}
    (hc : c.defect = 0) :
    c.IsDegenerate ↔ IsSpecialClass c ∧ symbolClassDegree c = 0 :=
  ⟨fun h ↦ ⟨IsSpecialClass.of_isDegenerate h,
      (isDegenerate_iff_symbolClassDegree_zero hc).mp h⟩,
   fun h ↦ (isDegenerate_iff_symbolClassDegree_zero hc).mpr h.2⟩

private lemma isDegenerateBipartition_cast_iff {a b : ℕ} (h : a = b) (σ : Bipartition a) :
    IsDegenerateBipartition (Equiv.cast (congrArg Bipartition h) σ) ↔
      IsDegenerateBipartition σ := by
  subst h
  rfl

private lemma cast_bipartition_symm_cast {a b : ℕ} (h : a = b) (x : Bipartition a) :
    Equiv.cast (congrArg Bipartition h.symm) (Equiv.cast (congrArg Bipartition h) x) = x := by
  subst h
  rfl

private lemma cast_bipartition_cast_symm {a b : ℕ} (h : a = b) (x : Bipartition b) :
    Equiv.cast (congrArg Bipartition h) (Equiv.cast (congrArg Bipartition h.symm) x) = x := by
  subst h
  rfl

/-- The number of degree-`0` special classes in `phi n 0` equals `halfPartitionCount n`. -/
theorem card_phi_zero_special_degree_zero (n : ℕ) :
    Fintype.card {c : LusztigSymbolClass //
      c ∈ LusztigSymbolClass.phi n 0 ∧ IsSpecialClass c ∧ symbolClassDegree c = 0} =
      halfPartitionCount n := by
  have hd0 : LusztigSymbol.defectShift 0 ≤ n := by simp
  have hzero : n - LusztigSymbol.defectShift 0 = n := by simp
  let e : {c : LusztigSymbolClass //
        c ∈ LusztigSymbolClass.phi n 0 ∧ IsSpecialClass c ∧ symbolClassDegree c = 0} ≃
      {σ : Bipartition n // IsDegenerateBipartition σ} :=
    { toFun := fun c ↦
        ⟨Equiv.cast (congrArg Bipartition hzero)
          (upsilonBipartitionEquiv n 0 hd0 ⟨c.1, c.2.1⟩), by
          have hdeg := (isDegenerate_iff_isSpecialClass_and_degree_zero c.2.1.2).mpr c.2.2
          rw [isDegenerateBipartition_cast_iff hzero]
          exact (isDegenerate_upsilonBipartitionEquiv_iff ⟨c.1, c.2.1⟩).mp hdeg⟩
      invFun := fun σ ↦
        let x := (upsilonBipartitionEquiv n 0 hd0).symm
          (Equiv.cast (congrArg Bipartition hzero.symm) σ.1)
        ⟨x.1, x.2, by
          have hb : IsDegenerateBipartition (upsilonBipartitionEquiv n 0 hd0 x) := by
            dsimp only [x]
            rw [Equiv.apply_symm_apply, isDegenerateBipartition_cast_iff hzero.symm]
            exact σ.2
          exact (isDegenerate_iff_isSpecialClass_and_degree_zero x.2.2).mp
            ((isDegenerate_upsilonBipartitionEquiv_iff x).mpr hb)⟩
      left_inv := fun c ↦ Subtype.ext (by
        dsimp only
        rw [cast_bipartition_symm_cast hzero, Equiv.symm_apply_apply])
      right_inv := fun σ ↦ Subtype.ext (by
        dsimp only
        rw [Equiv.apply_symm_apply, cast_bipartition_cast_symm hzero]) }
  rw [Fintype.card_congr e, Fintype.card_subtype, card_filter_isDegenerate_bipartition]

private lemma card_inter_phi_sub_eq_sum {n : ℕ} {T : Set LusztigSymbolClass} [Fintype ↥T]
    (hT_fin : T.Finite) (hT_sub : T ⊆ LusztigSymbolClass.phiEven n)
    (hS_fin : {c ∈ LusztigSymbolClass.phi n 0 | IsSpecialClass c}.Finite)
    [∀ c, Fintype ↥(symbolFamily c ∩ T)] :
    Fintype.card ↥T =
      ∑ c ∈ hS_fin.toFinset, Fintype.card ↥(symbolFamily c ∩ T) := by
  let S : Finset LusztigSymbolClass := hS_fin.toFinset
  let F (c : LusztigSymbolClass) : Finset LusztigSymbolClass :=
    (hT_fin.subset (@Set.inter_subset_right _ (symbolFamily c) T)).toFinset
  have hT_eq : hT_fin.toFinset = S.biUnion F := by
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, S, F, Set.mem_inter_iff]
    constructor
    · intro hy
      have hev : y ∈ LusztigSymbolClass.phiEven n := hT_sub hy
      rw [phiEven_eq_biUnion_symbolFamily] at hev
      rcases Set.mem_iUnion₂.mp hev with ⟨c, hc, hyc⟩
      exact ⟨c, hc, hyc, hy⟩
    · rintro ⟨c, _, _, hy⟩
      exact hy
  have hdisj : (S : Set LusztigSymbolClass).PairwiseDisjoint F := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    have hdisj := pairwiseDisjoint_symbolFamily n (hS_fin.mem_toFinset.mp hc₁)
      (hS_fin.mem_toFinset.mp hc₂) hne
    exact Set.disjoint_left.mp hdisj
      ((Set.Finite.mem_toFinset _).mp hy₁).1 ((Set.Finite.mem_toFinset _).mp hy₂).1
  rw [fintype_card_eq_finite_toFinset_card hT_fin, hT_eq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact (fintype_card_eq_finite_toFinset_card
    (hT_fin.subset (@Set.inter_subset_right _ (symbolFamily c) T))).symm

/-- For every `n : ℕ`, `|phiPlus n| - |phiMinus n| = halfPartitionCount n`. -/
theorem card_phiPlus_sub_card_phiMinus (n : ℕ) :
    (Fintype.card ↥(LusztigSymbolClass.phiPlus n) : ℤ) -
      (Fintype.card ↥(LusztigSymbolClass.phiMinus n) : ℤ) =
      (halfPartitionCount n : ℤ) := by
  have hS_fin : {c ∈ LusztigSymbolClass.phi n 0 | IsSpecialClass c}.Finite :=
    (LusztigSymbolClass.finite_phiEven n).subset fun c hc ↦ ⟨hc.1.1, by simp [hc.1.2]⟩
  have hplus_sub : LusztigSymbolClass.phiPlus n ⊆ LusztigSymbolClass.phiEven n := by
    rw [LusztigSymbolClass.phiEven_eq_phiPlus_union_phiMinus]; exact Set.subset_union_left
  have hminus_sub : LusztigSymbolClass.phiMinus n ⊆ LusztigSymbolClass.phiEven n := by
    rw [LusztigSymbolClass.phiEven_eq_phiPlus_union_phiMinus]; exact Set.subset_union_right
  rw [card_inter_phi_sub_eq_sum (LusztigSymbolClass.finite_phiPlus n) hplus_sub hS_fin,
    card_inter_phi_sub_eq_sum (LusztigSymbolClass.finite_phiMinus n) hminus_sub hS_fin,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hsum_ite :
      ∑ c ∈ hS_fin.toFinset,
          ((Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiPlus n) : ℤ) -
            (Fintype.card ↥(symbolFamily c ∩ LusztigSymbolClass.phiMinus n) : ℤ)) =
        ∑ c ∈ hS_fin.toFinset, if symbolClassDegree c = 0 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun c hc ↦
      card_symbolFamily_inter_phiPlus_sub_phiMinus (hS_fin.mem_toFinset.mp hc).1
  rw [hsum_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  let e : ↥(hS_fin.toFinset.filter (fun c ↦ symbolClassDegree c = 0)) ≃
      {c : LusztigSymbolClass //
        c ∈ LusztigSymbolClass.phi n 0 ∧ IsSpecialClass c ∧ symbolClassDegree c = 0} :=
    { toFun := fun c ↦
        have hc := Finset.mem_filter.mp c.2
        have hcS := hS_fin.mem_toFinset.mp hc.1
        ⟨c.1, hcS.1, hcS.2, hc.2⟩
      invFun := fun c ↦
        ⟨c.1, Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr ⟨c.2.1, c.2.2.1⟩, c.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_filt :
      (hS_fin.toFinset.filter (fun c ↦ symbolClassDegree c = 0)).card = halfPartitionCount n := by
    rw [← Fintype.card_coe (hS_fin.toFinset.filter (fun c ↦ symbolClassDegree c = 0)),
      Fintype.card_congr e, card_phi_zero_special_degree_zero n]
  exact_mod_cast hcard_filt

/-! ### Second Proof of the Quadratic Bipartition Recurrence -/

private lemma modEq_four_zero_iff_exists_even (d : ℤ) :
    d ≡ 0 [ZMOD 4] ↔ ∃ k : ℤ, Even k ∧ d = 2 * k := by
  rw [Int.ModEq, Int.zero_emod]
  refine ⟨fun hd ↦ ⟨d / 2, Int.even_iff.mpr (by omega), by omega⟩, ?_⟩
  rintro ⟨k, hk, rfl⟩; rw [Int.even_iff] at hk; omega

private lemma modEq_four_two_iff_exists_odd (d : ℤ) :
    d ≡ 2 [ZMOD 4] ↔ ∃ k : ℤ, Odd k ∧ d = 2 * k := by
  rw [Int.ModEq, show (2 : ℤ) % 4 = 2 by norm_num]
  refine ⟨fun hd ↦ ⟨d / 2, Int.odd_iff.mpr (by omega), by omega⟩, ?_⟩
  rintro ⟨k, hk, rfl⟩; rw [Int.odd_iff] at hk; omega

private lemma abs_le_of_phi_two_mul {n : ℕ} {k : ℤ} {c : LusztigSymbolClass}
    (hc : c ∈ LusztigSymbolClass.phi n (2 * k)) :
    k ∈ Finset.Icc (-(n : ℤ)) n := by
  have hle : LusztigSymbol.defectShift (2 * k) ≤ n := by
    have h := c.defectShift_le_rank
    rw [hc.1, hc.2] at h
    exact h
  rw [defectShift_two_mul] at hle
  have hsq : k.natAbs ≤ n := by
    by_contra! hlt
    have h1 : 1 ≤ k.natAbs := Nat.one_le_of_lt hlt
    have h2 : k.natAbs ≤ k.natAbs ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    omega
  rw [Finset.mem_Icc]
  omega

private lemma card_phi_parity_eq_sum_Icc (n : ℕ) (T : Set LusztigSymbolClass) [Fintype ↥T]
    (hT_fin : T.Finite) (P : ℤ → Prop) [DecidablePred P]
    (hiff : ∀ c : LusztigSymbolClass, c ∈ T ↔ ∃ k : ℤ, P k ∧ c ∈ LusztigSymbolClass.phi n (2 * k)) :
    Fintype.card ↥T =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter P, bipartitionCountInt ((n : ℤ) - k ^ 2) := by
  classical
  let K : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter P
  let F (k : ℤ) : Finset LusztigSymbolClass :=
    (Set.toFinite (LusztigSymbolClass.phi n (2 * k))).toFinset
  have hP_eq : hT_fin.toFinset = K.biUnion F := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, K, F, Finset.mem_filter]
    constructor
    · intro hc
      rcases (hiff c).mp hc with ⟨k, hkP, hck⟩
      exact ⟨k, ⟨abs_le_of_phi_two_mul hck, hkP⟩, hck⟩
    · rintro ⟨k, ⟨_, hkP⟩, hck⟩
      exact (hiff c).mpr ⟨k, hkP, hck⟩
  have hdisj : (K : Set ℤ).PairwiseDisjoint F := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc₁ hc₂
    have hc1 : c ∈ LusztigSymbolClass.phi n (2 * k₁) := (Set.Finite.mem_toFinset _).mp hc₁
    have hc2 : c ∈ LusztigSymbolClass.phi n (2 * k₂) := (Set.Finite.mem_toFinset _).mp hc₂
    have h2 : 2 * k₁ ≠ 2 * k₂ := by omega
    exact Set.disjoint_left.mp
      (LusztigSymbolClass.pairwiseDisjoint_phi n trivial trivial h2) hc1 hc2
  rw [fintype_card_eq_finite_toFinset_card hT_fin, hP_eq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← fintype_card_eq_finite_toFinset_card (Set.toFinite (LusztigSymbolClass.phi n (2 * k))),
    card_phi_two_mul_eq_bipartitionCountInt]

private lemma sum_Icc_filter_bipartitionCountInt_eq_finsum (n : ℕ) (P : ℤ → Prop)
    [DecidablePred P] :
    (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter P, bipartitionCountInt ((n : ℤ) - k ^ 2)) =
      ∑ᶠ k : ℤ, if P k then bipartitionCountInt ((n : ℤ) - k ^ 2) else 0 := by
  rw [Finset.sum_filter]
  symm
  refine Int.finsum_eq_sum_Icc_symm fun k hk ↦ ?_
  have hsq : (n : ℤ) < k ^ 2 := by nlinarith [abs_nonneg k, sq_abs k]
  rw [bipartitionCountInt_of_neg (by omega), ite_self]

/-- Cardinality of `phiPlus n` as a bounded sum over even `k ∈ [-n, n]`:
`|\Phi_n^+| = \sum_{k \in [-n, n],\text{ even}} p_2(n - k^2)`. -/
theorem card_phiPlus_eq_sum_Icc_bipartitionCountInt (n : ℕ) :
    Fintype.card ↥(LusztigSymbolClass.phiPlus n) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter Even, bipartitionCountInt ((n : ℤ) - k ^ 2) := by
  classical
  refine card_phi_parity_eq_sum_Icc n (LusztigSymbolClass.phiPlus n)
    (LusztigSymbolClass.finite_phiPlus n) Even fun c ↦ ?_
  simp only [LusztigSymbolClass.mem_phiPlus_iff, LusztigSymbolClass.mem_phi_iff,
    modEq_four_zero_iff_exists_even]
  exact ⟨fun ⟨hr, k, hke, hkd⟩ ↦ ⟨k, hke, hr, hkd⟩, fun ⟨k, hke, hr, hkd⟩ ↦ ⟨hr, k, hke, hkd⟩⟩

/-- Bilateral `finsum` formula for `|phiPlus n|`:
`|\Phi_n^+| = \sum_{k \in \mathbb{Z},\text{ even}} p_2(n - k^2)`. -/
theorem card_phiPlus_eq_finsum_bipartitionCountInt (n : ℕ) :
    Fintype.card ↥(LusztigSymbolClass.phiPlus n) =
      ∑ᶠ k : ℤ, if Even k then bipartitionCountInt ((n : ℤ) - k ^ 2) else 0 := by
  classical
  exact (card_phiPlus_eq_sum_Icc_bipartitionCountInt n).trans
    (sum_Icc_filter_bipartitionCountInt_eq_finsum n Even)

/-- Cardinality of `phiMinus n` as a bounded sum over odd `k ∈ [-n, n]`:
`|\Phi_n^-| = \sum_{k \in [-n, n],\text{ odd}} p_2(n - k^2)`. -/
theorem card_phiMinus_eq_sum_Icc_bipartitionCountInt (n : ℕ) :
    Fintype.card ↥(LusztigSymbolClass.phiMinus n) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter Odd, bipartitionCountInt ((n : ℤ) - k ^ 2) := by
  classical
  refine card_phi_parity_eq_sum_Icc n (LusztigSymbolClass.phiMinus n)
    (LusztigSymbolClass.finite_phiMinus n) Odd fun c ↦ ?_
  simp only [LusztigSymbolClass.mem_phiMinus_iff, LusztigSymbolClass.mem_phi_iff,
    modEq_four_two_iff_exists_odd]
  exact ⟨fun ⟨hr, k, hko, hkd⟩ ↦ ⟨k, hko, hr, hkd⟩, fun ⟨k, hko, hr, hkd⟩ ↦ ⟨hr, k, hko, hkd⟩⟩

/-- Bilateral `finsum` formula for `|phiMinus n|`:
`|\Phi_n^-| = \sum_{k \in \mathbb{Z},\text{ odd}} p_2(n - k^2)`. -/
theorem card_phiMinus_eq_finsum_bipartitionCountInt (n : ℕ) :
    Fintype.card ↥(LusztigSymbolClass.phiMinus n) =
      ∑ᶠ k : ℤ, if Odd k then bipartitionCountInt ((n : ℤ) - k ^ 2) else 0 := by
  classical
  exact (card_phiMinus_eq_sum_Icc_bipartitionCountInt n).trans
    (sum_Icc_filter_bipartitionCountInt_eq_finsum n Odd)

private lemma finsum_bipartitionCountInt_sub_sq_eq_sum_Icc (n : ℕ) :
    (∑ᶠ k : ℤ,
        if k = 0 then (0 : ℤ)
        else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        if k = 0 then (0 : ℤ)
        else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
  refine Int.finsum_eq_sum_Icc_symm fun k hk ↦ ?_
  have hsq : (n : ℤ) < k ^ 2 := by nlinarith [abs_nonneg k, sq_abs k]
  rw [bipartitionCountInt_of_neg (by omega), Nat.cast_zero, mul_zero, ite_self]

/-- **Quadratic recurrence for bipartition numbers (second proof, special-symbol method)**:
for every $n \ge 0$,
$p_2(n) = p(n / 2) + \sum_{k \in \mathbb{Z} \setminus \{0\}} (-1)^{k - 1} p_2(n - k^2)$. -/
theorem bipartitionCount_recurrence_secondProof (n : ℕ) :
    (bipartitionCount n : ℤ) =
      (halfPartitionCount n : ℤ) +
        ∑ᶠ k : ℤ,
          if k = 0 then 0
          else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
  have hdiff := card_phiPlus_sub_card_phiMinus n
  rw [card_phiPlus_eq_sum_Icc_bipartitionCountInt n,
    card_phiMinus_eq_sum_Icc_bipartitionCountInt n, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib] at hdiff
  have hsigned :
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          ((if Even k then (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) else 0) -
            (if Odd k then (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) else 0)) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          k.negOnePow • (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Int.even_or_odd k with hk_ev | hk_odd
    · have hnot : ¬ Odd k := Int.not_odd_iff_even.mpr hk_ev
      rw [ite_eq_left hk_ev, ite_eq_right hnot, sub_zero, Int.negOnePow_even k hk_ev, one_smul]
    · have hnot : ¬ Even k := Int.not_even_iff_odd.mpr hk_odd
      rw [ite_eq_right hnot, ite_eq_left hk_odd, zero_sub, Int.negOnePow_odd k hk_odd,
        Units.neg_smul, one_smul]
  rw [hsigned] at hdiff
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0mem] at hdiff
  have h0term : (0 : ℤ).negOnePow • (bipartitionCountInt ((n : ℤ) - (0 : ℤ) ^ 2) : ℤ) =
      (bipartitionCount n : ℤ) := by simp
  rw [h0term] at hdiff
  have herase :
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
          k.negOnePow • (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) =
        -∑ᶠ k : ℤ,
          if k = 0 then (0 : ℤ)
          else Int.negOnePow (k - 1) * (bipartitionCountInt ((n : ℤ) - k ^ 2) : ℤ) := by
    rw [finsum_bipartitionCountInt_sub_sq_eq_sum_Icc n, ← Finset.add_sum_erase _ _ h0mem,
      ite_eq_left rfl, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hpow : (Int.negOnePow (k - 1) : ℤ) = -(k.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]
      ring
    rw [ite_eq_right hk0, hpow, neg_mul, neg_neg, Units.smul_def, smul_eq_mul]
  rw [herase] at hdiff
  omega

/-- Finite `Finset.Icc (-n) n` form of the quadratic recurrence for bipartition numbers (second
proof): for every $n \ge 0$,
$p_2(n) = p(n / 2) + \sum_{k \in [-n, n] \setminus \{0\}, k^2 \le n} (-1)^{k - 1} p_2(n - k^2)$. -/
theorem bipartitionCount_eq_halfPartitionCount_add_sum_Icc_secondProof (n : ℕ) :
    (bipartitionCount n : ℤ) =
      (halfPartitionCount n : ℤ) +
        ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ k ≠ 0 ∧ k ^ 2 ≤ (n : ℤ)),
          Int.negOnePow (k - 1) * (bipartitionCount (n - k.natAbs ^ 2) : ℤ) := by
  rw [bipartitionCount_recurrence_secondProof n]
  congr 1
  rw [finsum_bipartitionCountInt_sub_sq_eq_sum_Icc n, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkn : k ≠ 0 ∧ k ^ 2 ≤ (n : ℤ)
  · have hnat : k.natAbs ^ 2 ≤ n := by
      rw [← Int.ofNat_le, Nat.cast_pow, Int.natAbs_sq]
      exact hkn.2
    rw [ite_eq_right hkn.1, ite_eq_left hkn, ← Int.natAbs_sq k,
      show (n : ℤ) - (k.natAbs : ℤ) ^ 2 = ((n - k.natAbs ^ 2 : ℕ) : ℤ) by
        push_cast [hnat]; ring,
      bipartitionCountInt_natCast]
  · rw [ite_eq_right hkn]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
    · have hgt : (n : ℤ) < k ^ 2 := by omega
      rw [ite_eq_right hk0, bipartitionCountInt_of_neg (by omega), Nat.cast_zero, mul_zero]

end Papers.arxiv_2406_14851
