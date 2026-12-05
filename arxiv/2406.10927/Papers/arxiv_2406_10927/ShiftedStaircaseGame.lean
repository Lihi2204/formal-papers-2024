module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, "Ungar Games on
   the Young-Fibonacci and the Shifted Staircase Lattices", arXiv:2406.10927,
   https://arxiv.org/abs/2406.10927. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10927.GoodBinaryMoves
public import Papers.arxiv_2406_10927.GoodBinaryEnumeration

/-!
# Eeta Wins and Enumeration on the Shifted Staircase Lattice `J(\mathrm{SS}_n)`

This module characterizes the Eeta wins of the Ungar game on the lattice
`LowerSet (ShiftedStaircase n)` (`J(\mathrm{SS}_n)`) in terms of binary representations and proves
that `|\mathbf{E}(J(\mathrm{SS}_n))|` equals OEIS A061279 (`oeisA061279 (n - 1)` for `1 ≤ n`),
together with explicit verification of the 16-element Hasse diagram of `J(\mathrm{SS}_4)`, from
Sections 1 and 4 of Yunseo Choi and Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the
Shifted Staircase Lattices"* (`arXiv:2406.10927v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».isEetaWin_shiftedStaircase_iff_isGoodBinary`,
  `Papers.«arxiv-2406.10927».isEetaWin_shiftedStaircase_iff`: for `1 ≤ n`, an order ideal
  `v : LowerSet (ShiftedStaircase n)` with binary representation `s = toBinary v` is an Eeta win
  if and only if `s_{|s|} = 0` and `s_{1:|s|-1}` has no odd-length `1`-block immediately followed
  by an odd-length `0`-block (`IsGoodBinary (binarySubword s 1 (s.length - 1))`).
- `Papers.«arxiv-2406.10927».eetaWinsEquivGoodBinaryWord`,
  `Papers.«arxiv-2406.10927».ncard_eetaWins_shiftedStaircase`: bijection between
  `eetaWins (LowerSet (ShiftedStaircase n))` and length-`(n - 1)` good binary words, proving
  `(eetaWins (LowerSet (ShiftedStaircase n))).ncard = oeisA061279 (n - 1)` for `1 ≤ n`.
- `Papers.«arxiv-2406.10927».isEetaWin_shiftedStaircase_zero`,
  `Papers.«arxiv-2406.10927».ncard_eetaWins_shiftedStaircase_zero`: degenerate `n = 0` base case.
- `Papers.«arxiv-2406.10927».mem_eetaWins_shiftedStaircase_four_iff`,
  `Papers.«arxiv-2406.10927».mem_atnissWins_shiftedStaircase_four_iff`,
  `Papers.«arxiv-2406.10927».ncard_eetaWins_shiftedStaircase_four`,
  `Papers.«arxiv-2406.10927».ncard_atnissWins_shiftedStaircase_four`: complete verification of the
  6 Eeta wins and 10 Atniss wins in `J(\mathrm{SS}_4)`.

## Source correspondence

- `bjourdoc.tex`, Section 1 (`\label{main2}`, lines 133–139;
  `\label{corollary2}`, lines 143–145) and Section 4 (`\label{J(ss4)}`, lines 304–348; proof of
  `\label{main2}` and `\label{corollary2}`, lines 385–395).

## Formalization notes

See `Papers.«arxiv-2406.10927».GoodBinaryMoves` for the `H(t_{1:|s|-1})` value note on line 390 of
`bjourdoc.tex` (`badIndex_counterexample_eight`).
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-! ### Degenerate `n = 0` base case -/

private lemma lowerSet_shiftedStaircase_zero_eq_bot (v : LowerSet (ShiftedStaircase 0)) :
    v = ⊥ := by
  ext p
  exact isEmptyElim p

/-- Every element of `LowerSet (ShiftedStaircase 0)` equals `⊥` and is therefore an Eeta win. -/
@[simp]
theorem isEetaWin_shiftedStaircase_zero (v : LowerSet (ShiftedStaircase 0)) : IsEetaWin v := by
  rw [lowerSet_shiftedStaircase_zero_eq_bot v]
  exact isEetaWin_bot

/-- `LowerSet (ShiftedStaircase 0)` has exactly `1` Eeta win (`⊥`). -/
@[simp]
theorem ncard_eetaWins_shiftedStaircase_zero :
    (eetaWins (LowerSet (ShiftedStaircase 0))).ncard = 1 := by
  have heq : eetaWins (LowerSet (ShiftedStaircase 0)) = {⊥} := by
    ext v
    simp [lowerSet_shiftedStaircase_zero_eq_bot v]
  rw [heq, Set.ncard_singleton]

/-! ### Characterization of Eeta wins in `J(\mathrm{SS}_n)` for `1 ≤ n` -/

private lemma isGoodBinary_replicate_false : ∀ m : ℕ, IsGoodBinary (List.replicate m false)
  | 0 => isGoodBinary_nil
  | m + 1 => isGoodBinary_cons_false_iff.mpr (isGoodBinary_replicate_false m)

private lemma dropLast_append_last_of_pos {s : List Bool} (hs : 1 ≤ s.length) :
    ∃ b : Bool, s = s.dropLast ++ [b] ∧ s[s.length - 1]? = some b := by
  have hne : s ≠ [] := List.ne_nil_of_length_pos hs
  refine ⟨s.getLast hne, (List.dropLast_append_getLast hne).symm, ?_⟩
  rw [List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem]

private lemma binaryMove_append_true_singleton_last (s' : List Bool) :
    s'.length + 1 ∈ descentSet (s' ++ [true]) ∧
      binaryMove (s' ++ [true]) {s'.length + 1} = s' ++ [false] := by
  simpa using binaryMove_append_true_insert (u := s') (A := ∅) (Finset.empty_subset _)
    (Finset.notMem_empty _)

private lemma length_succ_notMem_descentSet_concat_false (s' : List Bool) :
    s'.length + 1 ∉ descentSet (s' ++ [false]) := fun h ↦ by
  have ht := getElem?_true_of_mem_descentSet h
  simp at ht

/-- Characterization of Eeta wins on `LowerSet (ShiftedStaircase n)` (`1 ≤ n`) in terms of
`IsGoodBinary`: `v` is an Eeta win if and only if the last bit of `s = toBinary v` is `false` (`0`)
and the prefix `s_{1:|s|-1}` (`binarySubword s 1 (s.length - 1)`) is good. -/
theorem isEetaWin_shiftedStaircase_iff_isGoodBinary {n : ℕ} (hn : 1 ≤ n)
    (v : LowerSet (ShiftedStaircase n)) :
    IsEetaWin v ↔
      (toBinary v)[(toBinary v).length - 1]? = some false ∧
        IsGoodBinary (binarySubword (toBinary v) 1 ((toBinary v).length - 1)) := by
  suffices h : ∀ r : ℕ, ∀ w : LowerSet (ShiftedStaircase n), grade ℕ w = r →
      (IsEetaWin w ↔
        (toBinary w)[(toBinary w).length - 1]? = some false ∧
          IsGoodBinary (binarySubword (toBinary w) 1 ((toBinary w).length - 1))) from
    h (grade ℕ v) v rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro w hgr
    rcases eq_or_ne r 0 with rfl | hr_pos
    · have hw_empty : (w : Set (ShiftedStaircase n)) = ∅ :=
        (Set.ncard_eq_zero (s := (w : Set (ShiftedStaircase n))) (Set.toFinite _)).mp
          (grade_lowerSet_shiftedStaircase w ▸ hgr)
      have hw_bot : w = ⊥ := SetLike.ext' hw_empty
      subst hw_bot
      simp only [isEetaWin_bot, true_iff]
      rw [binarySubword_one_pred_length, toBinary_bot]
      simp only [List.length_replicate]
      refine ⟨?_, ?_⟩
      · rw [List.getElem?_replicate]
        simp [show n - 1 < n by omega]
      · have hdl : (List.replicate n false).dropLast = List.replicate (n - 1) false := by
          rw [List.dropLast_eq_take, List.length_replicate, List.take_replicate,
            min_eq_left (by omega)]
        rw [hdl]
        exact isGoodBinary_replicate_false (n - 1)
    · have hlen_w : (toBinary w).length = n := length_toBinary w
      obtain ⟨b, hs_eq, hlast⟩ := dropLast_append_last_of_pos (hlen_w ▸ hn)
      set s' := (toBinary w).dropLast
      have hs'_len : s'.length = n - 1 := by simp [s', hlen_w]
      have hsub_w : binarySubword (toBinary w) 1 ((toBinary w).length - 1) = s' :=
        binarySubword_one_pred_length (toBinary w)
      by_cases hgood : IsGoodBinary s'
      · cases b
        · rw [hlast, hsub_w]
          simp only [hgood, and_self, iff_true]
          rw [isEetaWin_iff_forall_not_isEetaWin]
          intro u hu
          have hlt : u < w := lt_of_mem_ungarMoves_of_ne hu.1 hu.2
          have hu_gr : grade ℕ u < r := hgr ▸ grade_strictMono hlt
          rw [ih (grade ℕ u) hu_gr u rfl]
          obtain ⟨T, hT, hTne, htu⟩ := mem_ungarMoves_sdiff_singleton_shiftedStaircase_iff.mp hu
          rw [hs_eq] at hT htu
          by_cases hmem_last : s'.length ∈ T
          · intro ⟨hu_last, _⟩
            have h1_le : 1 ≤ s'.length := (mem_descentSet_iff.mp (hT hmem_last)).1.1
            have hnot_succ : s'.length + 1 ∉ T := fun hm ↦
              length_succ_notMem_descentSet_concat_false s' (hT hm)
            have hget := getElem?_binaryMove (s' ++ [false]) T
              (idx := s'.length) (by simp)
            have hlen_u : (toBinary u).length - 1 = s'.length := by
              rw [length_toBinary, hs'_len]
            rw [hlen_u, htu, hget] at hu_last
            simp [hnot_succ, h1_le, hmem_last] at hu_last
          · intro ⟨_, hu_good⟩
            have hlen_bm : (binaryMove (s' ++ [false]) T).length - 1 = s'.length := by simp
            rw [htu, hlen_bm] at hu_good
            exact not_isGoodBinary_dropLast_binaryMove hgood hT hTne hmem_last hu_good
        · rw [hlast, hsub_w]
          simp only [Option.some.injEq, Bool.true_eq_false, false_and, iff_false,
            ← isAtnissWin_iff_not_isEetaWin]
          obtain ⟨hmem_ds, hbm⟩ := binaryMove_append_true_singleton_last s'
          let u : LowerSet (ShiftedStaircase n) :=
            fromBinary ⟨s' ++ [false], by simp [hs'_len]; omega⟩
          have htu : toBinary u = s' ++ [false] := toBinary_fromBinary _
          have hcov : u ⋖ w := by
            rw [covBy_shiftedStaircase_iff]
            exact ⟨s'.length + 1, hs_eq.symm ▸ hmem_ds, by rw [htu, hs_eq, hbm]⟩
          have hu_gr : grade ℕ u < r := hgr ▸ grade_strictMono hcov.lt
          have heeta_u : IsEetaWin u := by
            rw [ih (grade ℕ u) hu_gr u rfl, binarySubword_one_pred_length, htu]
            refine ⟨by simp, ?_⟩
            simpa [List.dropLast_concat] using hgood
          exact isAtnissWin_of_covBy_isEetaWin hcov heeta_u
      · rw [hsub_w]
        simp only [hgood, and_false, iff_false, ← isAtnissWin_iff_not_isEetaWin]
        let I := goodifySet s'
        have hI_sub : I ⊆ descentSet s' := goodifySet_subset_descentSet s'
        have hI_len : s'.length ∉ I := length_notMem_goodifySet s'
        have hI_good : IsGoodBinary (binaryMove s' I) := isGoodBinary_binaryMove_goodifySet s'
        let A : Finset ℕ := if b then insert (s'.length + 1) I else I
        have hA_props : A ⊆ descentSet (toBinary w) ∧ A.Nonempty ∧
            binaryMove (toBinary w) A = binaryMove s' I ++ [false] := by
          rw [hs_eq]
          cases b
          · simp only [A, Bool.false_eq_true, ↓reduceIte]
            refine ⟨subset_descentSet_append_of_length_notMem hI_sub hI_len, ?_,
              binaryMove_append_of_length_notMem hI_sub hI_len⟩
            rcases I.eq_empty_or_nonempty with hIemp | hIne
            · rw [hIemp, binaryMove_empty] at hI_good
              exact absurd hI_good hgood
            · exact hIne
          · simp only [A, ↓reduceIte]
            obtain ⟨hsub', hbm'⟩ := binaryMove_append_true_insert hI_sub hI_len
            exact ⟨hsub', Finset.insert_nonempty _ _, hbm'⟩
        let u : LowerSet (ShiftedStaircase n) :=
          fromBinary ⟨binaryMove s' I ++ [false], by simp [hs'_len]; omega⟩
        have htu : toBinary u = binaryMove s' I ++ [false] := toBinary_fromBinary _
        have hu_mem : u ∈ ungarMoves w \ {w} :=
          mem_ungarMoves_sdiff_singleton_shiftedStaircase_iff.mpr
            ⟨A, hA_props.1, hA_props.2.1, htu.trans hA_props.2.2.symm⟩
        have hu_gr : grade ℕ u < r :=
          hgr ▸ grade_strictMono (lt_of_mem_ungarMoves_of_ne hu_mem.1 hu_mem.2)
        have heeta_u : IsEetaWin u := by
          rw [ih (grade ℕ u) hu_gr u rfl, binarySubword_one_pred_length, htu]
          refine ⟨by simp, ?_⟩
          simpa [List.dropLast_concat] using hI_good
        exact isAtnissWin_of_mem_ungarMoves_ne_isEetaWin hu_mem.1 hu_mem.2 heeta_u

/-- Block-form characterization of Eeta wins in `LowerSet (ShiftedStaircase n)` (`1 ≤ n`), matching
the paper's statement verbatim: `v` is an Eeta win if and only if `s_{|s|} = 0` and `s_{1:|s|-1}`
contains no odd-length `1`-block immediately followed by an odd-length `0`-block. -/
theorem isEetaWin_shiftedStaircase_iff {n : ℕ} (hn : 1 ≤ n)
    (v : LowerSet (ShiftedStaircase n)) :
    IsEetaWin v ↔
      (toBinary v)[(toBinary v).length - 1]? = some false ∧
        ∀ p i q : ℕ,
          IsOneBlock (binarySubword (toBinary v) 1 ((toBinary v).length - 1)) p i →
          IsZeroBlock (binarySubword (toBinary v) 1 ((toBinary v).length - 1)) (i + 1) q →
          ¬ (Odd (i + 1 - p) ∧ Odd (q - i)) := by
  rw [isEetaWin_shiftedStaircase_iff_isGoodBinary hn, isGoodBinary_iff_forall_blocks]

/-! ### Enumeration of Eeta wins via OEIS A061279 -/

/-- Bijection between `eetaWins (LowerSet (ShiftedStaircase n))` (`1 ≤ n`) and length-`(n - 1)`
good binary words `{w : BinaryWord (n - 1) | IsGoodBinary w.1}`, sending `v` to `s_{1:n-1}` and
`w` to `fromBinary (w0)`. -/
noncomputable def eetaWinsEquivGoodBinaryWord {n : ℕ} (hn : 1 ≤ n) :
    eetaWins (LowerSet (ShiftedStaircase n)) ≃ {w : BinaryWord (n - 1) | IsGoodBinary w.1} where
  toFun v :=
    have hv := (isEetaWin_shiftedStaircase_iff_isGoodBinary hn v.1).mp v.2
    ⟨⟨binarySubword (toBinary v.1) 1 ((toBinary v.1).length - 1), by
        rw [binarySubword_one_pred_length, List.length_dropLast, length_toBinary]⟩, hv.2⟩
  invFun w :=
    ⟨fromBinary ⟨w.1.1 ++ [false], by simp [w.1.2]; omega⟩, by
      rw [mem_eetaWins_iff, isEetaWin_shiftedStaircase_iff_isGoodBinary hn,
        binarySubword_one_pred_length, toBinary_fromBinary]
      refine ⟨by simp, ?_⟩
      have hw : IsGoodBinary w.1.1 := w.2
      rw [List.dropLast_concat]
      exact hw⟩
  left_inv v := by
    ext1
    have hv := (isEetaWin_shiftedStaircase_iff_isGoodBinary hn v.1).mp v.2
    obtain ⟨b, hs_eq, hlast⟩ := dropLast_append_last_of_pos (length_toBinary v.1 ▸ hn)
    have hb : b = false := Option.some.inj (hlast.symm.trans hv.1)
    subst hb
    apply toBinary_injective
    rw [toBinary_fromBinary]
    dsimp only
    rw [binarySubword_one_pred_length, ← hs_eq]
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    rw [toBinary_fromBinary, binarySubword_one_pred_length, List.dropLast_concat]

/-- For `1 ≤ n`, the number of Eeta wins in `LowerSet (ShiftedStaircase n)`
(`|\mathbf{E}(J(\mathrm{SS}_n))|`) equals `oeisA061279 (n - 1)` (`1, 2, 3, 6, 10, 18, 32, …`). -/
theorem ncard_eetaWins_shiftedStaircase {n : ℕ} (hn : 1 ≤ n) :
    (eetaWins (LowerSet (ShiftedStaircase n))).ncard = oeisA061279 (n - 1) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (eetaWinsEquivGoodBinaryWord hn),
    Nat.card_coe_set_eq, ncard_goodBinaryWord]

/-! ### Complete Hasse-diagram win/loss verification on `J(\mathrm{SS}_4)` -/

/-- Exact list of the `6` binary strings representing Eeta wins in `J(\mathrm{SS}_4)`. -/
def ss4EetaBinaryStrings : List (List Bool) :=
  [[false, false, false, false],
   [false, false, true, false],
   [true, false, false, false],
   [false, true, true, false],
   [true, true, false, false],
   [true, true, true, false]]

/-- Exact list of the `10` binary strings representing Atniss wins in `J(\mathrm{SS}_4)`. -/
def ss4AtnissBinaryStrings : List (List Bool) :=
  [[false, false, false, true],
   [false, true, false, false],
   [false, false, true, true],
   [false, true, false, true],
   [true, false, false, true],
   [true, false, true, false],
   [false, true, true, true],
   [true, false, true, true],
   [true, true, false, true],
   [true, true, true, true]]

private lemma mem_binaryWordsFinset_four_iff_good_dropLast :
    ∀ s ∈ binaryWordsFinset 4,
      ((s[s.length - 1]? = some false ∧ IsGoodBinary (binarySubword s 1 (s.length - 1))) ↔
        s ∈ ss4EetaBinaryStrings) := by
  decide

private lemma mem_binaryWordsFinset_four_iff_not_good_dropLast :
    ∀ s ∈ binaryWordsFinset 4,
      (¬ (s[s.length - 1]? = some false ∧ IsGoodBinary (binarySubword s 1 (s.length - 1))) ↔
        s ∈ ss4AtnissBinaryStrings) := by
  decide

/-- An order ideal `v : LowerSet (ShiftedStaircase 4)` is an Eeta win if and only if `toBinary v`
is one of the `6` blue-shaded strings `0000, 0010, 1000, 0110, 1100, 1110`. -/
theorem mem_eetaWins_shiftedStaircase_four_iff (v : LowerSet (ShiftedStaircase 4)) :
    v ∈ eetaWins (LowerSet (ShiftedStaircase 4)) ↔ toBinary v ∈ ss4EetaBinaryStrings := by
  rw [mem_eetaWins_iff, isEetaWin_shiftedStaircase_iff_isGoodBinary (by decide : 1 ≤ 4)]
  exact mem_binaryWordsFinset_four_iff_good_dropLast (toBinary v)
    (mem_binaryWordsFinset_iff.mpr (length_toBinary v))

/-- An order ideal `v : LowerSet (ShiftedStaircase 4)` is an Atniss win if and only if `toBinary v`
is one of the `10` red unshaded strings
`0001, 0100, 0011, 0101, 1001, 1010, 0111, 1011, 1101, 1111`. -/
theorem mem_atnissWins_shiftedStaircase_four_iff (v : LowerSet (ShiftedStaircase 4)) :
    v ∈ atnissWins (LowerSet (ShiftedStaircase 4)) ↔ toBinary v ∈ ss4AtnissBinaryStrings := by
  rw [mem_atnissWins_iff, isAtnissWin_iff_not_isEetaWin,
    isEetaWin_shiftedStaircase_iff_isGoodBinary (by decide : 1 ≤ 4)]
  exact mem_binaryWordsFinset_four_iff_not_good_dropLast (toBinary v)
    (mem_binaryWordsFinset_iff.mpr (length_toBinary v))

/-- `J(\mathrm{SS}_4)` has `6` Eeta wins. -/
theorem ncard_eetaWins_shiftedStaircase_four :
    (eetaWins (LowerSet (ShiftedStaircase 4))).ncard = 6 := by
  rw [ncard_eetaWins_shiftedStaircase (by decide : 1 ≤ 4)]
  decide

/-- `J(\mathrm{SS}_4)` has `10` Atniss wins (`16 - 6 = 10`). -/
theorem ncard_atnissWins_shiftedStaircase_four :
    (atnissWins (LowerSet (ShiftedStaircase 4))).ncard = 10 := by
  have hcompl : atnissWins (LowerSet (ShiftedStaircase 4)) =
      (eetaWins (LowerSet (ShiftedStaircase 4)))ᶜ := by
    ext v
    simp [isAtnissWin_iff_not_isEetaWin]
  have hcard : Nat.card (LowerSet (ShiftedStaircase 4)) = 16 := by
    rw [Nat.card_congr (orderIdealEquivBinary 4)]
    let F := binaryWordsFinset 4
    let e : BinaryWord 4 ≃ {s : List Bool // s ∈ (F : Set (List Bool))} :=
      { toFun := fun w ↦ ⟨w.1, Finset.mem_coe.mpr (mem_binaryWordsFinset_iff.mpr w.2)⟩
        invFun := fun s ↦ ⟨s.1, mem_binaryWordsFinset_iff.mp (Finset.mem_coe.mp s.2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hadd := Set.ncard_add_ncard_compl (eetaWins (LowerSet (ShiftedStaircase 4)))
  rw [ncard_eetaWins_shiftedStaircase_four, hcard] at hadd
  rw [hcompl]
  omega

end Papers.arxiv_2406_10927
