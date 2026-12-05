module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import Papers.arxiv_2409_14559.CoverArrayStruct
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Sublinear-Space Data Structure for the Cover Array (Section 4.2 of `arXiv:2409.14559`)

This module formalizes the `O(1)`-time Word RAM query program `coverArrayQueryProg` on the
sublinear-space layout `coverArrayDSWords` from `Papers.arxiv_2409_14559.CoverArrayStruct`,
proving **Theorem `\label{thm:online}`** (`main.tex:145-147, 391-416`) unconditionally on the
standard Word RAM model (`Cslib.WordRAM.Program .standard r`, width-blind `¬prog.ReadsWidth`,
under standard Lean axioms).

## Main definitions

* `Papers.arxiv_2409_14559.CoverQueryInput`: 8-word runtime header (`ℓ` plus static layout).
* `Papers.arxiv_2409_14559.coverArrayQueryProg`: `O(1)` Word RAM query program in `Memory.Prog ℕ`.
* `Papers.arxiv_2409_14559.mkCoverQueryInput`: header extractor matching `ℓ :: coverArrayDSWords`.

## Main results

* `Papers.arxiv_2409_14559.realizes_coverArrayQuery`: `Realizes .exact` certificate.
* `Papers.arxiv_2409_14559.memoryCost_coverArrayQuery_le`: at most `8` memory ops per query.
* `Papers.arxiv_2409_14559.coverArrayQueryProg_correct`: admissibility and functional correctness.
* `Papers.arxiv_2409_14559.cover_array_sublinear_ds`: **Theorem `\label{thm:online}`**.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Word RAM Query Program (`main.tex:414-416`) -/

/-- 8-word runtime header for `coverArrayQueryProg` (`ℓ` followed by the 7-word static header). -/
@[ext]
structure CoverQueryInput where
  /-- Query prefix length `ℓ ∈ [1 .. n]`. -/
  ℓ : ℕ
  /-- Text length `n`. -/
  n : ℕ
  /-- Layout mode (`0` = direct array, `1` = sublinear bit-packed + block tables). -/
  mode : ℕ
  /-- Cut-off parameter `cCut` (`2 * cCut` is the direct-code threshold in mode 1). -/
  cCut : ℕ
  /-- Bit width `codeBits` of entries in the packed `code` array (mode 1). -/
  codeBits : ℕ
  /-- Machine word width `w` used for bit-packing. -/
  w : ℕ
  /-- Word address of the `code` array (or direct `Cov_T` array in mode 0). -/
  offCode : ℕ
  /-- Word address of the metadata table `(p_i, b_i, offOcc_i)` (mode 1). -/
  offMeta : ℕ
deriving Repr, DecidableEq

/-- Tuple equivalence for `CoverQueryInput` used by `WordEncoding.ofEquiv`. -/
@[expose] def CoverQueryInput.equiv :
    CoverQueryInput ≃ (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) where
  toFun d := (((((((d.ℓ, d.n), d.mode), d.cCut), d.codeBits), d.w), d.offCode), d.offMeta)
  invFun := fun (((((((ℓ, n), mode), cCut), codeBits), w), offCode), offMeta) ↦
    ⟨ℓ, n, mode, cCut, codeBits, w, offCode, offMeta⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding CoverQueryInput := .ofEquiv CoverQueryInput.equiv

/-- Pure `O(1)` selector choosing the rightmost valid occurrence (`1 ≤ v ≤ hi1`) among three
consecutive block entries `(v0, v1, v2)`, or `0` if none is valid. -/
@[expose] def bestBlockHitProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let ((v0, v1), (v2, hi1)) := d
  let hit0 := if 0 < v0 then if v0 ≤ hi1 then v0 else 0 else 0
  let hit1 := if 0 < v1 then if v1 ≤ hi1 then v1 else 0 else 0
  let hit2 := if 0 < v2 then if v2 ≤ hi1 then v2 else 0 else 0
  pure (if 0 < hit0 then hit0 else if 0 < hit1 then hit1 else hit2)

private theorem clientState_bestBlockHitProg (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (bestBlockHitProg d) = s := rfl

private theorem memoryCost_bestBlockHitProg (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (bestBlockHitProg d) s = 0 := rfl

private theorem clientResult_bestBlockHitProg_le (v0 v1 v2 hi1 : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (bestBlockHitProg ((v0, v1), (v2, hi1))) ≤ hi1 := by
  unfold bestBlockHitProg; dsimp only
  change (if 0 < _ then _ else _) ≤ hi1
  split_ifs <;> omega

private theorem realizes_bestBlockHitProg :
    Realizes .exact bestBlockHitProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w _ _ ↦ 1 ≤ w)
      (fun _ _ ↦ 0) := by
  unfold bestBlockHitProg
  realize

/-- `O(1)` Word RAM query program for `Cov_T[ℓ]` (`main.tex:414-416`). Inspects at most three
consecutive blocks (`m`, `m - 1`, `m - 2`) unconditionally so memory cost is at most `8`. -/
@[expose] def coverArrayQueryProg (d : CoverQueryInput) : Memory.Prog ℕ := do
  if d.mode = 0 then
    Memory.read (d.offCode + (d.ℓ - 1))
  else do
    let code ← readPackedGenProg (((0, d.offCode), (d.codeBits, d.w)), d.ℓ - 1)
    if code = 0 then
      pure d.ℓ
    else if code < 2 * d.cCut then
      pure code
    else do
      let idx := code - 2 * d.cCut
      let metaPos := d.offMeta + 3 * idx
      let pi ← Memory.read metaPos
      let bi ← Memory.read (metaPos + 1)
      let offOcc ← Memory.read (metaPos + 2)
      let hi := d.ℓ - pi
      let m := hi / bi
      let v0 ← Memory.read (offOcc + m)
      let m1 := if 0 < m then m - 1 else 0
      let v1 ← Memory.read (offOcc + m1)
      let m2 := if 1 < m then m - 2 else 0
      let v2 ← Memory.read (offOcc + m2)
      let best ← bestBlockHitProg ((v0, v1), (v2, hi + 1))
      if 0 < best then pure (d.ℓ + 1 - best) else pure d.ℓ

/-- Uniform safety predicate for `coverArrayQueryProg`. -/
@[expose] def CoverQuerySafe (w : ℕ) (d : CoverQueryInput) (s : Memory.State) : Prop :=
  2 ≤ w ∧ 1 ≤ d.ℓ ∧ d.ℓ ≤ d.n ∧ Fits w (d.ℓ + 1) ∧
  if d.mode = 0 then
    Fits w (d.offCode + d.n)
  else
    w = d.w ∧ d.codeBits ≤ w ∧
    Fits w (d.offCode + packedWords d.n d.codeBits w) ∧
    Fits w (2 * d.cCut) ∧
    let code := readPacked d.offCode d.codeBits w s.mem (d.ℓ - 1)
    code ≠ 0 → 2 * d.cCut ≤ code →
      let idx := code - 2 * d.cCut
      let metaPos := d.offMeta + 3 * idx
      let pi := s.mem metaPos
      let bi := s.mem (metaPos + 1)
      let offOcc := s.mem (metaPos + 2)
      Fits w (metaPos + 2) ∧ pi ≤ d.ℓ ∧ 0 < bi ∧
      Fits w (offOcc + (d.ℓ - pi) / bi)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `coverArrayQueryProg` with zero
extra loop work (`O(1)` Word RAM query time). -/
theorem realizes_coverArrayQuery :
    Realizes .exact coverArrayQueryProg
      (WordEncoding.encode (α := CoverQueryInput))
      (WordEncoding.encode (α := ℕ))
      CoverQuerySafe
      (fun _ _ ↦ 0) := by
  unfold coverArrayQueryProg
  realize [realizes_readPackedGen, realizes_bestBlockHitProg]
  all_goals
    rcases h with ⟨hw2, hℓ1, hℓn, hfitℓ, hbody⟩
    have h4 : 4 ≤ 2 ^ w := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw2
    first
      | exact Nat.one_lt_two_pow (by omega)
      | exact (show Fits w _ by unfold Fits; omega)
      | exact hfitℓ.of_le (by omega)
      | omega
      | (
        have hmode0 : d.mode = 0 := by assumption
        simp only [hmode0, ↓reduceIte] at hbody
        exact hbody.of_le (by omega))
      | (
        have hmode1 : d.mode ≠ 0 := by assumption
        simp only [hmode1, ↓reduceIte] at hbody
        rcases hbody with ⟨rfl, hcb, hpack, h2c, hrest⟩
        first
          | exact ⟨d.n, rfl, by omega, hcb, by omega, by simpa only [Nat.zero_add] using hpack⟩
          | exact h2c
          | (
            have hcode_ne : readPacked d.offCode d.codeBits d.w s.mem (d.ℓ - 1) ≠ 0 := by
              have h0 : (Memory.spec 0).clientResult s
                  (readPackedGenProg (((0, d.offCode), (d.codeBits, d.w)), d.ℓ - 1)) ≠ 0 := by
                assumption
              simpa only [readPackedGenProg, clientResult_readPackedProg, Nat.zero_add] using h0
            have hcode_ge : 2 * d.cCut ≤ readPacked d.offCode d.codeBits d.w s.mem (d.ℓ - 1) := by
              have h1 : ¬ (Memory.spec 0).clientResult s
                  (readPackedGenProg (((0, d.offCode), (d.codeBits, d.w)), d.ℓ - 1)) <
                  2 * d.cCut := by
                assumption
              simp only [readPackedGenProg, clientResult_readPackedProg, Nat.zero_add] at h1
              omega
            obtain ⟨hmp, hpi, hbi, hoff⟩ := hrest hcode_ne hcode_ge
            unfold readPackedGenProg
            dsimp only
            rw [clientResult_readPackedProg, Nat.zero_add]
            try rw [clientState_readPackedProg]
            first
              | exact hpi
              | exact hoff
              | exact hmp
              | omega
              | exact hmp.of_le (by omega)
              | exact hoff.of_le (Nat.add_le_add_left (Nat.sub_le _ _) _)
              | exact (clientResult_bestBlockHitProg_le _ _ _ _ s).trans (by omega)))

/-- `coverArrayQueryProg` performs at most `8` memory operations. -/
theorem memoryCost_coverArrayQuery_le (d : CoverQueryInput) (s : Memory.State) :
    memoryCost (coverArrayQueryProg d) s ≤ 8 := by
  unfold coverArrayQueryProg readPackedGenProg
  dsimp only
  split_ifs
  · simp [memoryCost_read]
  · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readPackedProg,
      clientState_readPackedProg]
    split_ifs
    · simp [memoryCost_pure]
    · simp [memoryCost_pure]
    · simp only [memoryCost_bind, memoryCost_read,
        memoryCost_bestBlockHitProg, memoryCost_ite, memoryCost_pure]
      split_ifs <;> omega

/-- Extract the runtime `CoverQueryInput` corresponding to `ℓ :: coverArrayDSWords T σ w`. -/
@[expose] def mkCoverQueryInput (T : List ℕ) (σ w ℓ : ℕ) : CoverQueryInput :=
  let n := T.length
  let cCut := dsCutOff n σ
  if n < 64 ∨ cCut < 2 then
    ⟨ℓ, n, 0, 0, 0, w, 9, 9 + n⟩
  else
    let big := largeSquareHalves T cCut
    let codeBits := max 1 (Nat.clog 2 (2 * cCut + big.length + 1))
    ⟨ℓ, n, 1, cCut, codeBits, w, 9, 9 + packedWords n codeBits w⟩

/-! ## Correctness of `coverArrayQueryProg` on `ℓ :: coverArrayDSWords T σ w` -/

private theorem getD_eq_getElem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 = L[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Functional correctness and admissibility of `coverArrayQueryProg` on
`ℓ :: coverArrayDSWords T σ w`. -/
theorem coverArrayQueryProg_correct {T : List ℕ} {σ w ℓ : ℕ}
    (hT : 1 ≤ T.length) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ T.length)
    (hw : Nat.log 2 T.length + 6 ≤ w) :
    let words := ℓ :: coverArrayDSWords T σ w
    let d := mkCoverQueryInput T σ w ℓ
    let s := Memory.State.init words
    (∀ j : Fin 8, words.getD j.val 0 = WordEncoding.encode d j) ∧
    8 ≤ words.length ∧
    Fits w (words.length + 1) ∧
    InputFits w words ∧
    CoverQuerySafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (coverArrayQueryProg d)) ∧
    (Memory.spec w).clientResult s (coverArrayQueryProg d) = coverArray T ℓ := by
  have hw_log : Nat.log 2 T.length ≤ w := by omega
  have hw_pos : 1 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have h2pow_n : 32 * T.length < 2 ^ w := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T.length
    have hpow : 2 ^ (Nat.log 2 T.length + 6) = 32 * 2 ^ (Nat.log 2 T.length + 1) := by
      rw [show Nat.log 2 T.length + 6 = (Nat.log 2 T.length + 1) + 5 by omega, Nat.pow_add]; ring
    have hle : 2 ^ (Nat.log 2 T.length + 6) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  have hds_le := (coverArrayDSWords_length_le (T := T) (σ := σ) (w := w) hT hw_log hw_pos).2
  have h2pow64 : 64 ≤ 2 ^ w := by
    calc 64 = 2 ^ 6 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hfit_n : Fits w (T.length + 1) := by unfold Fits; omega
  have hfit_ds : Fits w ((coverArrayDSWords T σ w).length + 3) := by unfold Fits; omega
  have hfit_words : Fits w ((ℓ :: coverArrayDSWords T σ w).length + 1) := by
    simp only [List.length_cons]; exact hfit_ds.of_le (by omega)
  have hin : InputFits w (ℓ :: coverArrayDSWords T σ w) := by
    refine ⟨hfit_words.of_le (by omega), fun a ha ↦ ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha_ds
    · exact hfit_n.of_le (by omega)
    · exact coverArrayDSWords_mem_lt hw_pos hfit_n hfit_ds a ha_ds
  have hinit_mem : ∀ (L : List ℕ) (a : ℕ),
      (Memory.State.init L).mem (a + 1) = L.getD a 0 := fun _ _ ↦ rfl
  set n := T.length with hn_def
  set cCut := dsCutOff n σ with hcCut_def
  by_cases hmode : T.length < 64 ∨ dsCutOff T.length σ < 2
  · have hds_eq : coverArrayDSWords T σ w =
        [n, 0, 0, 0, w, 9, 9 + n] ++ (List.range n).map fun i ↦ coverArray T (i + 1) :=
      coverArrayDSWords_mode0 hmode
    have hd_eq : mkCoverQueryInput T σ w ℓ = ⟨ℓ, n, 0, 0, 0, w, 9, 9 + n⟩ := by
      unfold mkCoverQueryInput; dsimp only; simp only [hmode, ↓reduceIte]; rfl
    have hwords_len : (ℓ :: coverArrayDSWords T σ w).length = 8 + n := by
      rw [List.length_cons, hds_eq]; simp; omega
    have hmem_at : ∀ i (hi : i < n),
        (Memory.State.init (ℓ :: coverArrayDSWords T σ w)).mem (9 + i) = coverArray T (i + 1) := by
      intro i hi
      rw [show 9 + i = (8 + i) + 1 by omega, hinit_mem, hds_eq]
      have hlt : 8 + i < (ℓ :: ([n, 0, 0, 0, w, 9, 9 + n] ++
          (List.range n).map fun j ↦ coverArray T (j + 1))).length := by simp; omega
      rw [getD_eq_getElem_of_lt hlt]
      have heq_list : ℓ :: ([n, 0, 0, 0, w, 9, 9 + n] ++
          (List.range n).map fun j ↦ coverArray T (j + 1)) =
          [ℓ, n, 0, 0, 0, w, 9, 9 + n] ++ (List.range n).map fun j ↦ coverArray T (j + 1) := rfl
      simp only [heq_list]
      rw [List.getElem_append_right (by simp)]
      simp
    refine ⟨?_, by omega, hfit_words, hin, ?_, ?_, ?_⟩
    · intro j
      rw [hd_eq, hds_eq]
      fin_cases j <;> rfl
    · rw [hd_eq]
      refine ⟨hw2, hℓ1, hℓn, hfit_n.of_le (by dsimp only; omega), ?_⟩
      simp only [↓reduceIte]
      have hds_len : (coverArrayDSWords T σ w).length = 7 + n := by rw [hds_eq]; simp; omega
      exact hfit_ds.of_le (by rw [hds_len]; omega)
    · rw [hd_eq]
      unfold coverArrayQueryProg
      dsimp only
      simp only [↓reduceIte]
      valid_prog
      change 9 + (ℓ - 1) < (ℓ :: coverArrayDSWords T σ w).length + 1
      rw [hwords_len]; omega
    · rw [hd_eq]
      unfold coverArrayQueryProg
      dsimp only
      simp only [↓reduceIte, clientResult_read]
      have h := hmem_at (ℓ - 1) (by omega)
      rwa [show ℓ - 1 + 1 = ℓ by omega] at h
  · have hnot : ¬ (T.length < 64 ∨ dsCutOff T.length σ < 2) := hmode
    push Not at hmode
    obtain ⟨hn64, hcCut2⟩ := hmode
    set big := largeSquareHalves T cCut
    set codeBits := max 1 (Nat.clog 2 (2 * cCut + big.length + 1))
    set codes := (List.range n).map fun i ↦ coverCodeVal T cCut big (i + 1)
    set packedCodes := packListWords codeBits w codes
    set offCode := 9
    set offMeta := offCode + packedCodes.length
    set baseOcc := offMeta + 3 * big.length
    set mo := buildMetaAndOcc T big baseOcc
    have hpk_len : packedCodes.length = packedWords n codeBits w := by
      simp [packedCodes, codes]
    have hds_eq : coverArrayDSWords T σ w =
        [n, 1, cCut, codeBits, w, offCode, offMeta] ++ packedCodes ++ mo.1 ++ mo.2 := by
      simpa only [n, cCut, big, codeBits, codes, packedCodes, offCode, offMeta, baseOcc, mo] using
        coverArrayDSWords_mode1 (w := w) hnot
    have hd_eq : mkCoverQueryInput T σ w ℓ = ⟨ℓ, n, 1, cCut, codeBits, w, offCode, offMeta⟩ := by
      unfold mkCoverQueryInput; dsimp only
      simp only [hnot, ↓reduceIte]
      change CoverQueryInput.mk ℓ n 1 cCut codeBits w 9 (9 + packedWords n codeBits w) =
        CoverQueryInput.mk ℓ n 1 cCut codeBits w 9 (9 + packedCodes.length)
      rw [hpk_len]
    have hmo1_len : mo.1.length = 3 * big.length := length_buildMetaAndOcc_go_fst T big baseOcc
    have hspec_mo := buildMetaAndOcc_go_spec T big baseOcc
    have hwords_len : (ℓ :: coverArrayDSWords T σ w).length + 1 = baseOcc + mo.2.length := by
      rw [List.length_cons, hds_eq]
      simp only [List.length_append, List.length_cons, List.length_nil, hmo1_len]
      omega
    have hcb_w : codeBits ≤ w := by
      have hbig_len : big.length ≤ 2 * Nat.log 2 n + 2 :=
        (List.length_filter_le _ _).trans (primSquarePrefixHalves_length_le T)
      have hcCut_le : cCut ≤ Nat.log 2 n / 2 := by
        have hb1 : 1 ≤ charBits σ := charBits_pos σ
        exact Nat.div_le_div_left (by omega : 2 ≤ 2 * charBits σ) (by omega)
      have harg : 2 * cCut + big.length + 1 ≤ 2 ^ w := by
        have h1 : 2 * cCut + big.length + 1 ≤ 3 * Nat.log 2 n + 3 := by omega
        have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
        omega
      have hclog := Nat.clog_le_of_le_pow (b := 2) harg
      simp only [codeBits]; omega
    have hcode_lt : ∀ v ∈ codes, v < 2 ^ codeBits := by
      intro v hv
      simp only [codes, List.mem_map, List.mem_range] at hv
      obtain ⟨i, _, rfl⟩ := hv
      have hpow : 2 * cCut + big.length + 1 ≤ 2 ^ codeBits := by
        calc 2 * cCut + big.length + 1
            ≤ 2 ^ Nat.clog 2 (2 * cCut + big.length + 1) :=
              Nat.le_pow_clog (by decide : 1 < 2) _
          _ ≤ 2 ^ codeBits := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      exact (coverCodeVal_lt T cCut big (i + 1)).trans_le hpow
    set words := ℓ :: coverArrayDSWords T σ w with hwords_def
    set s := Memory.State.init words with hs_def
    have hwords_split : words =
        [ℓ, n, 1, cCut, codeBits, w, offCode, offMeta] ++ packedCodes ++ mo.1 ++ mo.2 := by
      rw [hwords_def, hds_eq]; rfl
    have hread_code : readPacked offCode codeBits w s.mem (ℓ - 1) =
        coverCodeVal T cCut big ℓ := by
      have hagree : ∀ r (hr : r < packedWords n codeBits w),
          s.mem (offCode + r) = packedCodes[r]'(by rw [hpk_len]; exact hr) := by
        intro r hr
        rw [show offCode + r = (8 + r) + 1 by omega, hs_def, hinit_mem, hwords_split]
        have hlt : 8 + r < ([ℓ, n, 1, cCut, codeBits, w, offCode, offMeta] ++
            packedCodes ++ mo.1 ++ mo.2).length := by
          simp [hpk_len]; omega
        rw [getD_eq_getElem_of_lt hlt,
            List.getElem_append_left (by simp [hpk_len]; omega),
            List.getElem_append_left (by simp [hpk_len]; omega),
            List.getElem_append_right (by simp)]
        simp
      have hread_pack := readPacked_packArrayMem (base := 0) (k := codeBits) (w := w)
        hw_pos hcode_lt (j := ℓ - 1) (by simp [codes]; omega)
      have htr : readPacked offCode codeBits w s.mem (ℓ - 1) =
          readPacked 0 codeBits w (packArrayMem 0 codeBits w codes) (ℓ - 1) := by
        unfold readPacked readBitSlice
        have hwo := wordOffset_add_one_lt_packedWords (N := n) (k := codeBits) hw_pos
          (show ℓ - 1 < n by omega)
        have h0 : s.mem (offCode + wordOffset codeBits w (ℓ - 1)) =
            packArrayMem 0 codeBits w codes (0 + wordOffset codeBits w (ℓ - 1)) := by
          rw [hagree _ (by omega), getElem_packListWords, Nat.zero_add]
        have h1 : s.mem (offCode + wordOffset codeBits w (ℓ - 1) + 1) =
            packArrayMem 0 codeBits w codes (0 + wordOffset codeBits w (ℓ - 1) + 1) := by
          rw [show offCode + wordOffset codeBits w (ℓ - 1) + 1 =
                offCode + (wordOffset codeBits w (ℓ - 1) + 1) by omega,
              hagree _ hwo, getElem_packListWords, Nat.zero_add]
        rw [h0, h1]
      rw [htr, hread_pack]
      simp [codes, show ℓ - 1 + 1 = ℓ by omega]
    have hread_meta : ∀ r (hr : r < mo.1.length), s.mem (offMeta + r) = mo.1[r]'hr := by
      intro r hr
      rw [show offMeta + r = (8 + packedCodes.length + r) + 1 by omega,
        hs_def, hinit_mem, hwords_split]
      have hlt : 8 + packedCodes.length + r < ([ℓ, n, 1, cCut, codeBits, w, offCode, offMeta] ++
          packedCodes ++ mo.1 ++ mo.2).length := by
        simp; omega
      rw [getD_eq_getElem_of_lt hlt,
          List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
      have hi_eq : 8 + packedCodes.length + r -
          ([ℓ, n, 1, cCut, codeBits, w, offCode, offMeta] ++ packedCodes).length = r := by
        simp; omega
      simp only [hi_eq]
    have hread_occ : ∀ r (hr : r < mo.2.length), s.mem (baseOcc + r) = mo.2[r]'hr := by
      intro r hr
      rw [show baseOcc + r = (8 + packedCodes.length + 3 * big.length + r) + 1 by omega,
        hs_def, hinit_mem, hwords_split]
      have hlt : 8 + packedCodes.length + 3 * big.length + r <
          ([ℓ, n, 1, cCut, codeBits, w, offCode, offMeta] ++
            packedCodes ++ mo.1 ++ mo.2).length := by
        simp [hmo1_len]; omega
      rw [getD_eq_getElem_of_lt hlt,
          List.getElem_append_right (by simp [hmo1_len]; omega)]
      have hi_eq : 8 + packedCodes.length + 3 * big.length + r -
          ([ℓ, n, 1, cCut, codeBits, w, offCode, offMeta] ++ packedCodes ++ mo.1).length = r := by
        simp [hmo1_len]; omega
      simp only [hi_eq]
    have hanchor : coverCodeVal T cCut big ℓ ≠ 0 → 2 * cCut ≤ coverCodeVal T cCut big ℓ →
        let idx := coverCodeVal T cCut big ℓ - 2 * cCut
        ∃ hidx : idx < big.length,
          let j := big[idx]'hidx
          let p := shortestAperiodicLen T j
          let b := p / 2 + 1
          let offOcc := mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega)
          coverArray T ℓ < ℓ ∧
          IsPrimSquarePrefixHalf T j ∧
          p ≤ coverArray T ℓ ∧ coverArray T ℓ < 2 * p ∧
          OccursAt (T.take p) T (ℓ - coverArray T ℓ) ∧
          (∀ q, ℓ - coverArray T ℓ < q → q ≤ ℓ - p → ¬ OccursAt (T.take p) T q) ∧
          s.mem (offMeta + 3 * idx) = p ∧
          s.mem (offMeta + 3 * idx + 1) = b ∧
          s.mem (offMeta + 3 * idx + 2) = offOcc ∧
          baseOcc ≤ offOcc ∧
          offOcc + (n / b + 1) ≤ baseOcc + mo.2.length ∧
          ∀ m (hm : m < n / b + 1), s.mem (offOcc + m) = blockOccEntry T p b m := by
      intro hne0 hge2c
      obtain ⟨hidx, hc_lt, hj_sq, hp_le, hc_lt2p, hP_occ, hP_none⟩ :=
        coverCodeVal_ge_two_mul_anchor hℓ1 hℓn hcCut2 hne0 hge2c
      set idx := coverCodeVal T cCut big ℓ - 2 * cCut
      have hidx' : idx < big.length := hidx
      obtain ⟨hmo_p, hmo_b, hmo_off1, hmo_off2, hmo_occ⟩ := hspec_mo idx hidx'
      refine ⟨hidx, hc_lt, hj_sq, hp_le, hc_lt2p, hP_occ, hP_none, ?_, ?_, ?_, hmo_off1, ?_, ?_⟩
      · exact (hread_meta (3 * idx) (by rw [hmo1_len]; omega)).trans hmo_p
      · rw [Nat.add_assoc]
        exact (hread_meta (3 * idx + 1) (by rw [hmo1_len]; omega)).trans hmo_b
      · rw [Nat.add_assoc]; exact hread_meta (3 * idx + 2) (by rw [hmo1_len]; omega)
      · exact hmo_off2
      · intro m hm
        have hmo_off1' : baseOcc ≤ mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) := hmo_off1
        have hpos : mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m =
            baseOcc + (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) - baseOcc + m) := by omega
        obtain ⟨hm2, hval⟩ := hmo_occ m hm
        have hm2' : mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) - baseOcc + m < mo.2.length := hm2
        rw [hpos, hread_occ _ hm2']
        exact hval
    refine ⟨?_, ?_, hfit_words, hin, ?_, ?_, ?_⟩
    · intro j
      rw [hd_eq, hwords_split]
      fin_cases j <;> rfl
    · rw [List.length_cons, hds_eq]; simp
    · -- `CoverQuerySafe`
      rw [hd_eq]
      refine ⟨hw2, hℓ1, hℓn, hfit_n.of_le (by dsimp only; omega), ?_⟩
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      refine ⟨trivial, hcb_w, hfit_words.of_le (by rw [hwords_len, ← hpk_len]; omega),
        hfit_n.of_le (by
          have : cCut ≤ Nat.log 2 n / 2 := by
            have hb1 : 1 ≤ charBits σ := charBits_pos σ
            exact Nat.div_le_div_left (by omega) (by omega)
          have : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
          omega), ?_⟩
      intro hne0 hge2c
      rw [hread_code] at hne0 hge2c ⊢
      obtain ⟨hidx, _, _, hp_le, _, _, _, hs_p, hs_b, hs_off, _, hoff2, _⟩ := hanchor hne0 hge2c
      rw [hs_p, hs_b, hs_off]
      have hdiv_le : (ℓ - shortestAperiodicLen T (big[coverCodeVal T cCut big ℓ - 2 * cCut]'hidx)) /
          (shortestAperiodicLen T (big[coverCodeVal T cCut big ℓ - 2 * cCut]'hidx) / 2 + 1) ≤
          n / (shortestAperiodicLen T (big[coverCodeVal T cCut big ℓ - 2 * cCut]'hidx) / 2 + 1) :=
        Nat.div_le_div_right (by omega)
      refine ⟨hfit_words.of_le (by rw [hwords_len]; omega),
        hp_le.trans (coverArray_le hℓ1 hℓn), by omega,
        hfit_words.of_le (by rw [hwords_len]; omega)⟩
    · -- `ValidHistory`
      rw [hd_eq]
      unfold coverArrayQueryProg readPackedGenProg
      dsimp only
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hfront : s.frontier = baseOcc + mo.2.length := by
        change (ℓ :: coverArrayDSWords T σ w).length + 1 = _
        exact hwords_len
      have hpack_front : 0 + offCode + packedWords n codeBits w ≤ s.frontier := by
        rw [hfront, ← hpk_len]; omega
      have hv_pack := validHistory_readPackedProg (w := w) (base := 0) (offset := offCode)
        (N := n) (k := codeBits) (idx := ℓ - 1) (s := s) hw_pos (by omega) hpack_front
      refine validHistory_bind_step hv_pack ?_
      rw [clientState_readPackedProg, clientResult_readPackedProg, Nat.zero_add, hread_code]
      by_cases h0 : coverCodeVal T cCut big ℓ = 0
      · simp only [h0, ↓reduceIte]; valid_prog
      · simp only [h0, ↓reduceIte]
        by_cases hlt : coverCodeVal T cCut big ℓ < 2 * cCut
        · simp only [hlt, ↓reduceIte]; valid_prog
        · simp only [hlt, ↓reduceIte]
          obtain ⟨hidx, _, _, hp_le, _, _, _, hs_p, hs_b, hs_off, _, hoff2, _⟩ :=
            hanchor h0 (by omega)
          set idx := coverCodeVal T cCut big ℓ - 2 * cCut
          set p := shortestAperiodicLen T (big[idx]'hidx)
          set b := p / 2 + 1
          have hoff2' : mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + (n / b + 1) ≤
              baseOcc + mo.2.length := hoff2
          have hdiv_le : (ℓ - p) / b ≤ n / b := Nat.div_le_div_right (by omega)
          have hm_lt_fr :
              mo.1[3 * (coverCodeVal T cCut big ℓ - 2 * cCut) + 2]'(by rw [hmo1_len]; omega) +
                (ℓ - p) / b < (Memory.State.init words).frontier := by
            change mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + (ℓ - p) / b < s.frontier
            rw [hfront]; omega
          refine validHistory_read_bind (by change _ < s.frontier; rw [hfront]; omega) ?_
          rw [hs_p]
          refine validHistory_read_bind (by change _ < s.frontier; rw [hfront]; omega) ?_
          rw [hs_b]
          refine validHistory_read_bind (by change _ < s.frontier; rw [hfront]; omega) ?_
          rw [hs_off]
          refine validHistory_read_bind hm_lt_fr ?_
          refine validHistory_read_bind
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left
              (by split_ifs <;> first | exact Nat.sub_le _ _ | exact Nat.zero_le _) _) hm_lt_fr) ?_
          refine validHistory_read_bind
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left
              (by split_ifs <;> first | exact Nat.sub_le _ _ | exact Nat.zero_le _) _) hm_lt_fr) ?_
          refine validHistory_bind_step (validHistory_pure w s _) ?_
          split_ifs <;> exact validHistory_pure w _ _
    · -- `clientResult = coverArray T ℓ`
      rw [hd_eq]
      unfold coverArrayQueryProg readPackedGenProg
      dsimp only
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [clientResult_width, StateTransitionSpec.clientResult_bind, clientState_readPackedProg,
        clientResult_readPackedProg, Nat.zero_add, hread_code]
      by_cases h0 : coverCodeVal T cCut big ℓ = 0
      · simp only [h0, ↓reduceIte, StateTransitionSpec.clientResult_pure]
        exact ((coverCodeVal_eq_zero_iff hℓ1 hℓn (by dsimp only [cCut, n]; omega)).mp h0).symm
      · simp only [h0, ↓reduceIte]
        by_cases hlt : coverCodeVal T cCut big ℓ < 2 * cCut
        · simp only [hlt, ↓reduceIte, StateTransitionSpec.clientResult_pure]
          exact coverCodeVal_eq_coverArray_of_lt h0 hlt
        · simp only [hlt, ↓reduceIte]
          obtain ⟨hidx, hc_lt, hj_sq, hp_le, hc_lt2p, hP_occ, hP_none,
            hs_p, hs_b, hs_off, hoff1, hoff2, hs_tbl⟩ := hanchor h0 (by omega)
          set idx := coverCodeVal T cCut big ℓ - 2 * cCut
          set p := shortestAperiodicLen T (big[idx]'hidx)
          set b := p / 2 + 1
          set hi := ℓ - p
          set m := hi / b
          set kocc := ℓ - coverArray T ℓ
          set mk := kocc / b
          obtain ⟨hp_ge, hp_le2, hp_ap, _⟩ := shortestAperiodicLen_spec hj_sq
          have hp_le_n : p ≤ n := by have := hj_sq.2.1; omega
          have hm_lt : m < n / b + 1 := by
            have : m ≤ n / b := Nat.div_le_div_right (by omega)
            omega
          have hmk_le : mk ≤ m := Nat.div_le_div_right (by omega)
          have hm_le_mk2 : m ≤ mk + 2 := by
            have h1 : hi - kocc < 2 * b := by omega
            have h2 : kocc < (mk + 1) * b := by
              have := Nat.lt_mul_div_succ kocc (show 0 < b by omega)
              rwa [Nat.mul_comm] at this
            have h3 : hi < (mk + 3) * b := by
              have : (mk + 3) * b = (mk + 1) * b + 2 * b := by ring
              omega
            have h4 : m < mk + 3 := (Nat.div_lt_iff_lt_mul (show 0 < b by omega)).mpr h3
            omega
          have hblock_hit : ∀ blk (hblk : blk < n / b + 1),
              let v := s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + blk)
              (blk = mk → v = kocc + 1 ∧ 0 < v ∧ v ≤ hi + 1) ∧
              (mk < blk → ¬ (0 < v ∧ v ≤ hi + 1)) := by
            intro blk hblk
            rw [hs_tbl blk hblk]
            have hspec_b := blockOccEntry_spec (T := T) (p := p) (b := b) (m := blk)
              hp_ap hp_le_n le_rfl
            constructor
            · rintro rfl
              have h1 : mk * b ≤ kocc := by
                rw [Nat.mul_comm]; exact Nat.mul_div_le kocc b
              have h2 : kocc < (mk + 1) * b := by
                have := Nat.lt_mul_div_succ kocc (show 0 < b by omega)
                rwa [Nat.mul_comm] at this
              have heq := hspec_b.2.2 kocc h1 h2 hP_occ
              rw [heq]; exact ⟨rfl, by omega, by omega⟩
            · intro hgt ⟨hvpos, hvle⟩
              obtain ⟨hb1, _, hbocc⟩ := hspec_b.2.1 _ rfl hvpos
              have hk_lt_blk : kocc < blk * b := by
                have h1 : kocc < (mk + 1) * b := by
                  have := Nat.lt_mul_div_succ kocc (show 0 < b by omega)
                  rwa [Nat.mul_comm] at this
                have h2 : (mk + 1) * b ≤ blk * b := Nat.mul_le_mul_right b hgt
                omega
              exact hP_none (blockOccEntry T p b blk - 1) (by omega) (by omega) hbocc
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          change (Memory.spec 0).clientResult s _ = coverArray T ℓ
          have hs_p' : s.mem (offMeta + 3 * idx) = p := hs_p
          have hs_b' : s.mem (offMeta + 3 * idx + 1) = b := hs_b
          have hs_off' : s.mem (offMeta + 3 * idx + 2) =
              mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) := hs_off
          rw [hs_p', StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            hs_b', StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            hs_off', StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_bind, clientState_bestBlockHitProg]
          have hcr : ∀ x : ℕ, (Memory.spec 0).clientResult s (pure x) = x := fun _ ↦ rfl
          simp only [prog_clientResult_ite, hcr]
          have hbest_eq :
              (Memory.spec 0).clientResult s
                (bestBlockHitProg
                  ((s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m),
                    s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) +
                      if 0 < m then m - 1 else 0)),
                   (s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) +
                      if 1 < m then m - 2 else 0), hi + 1))) = kocc + 1 := by
            unfold bestBlockHitProg; dsimp only
            change (if 0 < _ then _ else if 0 < _ then _ else _) = kocc + 1
            have hcase : m = mk ∨ m = mk + 1 ∨ m = mk + 2 := by omega
            rcases hcase with hEq0 | hEq1 | hEq2
            · obtain ⟨hv0, hpos0, hle0⟩ := (hblock_hit m hm_lt).1 hEq0
              rw [hv0]
              simp only [show 0 < kocc + 1 by omega, show kocc + 1 ≤ hi + 1 by omega, ↓reduceIte]
            · have hm0 : 0 < m := by rw [hEq1]; exact Nat.succ_pos _
              have hfail0 := (hblock_hit m hm_lt).2 (by rw [hEq1]; exact Nat.lt_succ_self _)
              obtain ⟨hv1, hpos1, hle1⟩ := (hblock_hit (m - 1) (by omega)).1 (by rw [hEq1]; simp)
              have hhit0 : (if 0 < s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m) then
                  if s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m) ≤ hi + 1 then
                    s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m) else 0 else 0) = 0 := by
                split_ifs with h1 h2
                · exact absurd ⟨h1, h2⟩ hfail0
                · rfl
                · rfl
              simp only [hm0, hhit0, hv1, show 0 < kocc + 1 by omega,
                show kocc + 1 ≤ hi + 1 by omega, ↓reduceIte, lt_self_iff_false]
            · have hm0 : 0 < m := by rw [hEq2]; exact Nat.succ_pos _
              have hm1 : 1 < m := by rw [hEq2]; exact Nat.succ_lt_succ (Nat.succ_pos _)
              have hfail0 := (hblock_hit m hm_lt).2
                (by rw [hEq2]; exact Nat.lt_add_of_pos_right (by decide))
              have hfail1 := (hblock_hit (m - 1) (by omega)).2 (by rw [hEq2]; simp)
              obtain ⟨hv2, hpos2, hle2⟩ := (hblock_hit (m - 2) (by omega)).1 (by rw [hEq2]; simp)
              have hhit0 : (if 0 < s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m) then
                  if s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m) ≤ hi + 1 then
                    s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + m) else 0 else 0) = 0 := by
                split_ifs with h1 h2
                · exact absurd ⟨h1, h2⟩ hfail0
                · rfl
                · rfl
              have hhit1 :
                  (if 0 < s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + (m - 1)) then
                    if s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + (m - 1)) ≤ hi + 1 then
                      s.mem (mo.1[3 * idx + 2]'(by rw [hmo1_len]; omega) + (m - 1)) else 0
                  else 0) = 0 := by
                split_ifs with h1 h2
                · exact absurd ⟨h1, h2⟩ hfail1
                · rfl
                · rfl
              simp only [hm0, hm1, hhit0, hhit1, hv2, show 0 < kocc + 1 by omega,
                show kocc + 1 ≤ hi + 1 by omega, ↓reduceIte, lt_self_iff_false]
          change (if 0 < (Memory.spec 0).clientResult s (bestBlockHitProg _)
            then ℓ + 1 - (Memory.spec 0).clientResult s (bestBlockHitProg _) else ℓ) =
            coverArray T ℓ
          rw [hbest_eq]
          simp only [show 0 < kocc + 1 by omega, ↓reduceIte]
          omega

/-! ## Theorem `\label{thm:online}` (`main.tex:145-147`) -/

/-- **Theorem `\label{thm:online}`** (`main.tex:145-147`):
There exists a fixed width-blind standard Word RAM program (`Program .standard r`,
`¬prog.ReadsWidth`) and universal constants `Q_time, C_space` such that for every nonempty text
`T` of length `n` over an alphabet of size `σ` and every machine word width `w ≥ Nat.log 2 n + 6`,
there exists a static data structure `ds : List ℕ` of size
`O(n * (charBits σ + log log n) / log n)` machine words such that for every query `ℓ ∈ [1 .. n]`,
running `prog` on `ℓ :: ds` halts in at most `Q_time` (`O(1)`) Word RAM steps with output
`Cov_T[ℓ] = coverArray T ℓ`. -/
theorem cover_array_sublinear_ds :
    ∃ r Q_time C_space : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (T : List ℕ) (σ w : ℕ), 1 ≤ T.length → Nat.log 2 T.length + 6 ≤ w →
        ∃ ds : List ℕ,
          ds.length ≤ C_space * T.length *
            (charBits σ + Nat.log 2 (Nat.log 2 T.length + 2) + 1) /
              max 1 (Nat.log 2 T.length) + 20 ∧
          ∀ ℓ, 1 ≤ ℓ → ℓ ≤ T.length →
            ∃ t, Executes w prog (State.init (ℓ :: ds)) (coverArray T ℓ) t ∧ t ≤ Q_time := by
  obtain ⟨r, C, pc, prog, hnw, _, _, hrun⟩ :=
    realizes_coverArrayQuery.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C * 9 + 1, 72, prog, hnw, fun T σ w hT hw ↦ ?_⟩
  refine ⟨coverArrayDSWords T σ w,
    (coverArrayDSWords_length_le hT (by omega) (by omega)).1, fun ℓ hℓ1 hℓn ↦ ?_⟩
  obtain ⟨hlayout, hlen8, hfit, hin, hsafe, hv, hres⟩ :=
    coverArrayQueryProg_correct (σ := σ) hT hℓ1 hℓn hw
  obtain ⟨y, steps, hsteps, hhalt, _, _, hbound⟩ :=
    hrun w (mkCoverQueryInput T σ w ℓ) (ℓ :: coverArrayDSWords T σ w)
      hlayout hlen8 hfit hin hsafe hv
  have hcost := memoryCost_coverArrayQuery_le (mkCoverQueryInput T σ w ℓ)
    (Memory.State.init (ℓ :: coverArrayDSWords T σ w))
  have hret : WordEncoding.encode
      ((Memory.spec w).clientResult (Memory.State.init (ℓ :: coverArrayDSWords T σ w))
        (coverArrayQueryProg (mkCoverQueryInput T σ w ℓ))) (0 : Fin 1) = coverArray T ℓ := by
    rw [hres]; rfl
  rw [hret] at hhalt
  refine ⟨steps + 1, ⟨⟨pc, y⟩, steps, hsteps, hhalt, rfl⟩, ?_⟩
  have hbound' : steps + 1 ≤ C * (8 + 0 + 1) + 1 := by
    have := Nat.mul_le_mul_left C (show memoryCost (coverArrayQueryProg (mkCoverQueryInput T σ w ℓ))
      (Memory.State.init (ℓ :: coverArrayDSWords T σ w)) + 0 + 1 ≤ 8 + 0 + 1 by omega)
    omega
  omega

end Papers.arxiv_2409_14559

end
