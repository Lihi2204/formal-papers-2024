module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.Basic
public import Papers.arxiv_2402_14021.Sentences
public import TauCeti.Data.Nat.BitIndices

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import Mathlib.Computability.PartrecCode

/-!
# Correspondence Between Partial Computable Strategies and Poly-Time Players (Lemma 3.3)

Formalizes Lemma 3.3 (`lem:correspondence`, Section 3) of
*Betting on what is neither verifiable nor falsifiable* (`arXiv:2402.14021`) in two
complementary forms:

1. **Multi-tape Turing machine polynomial-time correspondence** (`correspPlayerTM`,
   `correspondence_polyTime`): for any partial computable strategy described by a
   `Turing.MultiTapeTM.Universal.Desc`, `correspPlayerTM d` is genuinely polynomial-time in
   unary time `t` (`Turing.MultiTapeTM.ComputableInPolyTime`), has finite support at every
   step `t`, satisfies pairwise disjoint supports across distinct time steps (condition 1),
   and outputs `S` at a unique step `t` on label `"foo"` iff the machine halts with output `S`
   (condition 2).
2. **Mathlib `Partrec` correspondence** (`correspondence_partrec`): for any
   `IsPartrecStrategy α` (`α : Sentence →. Finset ℕ`), constructs a primitive-recursive player
   `p : ℕ → Sentence → String → Option (Finset ℕ)` with finite support at each step,
   pairwise disjoint supports across time (condition 1), and exact execution on `"foo"`
   (condition 2).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### Bit-Word Encodings for Sentences, Move Sets, and Labels -/

/-- Binary bit-word encoding of `Sentence` via its bijective Gödel numbering `encodeSentence`. -/
def encSentence : Sentence ↪ List Bool :=
  (Denumerable.eqv Sentence).toEmbedding.trans encNat

/-- Binary bit-word encoding of `Finset ℕ` via `Finset.equivBitIndices.symm`. -/
def encFinsetNat : Finset ℕ ↪ List Bool :=
  Finset.equivBitIndices.symm.toEmbedding.trans encNat

private theorem string_toNatList_injective :
    Function.Injective (fun s : String => s.toList.map Char.toNat) := by
  intro s₁ s₂ h
  have hlist : s₁.toList = s₂.toList :=
    List.map_injective_iff.mpr (fun a b hc => by
      have hv : a.val = b.val := by
        rw [← @UInt32.ofNat_toNat a.val, ← @UInt32.ofNat_toNat b.val]
        exact congrArg UInt32.ofNat hc
      exact Char.ext hv) h
  exact String.ext_iff.mpr (by simpa [String.toList] using hlist)

/-- Bit-word encoding of label strings `String`. -/
def encString : String ↪ List Bool :=
  (⟨fun s : String => s.toList.map Char.toNat, string_toNatList_injective⟩ :
    String ↪ List ℕ).trans (encList encNat)

/-- Canonical label `"foo"` used in Lemma 3.3 (`lem:correspondence`) and Section 3. -/
def fooLabel : String := "foo"

/-! ### Part 1: Genuine Multi-Tape Turing Machine Poly-Time Correspondence (Lemma 3.3) -/

/-- Polynomial-time player corresponding to a universal multi-tape TM description `d`
(`lem:correspondence`, lines 572–579).

To satisfy both condition (1) (disjoint supports across time) and condition (2) (exact
execution on `"foo"`), `correspPlayerTM d t P l` emits the machine's decoded output at the
unique step `t = max (encodeSentence P) h₀` where `h₀` is the first halting step on `P`. -/
def correspPlayerTM (d : Desc) (t : ℕ) (P : Sentence) (l : String) : Option (Finset ℕ) :=
  if encodeSentence P ≤ t ∧ l = fooLabel then
    match runWord d (encSentence P) t with
    | some w =>
      if encodeSentence P = t ∨ (runWord d (encSentence P) (t - 1)).isNone then
        some (Finset.equivBitIndices (ofBits w))
      else none
    | none => none
  else none

/-- Every active proposition at step `t` has Gödel number `≤ t` and label `"foo"` (finite
support at every `t`). -/
theorem correspPlayerTM_finite_support (d : Desc) (t : ℕ) (P : Sentence) (l : String)
    (h : (correspPlayerTM d t P l).isSome) :
    encodeSentence P ≤ t ∧ l = fooLabel := by
  unfold correspPlayerTM at h
  by_cases hc : encodeSentence P ≤ t ∧ l = fooLabel
  · exact hc
  · simp [hc] at h

/-- **Condition (1) of Lemma 3.3**: supports at distinct time steps `s ≠ t` are disjoint. -/
theorem correspPlayerTM_disjoint_support (d : Desc) {s t : ℕ} (hst : s ≠ t)
    (P : Sentence) (l : String) :
    ¬ ((correspPlayerTM d s P l).isSome ∧ (correspPlayerTM d t P l).isSome) := by
  rintro ⟨hs, ht⟩
  unfold correspPlayerTM at hs ht
  by_cases hcs : encodeSentence P ≤ s ∧ l = fooLabel
  · by_cases hct : encodeSentence P ≤ t ∧ l = fooLabel
    · simp only [hcs.1, hcs.2, hct.1, and_self, ↓reduceIte] at hs ht
      cases hws : runWord d (encSentence P) s with
      | none => simp [hws] at hs
      | some ws =>
        cases hwt : runWord d (encSentence P) t with
        | none => simp [hwt] at ht
        | some wt =>
          simp only [hws] at hs
          simp only [hwt] at ht
          have hconds : encodeSentence P = s ∨ (runWord d (encSentence P) (s - 1)).isNone := by
            by_contra h'
            simp only [h', ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hs
          have hcondt : encodeSentence P = t ∨ (runWord d (encSentence P) (t - 1)).isNone := by
            by_contra h'
            simp only [h', ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at ht
          rcases Nat.lt_or_gt_of_ne hst with hlt | hgt
          · have hsle : s ≤ t - 1 := Nat.le_sub_one_of_lt hlt
            have hprev : runWord d (encSentence P) (t - 1) = some ws := runWord_mono hsle hws
            rcases hcondt with heq | hnone
            · omega
            · simp [hprev] at hnone
          · have htle : t ≤ s - 1 := Nat.le_sub_one_of_lt hgt
            have hprev : runWord d (encSentence P) (s - 1) = some wt := runWord_mono htle hwt
            rcases hconds with heq | hnone
            · omega
            · simp [hprev] at hnone
    · simp [hct] at ht
  · simp [hcs] at hs

private theorem ofBits_encNat_eq (n : ℕ) : ofBits (encNat n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [encNat_apply, ofBits]
  | bit b m ih =>
    rw [encNat_apply] at ih ⊢
    by_cases h : m = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h; simp [ofBits]
    · rw [Nat.bits_append_bit m b (fun hm => by simpa [hm] using h)]
      simp only [ofBits, List.foldr_cons]
      exact congrArg (Nat.bit b) ih

/-- **Condition (2a) of Lemma 3.3**: if `d` halts on `encSentence P` with output
`encFinsetNat S`, then `correspPlayerTM d t P "foo" = some S` at some time `t`. -/
theorem correspPlayerTM_executes (d : Desc) (P : Sentence) (S : Finset ℕ)
    (hcomp : ∃ h₀, runWord d (encSentence P) h₀ = some (encFinsetNat S)) :
    ∃ t : ℕ, correspPlayerTM d t P fooLabel = some S := by
  classical
  have hex : ∃ k, (runWord d (encSentence P) k).isSome := by
    obtain ⟨h₀, hh₀⟩ := hcomp
    exact ⟨h₀, by simp [hh₀]⟩
  set hmin := Nat.find hex
  have hhmin_some : (runWord d (encSentence P) hmin).isSome := Nat.find_spec hex
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hhmin_some
  obtain ⟨h₀, hh₀⟩ := hcomp
  have hw_eq : w = encFinsetNat S := by
    have h1 := runWord_mono (le_max_left hmin h₀) hw
    have h2 := runWord_mono (le_max_right hmin h₀) hh₀
    exact Option.some.inj (h1.symm.trans h2)
  subst hw_eq
  refine ⟨max (encodeSentence P) hmin, ?_⟩
  unfold correspPlayerTM
  have hleP : encodeSentence P ≤ max (encodeSentence P) hmin := le_max_left _ _
  have hrun : runWord d (encSentence P) (max (encodeSentence P) hmin) = some (encFinsetNat S) :=
    runWord_mono (le_max_right _ _) hw
  have hcond : encodeSentence P = max (encodeSentence P) hmin ∨
      (runWord d (encSentence P) (max (encodeSentence P) hmin - 1)).isNone := by
    by_cases hcmp : hmin ≤ encodeSentence P
    · left; exact (max_eq_left hcmp).symm
    · right
      push Not at hcmp
      have hmax : max (encodeSentence P) hmin = hmin := max_eq_right hcmp.le
      rw [hmax]
      have hlt : hmin - 1 < hmin := Nat.sub_lt (Nat.zero_lt_of_lt hcmp) Nat.zero_lt_one
      have hnot : ¬ (runWord d (encSentence P) (hmin - 1)).isSome := Nat.find_min hex hlt
      exact Option.not_isSome_iff_eq_none.mp hnot ▸ rfl
  simp only [hleP, and_self, ↓reduceIte, hrun, hcond]
  congr 1
  have hbits : ofBits (encFinsetNat S) = Finset.equivBitIndices.symm S := by
    unfold encFinsetNat
    exact ofBits_encNat_eq (Finset.equivBitIndices.symm S)
  rw [hbits, Equiv.apply_symm_apply]

/-- **Condition (2b) of Lemma 3.3**: if `d` never halts on `encSentence P`, then
`correspPlayerTM d t P "foo" = none` for all `t`. -/
theorem correspPlayerTM_nonhalting (d : Desc) (P : Sentence)
    (hdiv : ∀ t, runWord d (encSentence P) t = none) :
    ∀ t : ℕ, correspPlayerTM d t P fooLabel = none := by
  intro t
  unfold correspPlayerTM
  simp [hdiv t]

private theorem computableInPolyTime_ofBits :
    ComputableInPolyTime ofBits encBits encNat := by
  obtain ⟨c, hc⟩ := ComputableInO.bitsToNat
  refine ⟨fun n => c * (n + 1), fun n => c * (n + 1), ?_, ?_, ?_⟩
  · exact Cslib.polynomiallyBounded_iff_le.mpr ⟨c, 1, fun n => by simp⟩
  · exact Cslib.polynomiallyBounded_iff_le.mpr ⟨c, 1, fun n => by simp⟩
  · exact hc.1

private theorem computableInPolyTime_option_map_ofBits :
    ComputableInPolyTime
      (fun o : Option (List Bool) => o.map (fun w => Finset.equivBitIndices (ofBits w)))
      (encOption encBits) (encOption encFinsetNat) := by
  have hnat : ComputableInPolyTime
      (fun p : Option (List Bool) × List Bool => ofBits p.2)
      (encPair (encOption encBits) encBits) encNat :=
    computableInPolyTime_ofBits.comp' (ComputableInPolyTime.snd (encOption encBits) encBits)
  have hfin : ComputableInPolyTime
      (fun p : Option (List Bool) × List Bool => Finset.equivBitIndices (ofBits p.2))
      (encPair (encOption encBits) encBits) encFinsetNat :=
    hnat.of_enc_eq fun p => by simp [encFinsetNat]
  exact ComputableInPolyTime.optionMapWithInput ComputableInPolyTime.id' hfin

/-- **Polynomial-time computability of `correspPlayerTM` (Lemma 3.3, `lem:correspondence`)**:
`correspPlayerTM d` is genuinely computable in polynomial time on a multi-tape Turing machine
with time `t` encoded in unary (`encUnary`). -/
theorem correspPlayerTM_polyTime (d : Desc) :
    ComputableInPolyTime
      (fun x : ℕ × Sentence × String => correspPlayerTM d x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encSentence encString)) (encOption encFinsetNat) := by
  let inp : ℕ × Sentence × String ↪ List Bool :=
    encPair encUnary (encPair encSentence encString)
  have ht : ComputableInPolyTime (fun x : ℕ × Sentence × String => x.1) inp encUnary :=
    ComputableInPolyTime.fst encUnary (encPair encSentence encString)
  have hPl : ComputableInPolyTime (fun x : ℕ × Sentence × String => x.2) inp
      (encPair encSentence encString) :=
    ComputableInPolyTime.snd encUnary (encPair encSentence encString)
  have hP : ComputableInPolyTime (fun x : ℕ × Sentence × String => x.2.1) inp encSentence :=
    (ComputableInPolyTime.fst encSentence encString).comp' hPl
  have hl : ComputableInPolyTime (fun x : ℕ × Sentence × String => x.2.2) inp encString :=
    (ComputableInPolyTime.snd encSentence encString).comp' hPl
  have hPnat : ComputableInPolyTime (fun x : ℕ × Sentence × String => encodeSentence x.2.1)
      inp encNat :=
    hP.of_enc_eq fun _ => rfl
  have htnat : ComputableInPolyTime (fun x : ℕ × Sentence × String => x.1) inp encNat :=
    ComputableInPolyTime.unary_to_binary.comp' ht
  have hPbits : ComputableInPolyTime (fun x : ℕ × Sentence × String => encSentence x.2.1)
      inp encBits :=
    ComputableInPolyTime.encoding_comp hP
  have ht_sub : ComputableInPolyTime (fun x : ℕ × Sentence × String => x.1 - 1) inp encUnary :=
    ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1)
  have hrun_t : ComputableInPolyTime
      (fun x : ℕ × Sentence × String => runWord d (encSentence x.2.1) x.1)
      inp (encOption encBits) :=
    computableInPolyTime_runWord (ComputableInPolyTime.const d) hPbits ht
  have hrun_prev : ComputableInPolyTime
      (fun x : ℕ × Sentence × String => runWord d (encSentence x.2.1) (x.1 - 1))
      inp (encOption encBits) :=
    computableInPolyTime_runWord (ComputableInPolyTime.const d) hPbits ht_sub
  have hle : ComputableInPolyTime
      (fun x : ℕ × Sentence × String => decide (encodeSentence x.2.1 ≤ x.1)) inp encBool := by
    have hlt := ComputableInPolyTime.binary_lt' htnat hPnat
    have hnot := ComputableInPolyTime.bool_not.comp' hlt
    have heq : (fun x : ℕ × Sentence × String => !(decide (x.1 < encodeSentence x.2.1))) =
        fun x => decide (encodeSentence x.2.1 ≤ x.1) := by
      funext x
      by_cases h : x.1 < encodeSentence x.2.1
      · have h' : ¬ encodeSentence x.2.1 ≤ x.1 := Nat.not_le.mpr h
        simp [h, h']
      · have h' : encodeSentence x.2.1 ≤ x.1 := Nat.le_of_not_lt h
        simp [h, h']
    rwa [heq] at hnot
  have heq_t : ComputableInPolyTime
      (fun x : ℕ × Sentence × String => decide (encodeSentence x.2.1 = x.1)) inp encBool :=
    ComputableInPolyTime.decide_eq' hPnat htnat
  have hl_foo : ComputableInPolyTime
      (fun x : ℕ × Sentence × String => decide (x.2.2 = fooLabel)) inp encBool :=
    ComputableInPolyTime.decide_eq' hl (ComputableInPolyTime.const fooLabel)
  have hguard1 : ComputableInPolyTime
      (fun x : ℕ × Sentence × String => decide (encodeSentence x.2.1 ≤ x.1 ∧ x.2.2 = fooLabel))
      inp encBool :=
    ComputableInPolyTime.decide_and hle hl_foo
  have hprev_none : ComputableInPolyTime
      (fun x : ℕ × Sentence × String => (runWord d (encSentence x.2.1) (x.1 - 1)).isNone)
      inp encBool := by
    have hnot := ComputableInPolyTime.bool_not.comp' (ComputableInPolyTime.optionIsSome hrun_prev)
    have heq : (fun x : ℕ × Sentence × String =>
          !(runWord d (encSentence x.2.1) (x.1 - 1)).isSome) =
        fun x => (runWord d (encSentence x.2.1) (x.1 - 1)).isNone := by
      funext x; cases runWord d (encSentence x.2.1) (x.1 - 1) <;> rfl
    rwa [heq] at hnot
  have hguard2 : ComputableInPolyTime
      (fun x : ℕ × Sentence × String =>
        decide (encodeSentence x.2.1 = x.1 ∨
          (runWord d (encSentence x.2.1) (x.1 - 1)).isNone = true))
      inp encBool := by
    have hor := ComputableInPolyTime.bool_or' heq_t hprev_none
    have heq : (fun x : ℕ × Sentence × String =>
          decide (encodeSentence x.2.1 = x.1) ||
            (runWord d (encSentence x.2.1) (x.1 - 1)).isNone) =
        fun x => decide (encodeSentence x.2.1 = x.1 ∨
          (runWord d (encSentence x.2.1) (x.1 - 1)).isNone = true) := by
      funext x
      cases (runWord d (encSentence x.2.1) (x.1 - 1)).isNone <;>
        by_cases h : encodeSentence x.2.1 = x.1 <;> simp [h]
    rwa [heq] at hor
  have hdecoded : ComputableInPolyTime
      (fun x : ℕ × Sentence × String =>
        (runWord d (encSentence x.2.1) x.1).map (fun w => Finset.equivBitIndices (ofBits w)))
      inp (encOption encFinsetNat) :=
    computableInPolyTime_option_map_ofBits.comp' hrun_t
  have hinner : ComputableInPolyTime
      (fun x : ℕ × Sentence × String =>
        if decide (encodeSentence x.2.1 = x.1 ∨
            (runWord d (encSentence x.2.1) (x.1 - 1)).isNone = true) then
          (runWord d (encSentence x.2.1) x.1).map (fun w => Finset.equivBitIndices (ofBits w))
        else none)
      inp (encOption encFinsetNat) :=
    ComputableInPolyTime.ite' hguard2 hdecoded (ComputableInPolyTime.const none)
  have hfull := ComputableInPolyTime.ite' hguard1 hinner (ComputableInPolyTime.const none)
  have heq_full :
      (fun x : ℕ × Sentence × String =>
        if decide (encodeSentence x.2.1 ≤ x.1 ∧ x.2.2 = fooLabel) then
          if decide (encodeSentence x.2.1 = x.1 ∨
              (runWord d (encSentence x.2.1) (x.1 - 1)).isNone = true) then
            (runWord d (encSentence x.2.1) x.1).map (fun w => Finset.equivBitIndices (ofBits w))
          else none
        else none) =
      fun x => correspPlayerTM d x.1 x.2.1 x.2.2 := by
    funext x
    unfold correspPlayerTM
    by_cases h1 : encodeSentence x.2.1 ≤ x.1 ∧ x.2.2 = fooLabel
    · simp only [h1.1, h1.2, and_self, decide_true, ↓reduceIte]
      cases hw : runWord d (encSentence x.2.1) x.1 with
      | none => simp
      | some w => simp
    · simp [h1]
  rwa [heq_full] at hfull

/-- **Lemma 3.3 (Multi-tape TM polynomial-time form, `lem:correspondence`)**:
Every Turing-machine strategy `d : Desc` has a corresponding polynomial-time player
`p : ℕ → Sentence → String → Option (Finset ℕ)` with finite support at every time `t`,
pairwise disjoint supports across distinct time steps (1), and exact execution on `"foo"` (2). -/
theorem correspondence_polyTime (d : Desc) :
    ∃ p : ℕ → Sentence → String → Option (Finset ℕ),
      ComputableInPolyTime (fun x : ℕ × Sentence × String => p x.1 x.2.1 x.2.2)
        (encPair encUnary (encPair encSentence encString)) (encOption encFinsetNat) ∧
      (∀ t P l, (p t P l).isSome → encodeSentence P ≤ t ∧ l = fooLabel) ∧
      (∀ s t, s ≠ t → ∀ P l, ¬ ((p s P l).isSome ∧ (p t P l).isSome)) ∧
      (∀ P S, (∃ h₀, runWord d (encSentence P) h₀ = some (encFinsetNat S)) →
        ∃ t, p t P fooLabel = some S) ∧
      (∀ P, (∀ t, runWord d (encSentence P) t = none) → ∀ t, p t P fooLabel = none) :=
  ⟨correspPlayerTM d, correspPlayerTM_polyTime d, correspPlayerTM_finite_support d,
    fun _ _ hst => correspPlayerTM_disjoint_support d hst,
    correspPlayerTM_executes d, correspPlayerTM_nonhalting d⟩

/-! ### Part 2: Mathlib `Partrec` Correspondence (Directly Matching `def:constructive`) -/

/-- **Lemma 3.3 (Mathlib `Partrec` form, `lem:correspondence`)**:
For every partial computable strategy `α : Sentence →. Finset ℕ` (`IsPartrecStrategy α`),
there exists a primitive-recursive player `p : ℕ → Sentence → String → Option (Finset ℕ)`
with finite support at every `t`, pairwise disjoint supports across time (1), and exact
execution on `"foo"` (2). -/
theorem correspondence_partrec {α : Sentence →. Finset ℕ} (hα : IsPartrecStrategy α) :
    ∃ p : ℕ → Sentence → String → Option (Finset ℕ),
      Primrec (fun x : (ℕ × Sentence) × Bool =>
        (p x.1.1 x.1.2 (if x.2 then fooLabel else "")).map Finset.equivBitIndices.symm) ∧
      (∀ t P l, (p t P l).isSome → encodeSentence P ≤ t ∧ l = fooLabel) ∧
      (∀ s t, s ≠ t → ∀ P l, ¬ ((p s P l).isSome ∧ (p t P l).isSome)) ∧
      (∀ P S, S ∈ α P → ∃ t, p t P fooLabel = some S) ∧
      (∀ P, ¬ (α P).Dom → ∀ t, p t P fooLabel = none) := by
  classical
  rw [isPartrecStrategy_iff] at hα
  have hnat : Partrec (fun n : ℕ =>
      (α (decodeSentence n)).map Finset.equivBitIndices.symm) :=
    hα.comp (Primrec.ofNat Sentence).to_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hnat)
  let p : ℕ → Sentence → String → Option (Finset ℕ) := fun t P l =>
    if encodeSentence P ≤ t ∧ l = fooLabel then
      match Nat.Partrec.Code.evaln t c (encodeSentence P) with
      | some m =>
        if encodeSentence P = t ∨ (Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P)).isNone then
          some (Finset.equivBitIndices m)
        else none
      | none => none
    else none
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · -- Primitive recursiveness via `Nat.Partrec.Code.primrec_evaln`
    have ht : Primrec (fun x : (ℕ × Sentence) × Bool => x.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hPn : Primrec (fun x : (ℕ × Sentence) × Bool => encodeSentence x.1.2) :=
      Primrec.encode.comp (Primrec.snd.comp Primrec.fst)
    have hb : Primrec (fun x : (ℕ × Sentence) × Bool => x.2) := Primrec.snd
    have hev_t : Primrec (fun x : (ℕ × Sentence) × Bool =>
        Nat.Partrec.Code.evaln x.1.1 c (encodeSentence x.1.2)) :=
      Nat.Partrec.Code.primrec_evaln.comp
        ((ht.pair (Primrec.const c)).pair hPn)
    have hev_prev : Primrec (fun x : (ℕ × Sentence) × Bool =>
        Nat.Partrec.Code.evaln (x.1.1 - 1) c (encodeSentence x.1.2)) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.pred.comp ht).pair (Primrec.const c)).pair hPn)
    have hle : Primrec (fun x : (ℕ × Sentence) × Bool => decide (encodeSentence x.1.2 ≤ x.1.1)) :=
      Primrec.nat_le.decide.comp hPn ht
    have heq : Primrec (fun x : (ℕ × Sentence) × Bool => decide (encodeSentence x.1.2 = x.1.1)) :=
      (Primrec.eq.comp hPn ht).decide
    have hprev_none : Primrec (fun x : (ℕ × Sentence) × Bool =>
        (Nat.Partrec.Code.evaln (x.1.1 - 1) c (encodeSentence x.1.2)).isNone) :=
      (Primrec.eq.comp hev_prev (Primrec.const none)).decide.of_eq fun x => by
        cases Nat.Partrec.Code.evaln (x.1.1 - 1) c (encodeSentence x.1.2) <;> rfl
    have hcond : Primrec (fun x : (ℕ × Sentence) × Bool =>
        decide (encodeSentence x.1.2 ≤ x.1.1) && x.2 &&
          (decide (encodeSentence x.1.2 = x.1.1) ||
            (Nat.Partrec.Code.evaln (x.1.1 - 1) c (encodeSentence x.1.2)).isNone)) :=
      Primrec.and.comp (Primrec.and.comp hle hb) (Primrec.or.comp heq hprev_none)
    refine (Primrec.cond hcond hev_t (Primrec.const none)).of_eq fun x => ?_
    rcases x with ⟨⟨t, P⟩, b⟩
    dsimp only [p]
    cases b
    · have hne : ("" : String) ≠ fooLabel := by decide
      simp [hne]
    · by_cases h1 : encodeSentence P ≤ t
      · simp only [h1, decide_true, Bool.and_true, Bool.true_and, and_self, ↓reduceIte]
        cases hval : Nat.Partrec.Code.evaln t c (encodeSentence P) with
        | none =>
          cases (decide (encodeSentence P = t) ||
            (Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P)).isNone) <;> rfl
        | some m =>
          by_cases h2 : encodeSentence P = t ∨
              (Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P)).isNone = true
          · have h2b : (decide (encodeSentence P = t) ||
                (Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P)).isNone) = true := by
              rcases h2 with heq' | hnone'
              · simp [heq']
              · simp [hnone']
            simp only [h2, h2b, ↓reduceIte, Bool.cond_true, Option.map_some, Equiv.symm_apply_apply]
          · have h2b : (decide (encodeSentence P = t) ||
                (Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P)).isNone) = false := by
              cases hn : (Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P)).isNone <;>
                simp_all
            simp only [h2, h2b, ↓reduceIte, Bool.cond_false, Option.map_none]
      · simp [h1]
  · intro t P l h
    dsimp only [p] at h
    by_cases hc' : encodeSentence P ≤ t ∧ l = fooLabel
    · exact hc'
    · simp [hc'] at h
  · intro s t hst P l ⟨hs, ht⟩
    dsimp only [p] at hs ht
    by_cases hcs : encodeSentence P ≤ s ∧ l = fooLabel
    · by_cases hct : encodeSentence P ≤ t ∧ l = fooLabel
      · simp only [hcs.1, hcs.2, hct.1, and_self, ↓reduceIte] at hs ht
        cases hws : Nat.Partrec.Code.evaln s c (encodeSentence P) with
        | none => simp [hws] at hs
        | some ms =>
          cases hwt : Nat.Partrec.Code.evaln t c (encodeSentence P) with
          | none => simp [hwt] at ht
          | some mt =>
            simp only [hws] at hs
            simp only [hwt] at ht
            have hconds : encodeSentence P = s ∨
                (Nat.Partrec.Code.evaln (s - 1) c (encodeSentence P)).isNone := by
              by_contra h'
              simp only [h', ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hs
            have hcondt : encodeSentence P = t ∨
                (Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P)).isNone := by
              by_contra h'
              simp only [h', ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at ht
            rcases Nat.lt_or_gt_of_ne hst with hlt | hgt
            · have hprev : Nat.Partrec.Code.evaln (t - 1) c (encodeSentence P) = some ms :=
                Option.mem_def.mp (Nat.Partrec.Code.evaln_mono (Nat.le_sub_one_of_lt hlt) hws)
              rcases hcondt with heq | hnone
              · omega
              · rw [hprev] at hnone; simp at hnone
            · have hprev : Nat.Partrec.Code.evaln (s - 1) c (encodeSentence P) = some mt :=
                Option.mem_def.mp (Nat.Partrec.Code.evaln_mono (Nat.le_sub_one_of_lt hgt) hwt)
              rcases hconds with heq | hnone
              · omega
              · rw [hprev] at hnone; simp at hnone
      · simp [hct] at ht
    · simp [hcs] at hs
  · intro P S hS
    have hmem : Finset.equivBitIndices.symm S ∈ c.eval (encodeSentence P) := by
      have h' := congrFun hc (encodeSentence P)
      rw [decodeSentence_encode] at h'
      rw [h']
      exact Part.mem_map _ hS
    obtain ⟨k₀, hk₀⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    have hex : ∃ k, (Nat.Partrec.Code.evaln k c (encodeSentence P)).isSome :=
      ⟨k₀, by rw [Option.mem_def.mp hk₀]; rfl⟩
    set kmin := Nat.find hex
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
    have hm_eq : m = Finset.equivBitIndices.symm S := by
      have h1 := Nat.Partrec.Code.evaln_sound hm
      exact Part.mem_unique h1 hmem
    subst hm_eq
    refine ⟨max (encodeSentence P) kmin, ?_⟩
    dsimp only [p]
    have hleP : encodeSentence P ≤ max (encodeSentence P) kmin := le_max_left _ _
    have hrun : Nat.Partrec.Code.evaln (max (encodeSentence P) kmin) c (encodeSentence P) =
        some (Finset.equivBitIndices.symm S) :=
      Option.mem_def.mp (Nat.Partrec.Code.evaln_mono (le_max_right (encodeSentence P) kmin) hm)
    have hcond : encodeSentence P = max (encodeSentence P) kmin ∨
        (Nat.Partrec.Code.evaln (max (encodeSentence P) kmin - 1) c (encodeSentence P)).isNone := by
      by_cases hcmp : kmin ≤ encodeSentence P
      · left; exact (max_eq_left hcmp).symm
      · right
        push Not at hcmp
        rw [max_eq_right hcmp.le]
        have hlt : kmin - 1 < kmin := Nat.sub_lt (Nat.zero_lt_of_lt hcmp) Nat.zero_lt_one
        exact Option.not_isSome_iff_eq_none.mp (Nat.find_min hex hlt) ▸ rfl
    simp only [hleP, and_self, ↓reduceIte, hrun, hcond, Equiv.apply_symm_apply]
  · intro P hndom t
    dsimp only [p]
    have hnone : Nat.Partrec.Code.evaln t c (encodeSentence P) = none := by
      cases hval : Nat.Partrec.Code.evaln t c (encodeSentence P) with
      | none => rfl
      | some m =>
        have hmem := Nat.Partrec.Code.evaln_sound hval
        have h' := congrFun hc (encodeSentence P)
        rw [decodeSentence_encode] at h'
        rw [h'] at hmem
        exact absurd (Part.dom_iff_mem.mpr ⟨m, hmem⟩ |> fun h => by simpa using h) hndom
    simp [hnone]

end Papers.arxiv_2402_14021
