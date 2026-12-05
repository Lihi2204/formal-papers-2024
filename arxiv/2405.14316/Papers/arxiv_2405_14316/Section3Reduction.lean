module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.Section3BitPacking
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Section 3: Polynomial-Time Bit-Packing Metric Reductions

This module establishes the canonical `CslibFrontier` binary encodings, total polynomial-time
decoders, metric-to-counting-Turing composition lemmas, arithmetic `ComputableInPolyTime`
primitives (`Nat.factorial`, `bitBlockWidth`, `Nat.choose`), and the exact 1-query polynomial-time
metric reductions from Section 3 (`main.tex:230-260`) of Caragiannis and Homrighausen
(`arXiv:2405.14316`):

* `metricReducible_rsdLotteryEntry_scaledExpectedSW`: 1-query polynomial-time metric reduction from
  `rsdLotteryEntry` to `scaledExpectedSW` (value setting, `main.tex:232, 239-248`).
* `metricReducible_rsdLotteryEntry_scaledExpectedSC`: 1-query polynomial-time metric reduction from
  `rsdLotteryEntry` to `scaledExpectedSC` (metric cost setting, `main.tex:233, 249-258`).
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Part 1: Canonical Encodings and Total Decoders -/

/-- Standard binary table encoding for preference profiles `List (List ℕ)`. -/
abbrev encProfileTable : ProfileTable ↪ List Bool :=
  encList (encList encNat)

/-- Standard encoding for RSD lottery queries `(P, i, g)`. -/
abbrev encRsdQuery : RsdQuery ↪ List Bool :=
  encPair encProfileTable (encPair encNat encNat)

/-- Standard binary table encoding for integer valuation tables `List (List ℕ)`. -/
abbrev encValueTable : ValueTable ↪ List Bool :=
  encList (encList encNat)

/-- Standard binary table encoding for integer metric-cost tables `List (List ℕ)`. -/
abbrev encMetricCostTable : MetricCostTable ↪ List Bool :=
  encList (encList encNat)

/-- Polynomial-time total decoder for `encProfileTable`. -/
def decoderProfileTable : Decoder encProfileTable :=
  Decoder.list (Decoder.list Decoder.nat)

/-- Polynomial-time total decoder for `encRsdQuery`. -/
def decoderRsdQuery : Decoder encRsdQuery :=
  Decoder.pair decoderProfileTable (Decoder.pair Decoder.nat Decoder.nat)

/-- Polynomial-time total decoder for `encValueTable`. -/
def decoderValueTable : Decoder encValueTable :=
  Decoder.list (Decoder.list Decoder.nat)

/-- Polynomial-time total decoder for `encMetricCostTable`. -/
def decoderMetricCostTable : Decoder encMetricCostTable :=
  Decoder.list (Decoder.list Decoder.nat)

/-! ### Part 2: Metric-to-Counting-Turing Reduction Composition -/

/-- Precomposing a counting Turing reduction with a metric reduction yields a counting Turing
reduction. -/
theorem metricReducible_comp_countingTuringReducible
    {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → ℕ} {h : β → ℕ} {g : γ → ℕ}
    (hfh : MetricReducible encA encB encNat encNat f h)
    (hhg : CountingTuringReducible encB encC h g) :
    CountingTuringReducible encA encC f g := by
  obtain ⟨r, post, hr, hpost, hspec_fh⟩ := hfh
  obtain ⟨prog, hprog, hspec_hg⟩ := hhg
  refine ⟨fun a ↦ (fun y ↦ post (a, y)) <$> prog (r a), ?_, ?_⟩
  · simp only [Cslib.OracleComp.interpret_map]
    exact (hprog.preprocess hr).map_with (f := fun a y ↦ post (a, y)) hpost
  · intro A hA
    funext a
    simp only [Cslib.OracleComp.interpret_map, congrFun (hspec_hg A hA) (r a)]
    exact (hspec_fh a).symm

/-- Any `#P`-metric-hard function composed with a counting Turing reduction yields a
`#P`-counting-Turing-hard function. -/
theorem sharpPMetricHard_trans_countingTuring
    {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {h : β → ℕ} {g : γ → ℕ}
    (hh : SharpPMetricHard encB encNat h)
    (hhg : CountingTuringReducible encB encC h g) :
    CountingTuringHard encC g :=
  fun _ _ _ hf ↦ metricReducible_comp_countingTuringReducible (hh _ _ hf) hhg

/-! ### Part 3: Polynomial-Time Arithmetic Primitives (`n!`, `bitBlockWidth`, `choose`) -/

lemma computableInPolyTime_factorial :
    ComputableInPolyTime Nat.factorial encUnary encNat := by
  have hprod : ComputableInPolyTime
      (fun n : ℕ ↦ ∏ i ∈ Finset.range n, ((i + 1 : ℕ) : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.intBin_prod_range
      (ComputableInPolyTime.intBin_natCast_unary.comp'
        (ComputableInPolyTime.unary_succ.comp' (ComputableInPolyTime.snd encUnary encUnary)))
      ComputableInPolyTime.id'
  have hnat : ComputableInPolyTime
      (fun n : ℕ ↦ (∏ i ∈ Finset.range n, ((i + 1 : ℕ) : ℤ)).toNat) encUnary encNat :=
    ComputableInPolyTime.intBin_toNat.comp' hprod
  convert hnat using 1
  funext n
  have hfact : ((Nat.factorial n : ℕ) : ℤ) = ∏ i ∈ Finset.range n, ((i + 1 : ℕ) : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, ← ih]
      ring
  rw [← hfact, Int.toNat_natCast]

lemma computableInPolyTime_bitBlockWidth :
    ComputableInPolyTime bitBlockWidth encUnary encUnary := by
  have hlen : ComputableInPolyTime (fun n : ℕ ↦ (Nat.bits (Nat.factorial n)).length)
      encUnary encUnary :=
    ComputableInPolyTime.length_bits_comp
      (ComputableInPolyTime.natBits.comp' computableInPolyTime_factorial)
  convert hlen using 1
  funext n
  exact (Nat.size_eq_bits_len (Nat.factorial n)).symm

lemma computableInPolyTime_choose :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1.choose p.2)
      (encPair encUnary encUnary) encNat := by
  have hf1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.factorial p.1)
      (encPair encUnary encUnary) encNat :=
    computableInPolyTime_factorial.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have hf2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.factorial p.2)
      (encPair encUnary encUnary) encNat :=
    computableInPolyTime_factorial.comp' (ComputableInPolyTime.snd encUnary encUnary)
  have hsub : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 - p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary)
  have hf12 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.factorial (p.1 - p.2))
      (encPair encUnary encUnary) encNat :=
    computableInPolyTime_factorial.comp' hsub
  have hdenom : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.factorial p.2 * Nat.factorial (p.1 - p.2))
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_mul.comp' (hf2.prod hf12)
  have hquot : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ Nat.factorial p.1 / (Nat.factorial p.2 * Nat.factorial (p.1 - p.2)))
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_div' hf1 hdenom
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_lt
  have hite : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ if decide (p.1 < p.2) then 0
        else Nat.factorial p.1 / (Nat.factorial p.2 * Nat.factorial (p.1 - p.2)))
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const 0) hquot
  convert hite using 1
  funext ⟨a, b⟩
  by_cases hlt : a < b
  · simp [hlt, Nat.choose_eq_zero_of_lt hlt]
  · simp [hlt, Nat.choose_eq_factorial_div_factorial (Nat.le_of_not_lt hlt)]

/-! ### Part 4: Section 3 Bit-Packing Metric Reductions (`main.tex:230-260`) -/

private lemma computableInPolyTime_isPermRow :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ isPermRow p.1 p.2)
      (encPair encUnary (encList encNat)) encBool := by
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.length)
      (encPair encUnary (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      (ComputableInPolyTime.snd encUnary (encList encNat))
  have heq : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.length == p.1)
      (encPair encUnary (encList encNat)) encBool :=
    ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.fst encUnary (encList encNat))
  have hrange : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ List.range p.1)
      (encPair encUnary (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary (encList encNat))
  have hcont : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2.contains q.2)
      (encPair (encPair encUnary (encList encNat)) encUnary) encBool :=
    ComputableInPolyTime.contains
      ((ComputableInPolyTime.snd encUnary (encList encNat)).comp'
        (ComputableInPolyTime.fst _ encUnary))
      (ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd _ encUnary))
  have hall : ComputableInPolyTime
      (fun p : ℕ × List ℕ ↦ (List.range p.1).all fun g ↦ p.2.contains g)
      (encPair encUnary (encList encNat)) encBool :=
    ComputableInPolyTime.allWithInput hrange hcont
  exact ComputableInPolyTime.bool_and' heq hall

private lemma computableInPolyTime_isValidProfileTable :
    ComputableInPolyTime isValidProfileTable encProfileTable encBool := by
  have htest : ComputableInPolyTime
      (fun p : ProfileTable × List ℕ ↦ isPermRow p.1.length p.2)
      (encPair encProfileTable (encList encNat)) encBool :=
    computableInPolyTime_isPermRow.comp'
      (((ComputableInPolyTime.length_list (encList encNat)).comp'
        (ComputableInPolyTime.fst encProfileTable (encList encNat))).prod
        (ComputableInPolyTime.snd encProfileTable (encList encNat)))
  exact ComputableInPolyTime.allWithInput ComputableInPolyTime.id' htest

/-- Polynomial-time computability of the Section 3 bit-packing value table (`main.tex:232`). -/
theorem computableInPolyTime_section3ValueTable :
    ComputableInPolyTime section3ValueTable encProfileTable encValueTable := by
  have hn : ComputableInPolyTime (fun P : ProfileTable ↦ P.length) encProfileTable encUnary :=
    ComputableInPolyTime.length_list (encList encNat)
  have hB : ComputableInPolyTime (fun P : ProfileTable ↦ bitBlockWidth P.length)
      encProfileTable encUnary := computableInPolyTime_bitBlockWidth.comp' hn
  have hrow : ComputableInPolyTime (fun p : ProfileTable × ℕ ↦ p.1.getD p.2 [])
      (encPair encProfileTable encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.fst encProfileTable encUnary)
      (ComputableInPolyTime.snd encProfileTable encUnary) []
  have hcell : ComputableInPolyTime
      (fun q : (ProfileTable × ℕ) × ℕ ↦
        2 ^ ((q.1.2 * q.1.1.length +
          (q.1.1.length - 1 - (q.1.1.getD q.1.2 []).idxOf q.2)) *
          bitBlockWidth q.1.1.length))
      (encPair (encPair encProfileTable encUnary) encUnary) encNat := by
    have hP : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encProfileTable encUnary) encUnary) encProfileTable :=
      (ComputableInPolyTime.fst encProfileTable encUnary).comp'
        (ComputableInPolyTime.fst _ encUnary)
    have hi : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encProfileTable encUnary).comp'
        (ComputableInPolyTime.fst _ encUnary)
    have hg : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ encUnary
    have hlen : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.1.length)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary := hn.comp' hP
    have hBq : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ bitBlockWidth q.1.1.length)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary := hB.comp' hP
    have hrowq : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.1.getD q.1.2 [])
        (encPair (encPair encProfileTable encUnary) encUnary) (encList encNat) :=
      hrow.comp' (ComputableInPolyTime.fst _ encUnary)
    have hidx : ComputableInPolyTime
        (fun q : (ProfileTable × ℕ) × ℕ ↦ (q.1.1.getD q.1.2 []).idxOf q.2)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary :=
      ComputableInPolyTime.idxOfWithInput hrowq (ComputableInPolyTime.unary_to_binary.comp' hg)
    have hexp : ComputableInPolyTime
        (fun q : (ProfileTable × ℕ) × ℕ ↦
          (q.1.2 * q.1.1.length + (q.1.1.length - 1 - (q.1.1.getD q.1.2 []).idxOf q.2)) *
            bitBlockWidth q.1.1.length)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hi hlen)
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)) hidx))
        hBq
    exact ComputableInPolyTime.binary_two_pow.comp' hexp
  have hinner : ComputableInPolyTime
      (fun p : ProfileTable × ℕ ↦
        (List.range p.1.length).map fun g ↦
          2 ^ ((p.2 * p.1.length + (p.1.length - 1 - (p.1.getD p.2 []).idxOf g)) *
            bitBlockWidth p.1.length))
      (encPair encProfileTable encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range'
        (hn.comp' (ComputableInPolyTime.fst encProfileTable encUnary)))
      hcell
  have houter : ComputableInPolyTime
      (fun P : ProfileTable ↦
        (List.range P.length).map fun i ↦
          (List.range P.length).map fun g ↦
            2 ^ ((i * P.length + (P.length - 1 - (P.getD i []).idxOf g)) *
              bitBlockWidth P.length))
      encProfileTable encValueTable :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn) hinner
  exact ComputableInPolyTime.ite' computableInPolyTime_isValidProfileTable
    houter (ComputableInPolyTime.const [])

/-- Polynomial-time computability of the Section 3 bit-packing metric cost table
(`main.tex:233`). -/
theorem computableInPolyTime_section3MetricCostTable :
    ComputableInPolyTime section3MetricCostTable encProfileTable encMetricCostTable := by
  have hn : ComputableInPolyTime (fun P : ProfileTable ↦ P.length) encProfileTable encUnary :=
    ComputableInPolyTime.length_list (encList encNat)
  have hB : ComputableInPolyTime (fun P : ProfileTable ↦ bitBlockWidth P.length)
      encProfileTable encUnary := computableInPolyTime_bitBlockWidth.comp' hn
  have hrow : ComputableInPolyTime (fun p : ProfileTable × ℕ ↦ p.1.getD p.2 [])
      (encPair encProfileTable encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.fst encProfileTable encUnary)
      (ComputableInPolyTime.snd encProfileTable encUnary) []
  have hcell : ComputableInPolyTime
      (fun q : (ProfileTable × ℕ) × ℕ ↦
        2 ^ (q.1.1.length * q.1.1.length * bitBlockWidth q.1.1.length) +
          2 ^ ((q.1.2 * q.1.1.length + (q.1.1.getD q.1.2 []).idxOf q.2) *
            bitBlockWidth q.1.1.length))
      (encPair (encPair encProfileTable encUnary) encUnary) encNat := by
    have hP : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encProfileTable encUnary) encUnary) encProfileTable :=
      (ComputableInPolyTime.fst encProfileTable encUnary).comp'
        (ComputableInPolyTime.fst _ encUnary)
    have hi : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encProfileTable encUnary).comp'
        (ComputableInPolyTime.fst _ encUnary)
    have hg : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ encUnary
    have hlen : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.1.length)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary := hn.comp' hP
    have hBq : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ bitBlockWidth q.1.1.length)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary := hB.comp' hP
    have hrowq : ComputableInPolyTime (fun q : (ProfileTable × ℕ) × ℕ ↦ q.1.1.getD q.1.2 [])
        (encPair (encPair encProfileTable encUnary) encUnary) (encList encNat) :=
      hrow.comp' (ComputableInPolyTime.fst _ encUnary)
    have hidx : ComputableInPolyTime
        (fun q : (ProfileTable × ℕ) × ℕ ↦ (q.1.1.getD q.1.2 []).idxOf q.2)
        (encPair (encPair encProfileTable encUnary) encUnary) encUnary :=
      ComputableInPolyTime.idxOfWithInput hrowq (ComputableInPolyTime.unary_to_binary.comp' hg)
    have hM : ComputableInPolyTime
        (fun q : (ProfileTable × ℕ) × ℕ ↦
          2 ^ (q.1.1.length * q.1.1.length * bitBlockWidth q.1.1.length))
        (encPair (encPair encProfileTable encUnary) encUnary) encNat :=
      ComputableInPolyTime.binary_two_pow.comp'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hlen hlen) hBq)
    have hterm : ComputableInPolyTime
        (fun q : (ProfileTable × ℕ) × ℕ ↦
          2 ^ ((q.1.2 * q.1.1.length + (q.1.1.getD q.1.2 []).idxOf q.2) *
            bitBlockWidth q.1.1.length))
        (encPair (encPair encProfileTable encUnary) encUnary) encNat :=
      ComputableInPolyTime.binary_two_pow.comp'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi hlen) hidx) hBq)
    exact ComputableInPolyTime.binary_add' hM hterm
  have hinner : ComputableInPolyTime
      (fun p : ProfileTable × ℕ ↦
        (List.range p.1.length).map fun g ↦
          2 ^ (p.1.length * p.1.length * bitBlockWidth p.1.length) +
            2 ^ ((p.2 * p.1.length + (p.1.getD p.2 []).idxOf g) *
              bitBlockWidth p.1.length))
      (encPair encProfileTable encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range'
        (hn.comp' (ComputableInPolyTime.fst encProfileTable encUnary)))
      hcell
  have houter : ComputableInPolyTime
      (fun P : ProfileTable ↦
        (List.range P.length).map fun i ↦
          (List.range P.length).map fun g ↦
            2 ^ (P.length * P.length * bitBlockWidth P.length) +
              2 ^ ((i * P.length + (P.getD i []).idxOf g) * bitBlockWidth P.length))
      encProfileTable encMetricCostTable :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn) hinner
  exact ComputableInPolyTime.ite' computableInPolyTime_isValidProfileTable
    houter (ComputableInPolyTime.const [])

/-- Bit-block extractor recovering `rsdLotteryEntry (P, i, g)` from
`scaledExpectedSW (section3ValueTable P)`. -/
@[expose] def section3ExtractSW (x : RsdQuery × ℕ) : ℕ :=
  let P := x.1.1
  let i := x.1.2.1
  let g := x.1.2.2
  let y := x.2
  let n := P.length
  let iu := min n i
  if isValidProfileTable P && decide (i < n) && decide (g < n) then
    let B := bitBlockWidth n
    let row := P.getD iu []
    (y / 2 ^ ((iu * n + (n - 1 - row.idxOf g)) * B)) % 2 ^ B
  else 0

/-- Bit-block extractor recovering `rsdLotteryEntry (P, i, g)` from
`scaledExpectedSC (section3MetricCostTable P)`. -/
@[expose] def section3ExtractSC (x : RsdQuery × ℕ) : ℕ :=
  let P := x.1.1
  let i := x.1.2.1
  let g := x.1.2.2
  let y := x.2
  let n := P.length
  let iu := min n i
  if isValidProfileTable P && decide (i < n) && decide (g < n) then
    let B := bitBlockWidth n
    let row := P.getD iu []
    (y / 2 ^ ((iu * n + row.idxOf g) * B)) % 2 ^ B
  else 0

lemma computableInPolyTime_section3ExtractSW :
    ComputableInPolyTime section3ExtractSW (encPair encRsdQuery encNat) encNat := by
  let encIn := encPair encRsdQuery encNat
  have hP : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.1) encIn encProfileTable :=
    (ComputableInPolyTime.fst encProfileTable (encPair encNat encNat)).comp'
      (ComputableInPolyTime.fst encRsdQuery encNat)
  have hi : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.2.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp'
      ((ComputableInPolyTime.snd encProfileTable (encPair encNat encNat)).comp'
        (ComputableInPolyTime.fst encRsdQuery encNat))
  have hg : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp'
      ((ComputableInPolyTime.snd encProfileTable (encPair encNat encNat)).comp'
        (ComputableInPolyTime.fst encRsdQuery encNat))
  have hy : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.2) encIn encNat :=
    ComputableInPolyTime.snd encRsdQuery encNat
  have hn : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp' hP
  have hnb : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.1.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp' hn
  have hiu : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ min x.1.1.length x.1.2.1)
      encIn encUnary := ComputableInPolyTime.binary_min_unary' hn hi
  have hB : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ bitBlockWidth x.1.1.length)
      encIn encUnary := computableInPolyTime_bitBlockWidth.comp' hn
  have hcond : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦
        isValidProfileTable x.1.1 && decide (x.1.2.1 < x.1.1.length) &&
          decide (x.1.2.2 < x.1.1.length)) encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_isValidProfileTable.comp' hP)
        (ComputableInPolyTime.binary_lt' hi hnb))
      (ComputableInPolyTime.binary_lt' hg hnb)
  have hrow : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦ x.1.1.getD (min x.1.1.length x.1.2.1) []) encIn (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput hP hiu []
  have hidx : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦ (x.1.1.getD (min x.1.1.length x.1.2.1) []).idxOf x.1.2.2)
      encIn encUnary :=
    ComputableInPolyTime.idxOfWithInput hrow hg
  have hexp : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦
        (min x.1.1.length x.1.2.1 * x.1.1.length +
          (x.1.1.length - 1 - (x.1.1.getD (min x.1.1.length x.1.2.1) []).idxOf x.1.2.2)) *
          bitBlockWidth x.1.1.length) encIn encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hiu hn)
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)) hidx))
      hB
  have hbody : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦
        (x.2 / 2 ^ ((min x.1.1.length x.1.2.1 * x.1.1.length +
          (x.1.1.length - 1 - (x.1.1.getD (min x.1.1.length x.1.2.1) []).idxOf x.1.2.2)) *
          bitBlockWidth x.1.1.length)) % 2 ^ bitBlockWidth x.1.1.length) encIn encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_div' hy (ComputableInPolyTime.binary_two_pow.comp' hexp))
      (ComputableInPolyTime.binary_two_pow.comp' hB)
  exact ComputableInPolyTime.ite' hcond hbody (ComputableInPolyTime.const 0)

lemma computableInPolyTime_section3ExtractSC :
    ComputableInPolyTime section3ExtractSC (encPair encRsdQuery encNat) encNat := by
  let encIn := encPair encRsdQuery encNat
  have hP : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.1) encIn encProfileTable :=
    (ComputableInPolyTime.fst encProfileTable (encPair encNat encNat)).comp'
      (ComputableInPolyTime.fst encRsdQuery encNat)
  have hi : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.2.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp'
      ((ComputableInPolyTime.snd encProfileTable (encPair encNat encNat)).comp'
        (ComputableInPolyTime.fst encRsdQuery encNat))
  have hg : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp'
      ((ComputableInPolyTime.snd encProfileTable (encPair encNat encNat)).comp'
        (ComputableInPolyTime.fst encRsdQuery encNat))
  have hy : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.2) encIn encNat :=
    ComputableInPolyTime.snd encRsdQuery encNat
  have hn : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp' hP
  have hnb : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ x.1.1.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp' hn
  have hiu : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ min x.1.1.length x.1.2.1)
      encIn encUnary := ComputableInPolyTime.binary_min_unary' hn hi
  have hB : ComputableInPolyTime (fun x : RsdQuery × ℕ ↦ bitBlockWidth x.1.1.length)
      encIn encUnary := computableInPolyTime_bitBlockWidth.comp' hn
  have hcond : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦
        isValidProfileTable x.1.1 && decide (x.1.2.1 < x.1.1.length) &&
          decide (x.1.2.2 < x.1.1.length)) encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_isValidProfileTable.comp' hP)
        (ComputableInPolyTime.binary_lt' hi hnb))
      (ComputableInPolyTime.binary_lt' hg hnb)
  have hrow : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦ x.1.1.getD (min x.1.1.length x.1.2.1) []) encIn (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput hP hiu []
  have hidx : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦ (x.1.1.getD (min x.1.1.length x.1.2.1) []).idxOf x.1.2.2)
      encIn encUnary :=
    ComputableInPolyTime.idxOfWithInput hrow hg
  have hexp : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦
        (min x.1.1.length x.1.2.1 * x.1.1.length +
          (x.1.1.getD (min x.1.1.length x.1.2.1) []).idxOf x.1.2.2) *
          bitBlockWidth x.1.1.length) encIn encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hiu hn) hidx) hB
  have hbody : ComputableInPolyTime
      (fun x : RsdQuery × ℕ ↦
        (x.2 / 2 ^ ((min x.1.1.length x.1.2.1 * x.1.1.length +
          (x.1.1.getD (min x.1.1.length x.1.2.1) []).idxOf x.1.2.2) *
          bitBlockWidth x.1.1.length)) % 2 ^ bitBlockWidth x.1.1.length) encIn encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_div' hy (ComputableInPolyTime.binary_two_pow.comp' hexp))
      (ComputableInPolyTime.binary_two_pow.comp' hB)
  exact ComputableInPolyTime.ite' hcond hbody (ComputableInPolyTime.const 0)

lemma section3ExtractSW_spec (q : RsdQuery) :
    section3ExtractSW (q, scaledExpectedSW (section3ValueTable q.1)) = rsdLotteryEntry q := by
  rcases q with ⟨P, i, g⟩
  unfold section3ExtractSW
  dsimp only
  by_cases hcond : isValidProfileTable P = true ∧ i < P.length ∧ g < P.length
  · rcases hcond with ⟨hP, hi, hg⟩
    have hmin : min P.length i = i := Nat.min_eq_right (le_of_lt hi)
    have hget : P.getD i [] = P[i] := by simp [List.getD_eq_getElem?_getD, hi]
    simp only [hP, hi, hg, hmin, hget, decide_true, Bool.and_self, ↓reduceIte]
    exact section3ValueTable_extract hP ⟨i, hi⟩ ⟨g, hg⟩
  · have hbf : (isValidProfileTable P && decide (i < P.length) && decide (g < P.length)) =
        false := by
      cases hv : isValidProfileTable P <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact (rsdLotteryEntry_eq_zero_of_not_valid (P, i, g) hcond).symm

lemma section3ExtractSC_spec (q : RsdQuery) :
    section3ExtractSC (q, scaledExpectedSC (section3MetricCostTable q.1)) = rsdLotteryEntry q := by
  rcases q with ⟨P, i, g⟩
  unfold section3ExtractSC
  dsimp only
  by_cases hcond : isValidProfileTable P = true ∧ i < P.length ∧ g < P.length
  · rcases hcond with ⟨hP, hi, hg⟩
    have hmin : min P.length i = i := Nat.min_eq_right (le_of_lt hi)
    have hget : P.getD i [] = P[i] := by simp [List.getD_eq_getElem?_getD, hi]
    simp only [hP, hi, hg, hmin, hget, decide_true, Bool.and_self, ↓reduceIte]
    exact section3MetricCostTable_extract hP ⟨i, hi⟩ ⟨g, hg⟩
  · have hbf : (isValidProfileTable P && decide (i < P.length) && decide (g < P.length)) =
        false := by
      cases hv : isValidProfileTable P <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact (rsdLotteryEntry_eq_zero_of_not_valid (P, i, g) hcond).symm

/-- **Section 3 metric reduction (value setting, `main.tex:232, 239-248`)**:
computing an RSD lottery entry reduces via a single polynomial-time query to computing
`n! · E[SW(RSD)]` on a consistent integer valuation table. -/
theorem metricReducible_rsdLotteryEntry_scaledExpectedSW :
    MetricReducible encRsdQuery encValueTable encNat encNat rsdLotteryEntry scaledExpectedSW :=
  ⟨fun q ↦ section3ValueTable q.1, section3ExtractSW,
    computableInPolyTime_section3ValueTable.comp'
      (ComputableInPolyTime.fst encProfileTable (encPair encNat encNat)),
    computableInPolyTime_section3ExtractSW,
    fun q ↦ (section3ExtractSW_spec q).symm⟩

/-- **Section 3 metric reduction (metric cost setting, `main.tex:233, 249-258`)**:
computing an RSD lottery entry reduces via a single polynomial-time query to computing
`n! · E[SC(RSD)]` on a bipartite metric cost table (satisfying
`section3MetricCostTable_isBipartiteMetric`). -/
theorem metricReducible_rsdLotteryEntry_scaledExpectedSC :
    MetricReducible encRsdQuery encMetricCostTable encNat encNat rsdLotteryEntry scaledExpectedSC :=
  ⟨fun q ↦ section3MetricCostTable q.1, section3ExtractSC,
    computableInPolyTime_section3MetricCostTable.comp'
      (ComputableInPolyTime.fst encProfileTable (encPair encNat encNat)),
    computableInPolyTime_section3ExtractSC,
    fun q ↦ (section3ExtractSC_spec q).symm⟩

end Papers.arxiv_2405_14316
