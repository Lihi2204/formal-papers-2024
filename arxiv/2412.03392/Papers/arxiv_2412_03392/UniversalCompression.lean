module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Zimand, "On one-way functions and
   the average time complexity of almost-optimal compression", arXiv:2412.03392,
   https://arxiv.org/abs/2412.03392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03392.UniversalDecoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Kolmogorov.Partrec
import CslibFrontier.Computability.Kolmogorov.PrefixFree
import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Almost-Optimal Compression (Theorem 3)

Proves Theorem 3 (`t:bau-zim`, `main.tex:182-188`) unconditionally under standard Lean axioms by
combining the explicit polynomial-time all-scales condenser (`AllScalesCondenser`), polynomial
evaluation fingerprints and online monotone peeling (`OnlinePeeling`), and the fixed prefix-free
partial recursive decoder (`UniversalDecoder`).

## Main definitions

* `Papers.arxiv_2412_03392.bzCap`, `bzBudget`, `bzELog`: compression parameter schedule.
* `Papers.arxiv_2412_03392.bzEncode`: seeded bit-string encoder for the universal compressor.
* `Papers.arxiv_2412_03392.bauwensZimandCompress`: strict PPT universal compressor.

## Main results

* `Papers.arxiv_2412_03392.bauwens_zimand_compress`: Theorem 3 (`t:bau-zim`, `main.tex:182-188`).
-/

public section

namespace Papers.arxiv_2412_03392

open Cslib Cslib.BitString Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Cslib.Probability Cslib.Probability.PMF
open Encodable Finset Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Compression parameter schedule and strict PPT encoder `bauwensZimandCompress` -/

/-- Fallback threshold `|x| + 2 * size |x| + 10` above which `selfDelimitingCode x` fits in `m`. -/
@[expose] def bzCap (x : List Bool) : ℕ :=
  x.length + 2 * x.length.size + 10

/-- Truncated unary budget `min (bzCap x) m`. -/
@[expose] def bzBudget (x : List Bool) (m : ℕ) : ℕ :=
  min (bzCap x) m

/-- Unary error exponent `max 1 (ε.den.size - ε.num.natAbs.size + 2)`. -/
@[expose] def bzELog (ε : ℚ) : ℕ :=
  max 1 (ε.den.size - ε.num.natAbs.size + 2)

private theorem add_five_sq_le_64_mul_two_pow (d : ℕ) : (d + 5) ^ 2 ≤ 64 * 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hlin : 2 * d + 11 ≤ (d + 5) ^ 2 := by nlinarith
    calc (d + 1 + 5) ^ 2 = (d + 5) ^ 2 + (2 * d + 11) := by ring
      _ ≤ (d + 5) ^ 2 + (d + 5) ^ 2 := Nat.add_le_add_left hlin _
      _ = 2 * (d + 5) ^ 2 := by ring
      _ ≤ 2 * (64 * 2 ^ d) := Nat.mul_le_mul_left 2 ih
      _ = 64 * 2 ^ (d + 1) := by rw [pow_succ']; ring

/-- Analytic bounds on `bzELog ε` for rational `0 < ε < 1`. -/
theorem bzELog_bounds {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ (-(bzELog ε : ℤ)) ≤ (ε : ℝ) ∧
      ((bzELog ε + 3 : ℕ) : ℝ) ≤ 7 * Real.logb 2 (1 / (ε : ℝ) + 2) ∧
      ((bzELog ε + 3 : ℕ) : ℝ) ^ 2 ≤ 128 / (ε : ℝ) := by
  have hnum_pos : 0 < ε.num := Rat.num_pos.mpr hε0
  have ha_pos : 0 < ε.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  have hb_pos : 0 < ε.den := ε.den_pos
  have hε_eq : (ε : ℝ) = (ε.num.natAbs : ℝ) / (ε.den : ℝ) := by
    rw [Rat.cast_def]
    have hnum_eq : (ε.num : ℝ) = (ε.num.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    rw [hnum_eq]
  have hab : ε.num.natAbs < ε.den := by
    have h1 : (ε.num.natAbs : ℝ) / (ε.den : ℝ) < 1 := by
      rw [← hε_eq]; exact_mod_cast hε1
    have h2 : (ε.num.natAbs : ℝ) < (ε.den : ℝ) :=
      (div_lt_one (by exact_mod_cast hb_pos)).mp h1
    exact_mod_cast h2
  have hsize_le : ε.num.natAbs.size ≤ ε.den.size := Nat.size_le_size hab.le
  have ha_size_pos : 0 < ε.num.natAbs.size := Nat.size_pos.mpr ha_pos
  have hb_size_pos : 1 ≤ ε.den.size := by omega
  have ha_ge : 2 ^ (ε.num.natAbs.size - 1) ≤ ε.num.natAbs := by
    have h := Nat.size_le.not.mp (show ¬ ε.num.natAbs.size ≤ ε.num.natAbs.size - 1 by omega)
    omega
  have ha_lt : ε.num.natAbs < 2 ^ ε.num.natAbs.size := Nat.lt_size_self _
  have hb_ge : 2 ^ (ε.den.size - 1) ≤ ε.den := by
    have h := Nat.size_le.not.mp (show ¬ ε.den.size ≤ ε.den.size - 1 by omega)
    omega
  have hb_lt : ε.den < 2 ^ ε.den.size := Nat.lt_size_self _
  set d := ε.den.size - ε.num.natAbs.size
  have heLog_eq : bzELog ε = d + 2 := by
    unfold bzELog; omega
  have hpow_le : (2 : ℝ) ^ (-(bzELog ε : ℤ)) ≤ (ε : ℝ) := by
    rw [heLog_eq, zpow_neg, zpow_natCast, hε_eq, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by exact_mod_cast hb_pos), one_mul]
    have hnat : ε.den ≤ ε.num.natAbs * 2 ^ (d + 2) := by
      have hexp : ε.den.size ≤ (ε.num.natAbs.size - 1) + (d + 2) := by omega
      calc ε.den ≤ 2 ^ ε.den.size := hb_lt.le
        _ ≤ 2 ^ ((ε.num.natAbs.size - 1) + (d + 2)) := Nat.pow_le_pow_right (by decide) hexp
        _ = 2 ^ (ε.num.natAbs.size - 1) * 2 ^ (d + 2) := pow_add 2 _ _
        _ ≤ ε.num.natAbs * 2 ^ (d + 2) := Nat.mul_le_mul_right _ ha_ge
    exact_mod_cast hnat
  have hinv_ge : (2 : ℝ) ^ d ≤ 2 / (ε : ℝ) := by
    rw [hε_eq, div_div_eq_mul_div, le_div_iff₀ (by exact_mod_cast ha_pos)]
    have hnat : 2 ^ d * ε.num.natAbs ≤ 2 * ε.den := by
      have hexp : d + ε.num.natAbs.size = 1 + (ε.den.size - 1) := by omega
      calc 2 ^ d * ε.num.natAbs ≤ 2 ^ d * 2 ^ ε.num.natAbs.size :=
            Nat.mul_le_mul_left _ ha_lt.le
        _ = 2 ^ (d + ε.num.natAbs.size) := (pow_add 2 _ _).symm
        _ = 2 ^ (1 + (ε.den.size - 1)) := by rw [hexp]
        _ = 2 * 2 ^ (ε.den.size - 1) := by rw [pow_add, pow_one]
        _ ≤ 2 * ε.den := Nat.mul_le_mul_left 2 hb_ge
    exact_mod_cast hnat
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  have hlog_ge1 : 1 ≤ Real.logb 2 (1 / (ε : ℝ) + 2) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (1 / (ε : ℝ) + 2) :=
          Real.logb_le_logb_of_le one_lt_two two_pos (by linarith [div_pos one_pos hεr])
  have hlog_bound : ((bzELog ε + 3 : ℕ) : ℝ) ≤ 7 * Real.logb 2 (1 / (ε : ℝ) + 2) := by
    have hd_log : (d : ℝ) ≤ Real.logb 2 (1 / (ε : ℝ) + 2) + 1 := by
      have h2eq : 2 * (1 / (ε : ℝ) + 2) = 2 / (ε : ℝ) + 4 := by ring
      have h2d : (2 : ℝ) ^ d ≤ 2 * (1 / (ε : ℝ) + 2) := by linarith [hinv_ge]
      have hle := Real.logb_le_logb_of_le one_lt_two (by positivity) h2d
      have hne : 1 / (ε : ℝ) + 2 ≠ 0 := by positivity
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Real.logb_mul two_ne_zero hne, Real.logb_self_eq_one one_lt_two] at hle
      linarith
    rw [heLog_eq]
    push_cast
    linarith
  have hsq_bound : ((bzELog ε + 3 : ℕ) : ℝ) ^ 2 ≤ 128 / (ε : ℝ) := by
    rw [heLog_eq]
    have hnat : ((d + 5 : ℕ) : ℝ) ^ 2 ≤ 64 * (2 : ℝ) ^ d := by
      exact_mod_cast add_five_sq_le_64_mul_two_pow d
    have h5 : ((d + 2 + 3 : ℕ) : ℝ) = ((d + 5 : ℕ) : ℝ) := by norm_cast
    rw [h5]
    calc ((d + 5 : ℕ) : ℝ) ^ 2 ≤ 64 * (2 : ℝ) ^ d := hnat
      _ ≤ 64 * (2 / (ε : ℝ)) := by gcongr
      _ = 128 / (ε : ℝ) := by ring
  exact ⟨hpow_le, hlog_bound, hsq_bound⟩

/-- Deterministic seeded encoding used in the main branch of `bauwensZimandCompress`. -/
@[expose] def bzEncode (hdr : List Bool) (p : List Bool × (ℕ × ℚ)) (coins : List Bool) :
    List Bool :=
  let x := p.1
  let n := x.length
  let m_u := bzBudget x p.2.1
  let eLog := bzELog p.2.2
  let d_c := allScalesSeedLen n m_u (eLog + 3)
  let s := coins.take d_c
  let α := coins.drop d_c
  let v := allScalesCondBits n m_u (eLog + 3) x s
  let fp := polyFPBits (fpLimb (bzFPNeed n m_u eLog)) x α
  hdr ++ (true :: (selfDelimitingCode n.bits ++ selfDelimitingCode m_u.bits ++
    selfDelimitingCode eLog.bits ++ s ++ v ++ α ++ fp))

/-- Probabilistic polynomial-time universal compressor parameterized by decoder prefix `hdr`. -/
@[expose] noncomputable def bauwensZimandCompress (hdr : List Bool) (p : List Bool × (ℕ × ℚ)) :
    ProbComp (List Bool) :=
  if 1 ≤ p.2.2 ∨ p.2.2 ≤ 0 then
    pure []
  else if bzCap p.1 ≤ p.2.1 then
    pure (hdr ++ (false :: selfDelimitingCode p.1))
  else
    let n := p.1.length
    let m_u := bzBudget p.1 p.2.1
    let eLog := bzELog p.2.2
    let d_c := allScalesSeedLen n m_u (eLog + 3)
    let w_fp := fpWidth (bzFPNeed n m_u eLog)
    (fun coins => bzEncode hdr p coins) <$> BitString.sampleList (d_c + w_fp)

section PolyTime

attribute [local irreducible] allScalesSeedLen allScalesLoss allScalesCondBits
  fpLimb fpWidth polyFPBits

private theorem computableInPolyTime_selfDelimitingCode :
    ComputableInPolyTime selfDelimitingCode encBits encBits := by
  unfold selfDelimitingCode
  have hlenU : ComputableInPolyTime (fun p : List Bool => p.length) encBits encUnary :=
    length_bits
  have hlenB : ComputableInPolyTime (fun p : List Bool => p.length) encBits encNat :=
    unary_to_binary.comp hlenU
  have hsize : ComputableInPolyTime (fun p : List Bool => p.length.size) encBits encUnary :=
    binary_size.comp hlenB
  have hbits : ComputableInPolyTime (fun p : List Bool => p.length.bits) encBits encBits :=
    natBits.comp hlenB
  have hrep : ComputableInPolyTime (fun p : List Bool => List.replicate p.length.size true)
      encBits encBits := (bitsReplicate true).comp hsize
  have htail : ComputableInPolyTime (fun p : List Bool => [false] ++ (p.length.bits ++ p))
      encBits encBits :=
    bitsAppend (const [false]) (bitsAppend hbits (by fun_prop))
  simpa only [Function.comp_def, List.cons_append, List.nil_append] using bitsAppend hrep htail

private theorem computableInPolyTime_bzCap :
    ComputableInPolyTime bzCap encBits encUnary := by
  unfold bzCap
  have hlenU : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    length_bits
  have hsize : ComputableInPolyTime (fun x : List Bool => x.length.size) encBits encUnary :=
    binary_size.comp (unary_to_binary.comp hlenU)
  exact unary_add' (unary_add' hlenU (unary_mul' (const 2) hsize)) (const 10)

private theorem computableInPolyTime_bzBudget :
    ComputableInPolyTime (fun p : List Bool × ℕ => bzBudget p.1 p.2)
      (encPair encBits encNat) encUnary := by
  unfold bzBudget
  exact binary_min_unary' (computableInPolyTime_bzCap.comp (fst encBits encNat))
    (snd encBits encNat)

private theorem computableInPolyTime_bzELog :
    ComputableInPolyTime bzELog encRat encUnary := by
  unfold bzELog
  have hden : ComputableInPolyTime (fun ε : ℚ => ε.den.size) encRat encUnary :=
    binary_size.comp rat_den
  have hnum : ComputableInPolyTime (fun ε : ℚ => ε.num.natAbs.size) encRat encUnary :=
    binary_size.comp (intBin_natAbs.comp rat_num)
  exact unary_max.comp ((const 1).prod (unary_add' (unary_sub' hden hnum) (const 2)))

private theorem computableInPolyTime_bzFPNeed :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => bzFPNeed p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  simp_rw [bzFPNeed_eq_add]
  set encP := encPair (encPair encUnary encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary :=
    (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary :=
    (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  have he : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary :=
    snd (encPair encUnary encUnary) encUnary
  have hloss : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => allScalesLoss p.1.1 p.1.2 (p.2 + 3))
      encP encUnary :=
    computableInPolyTime_allScalesLoss.comp ((hn.prod hm).prod (unary_add' he (const 3)))
  have hcm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => Nat.clog 2 (p.1.2 + 2))
      encP encUnary := (unary_clog_const 2).comp (unary_add' hm (const 2))
  have hcn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => Nat.clog 2 (p.1.1 + 2))
      encP encUnary := (unary_clog_const 2).comp (unary_add' hn (const 2))
  exact unary_add' (unary_add' (unary_add' (unary_add' hloss hcm) hcn)
    (unary_mul' (const 2) he)) (const 10)

attribute [local irreducible] bzCap bzBudget bzELog bzFPNeed selfDelimitingCode

private theorem isPPTOn_bauwensZimandCompress (hdr : List Bool) :
    IsPPTOn (encPair encBits (encPair encNat encRat)) encBits (bauwensZimandCompress hdr) := by
  unfold bauwensZimandCompress
  set encIn := encPair encBits (encPair encNat encRat)
  have hx : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => p.1) encIn encBits :=
    fst encBits (encPair encNat encRat)
  have hm : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => p.2.1) encIn encNat :=
    (fst encNat encRat).comp (snd encBits (encPair encNat encRat))
  have hε : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => p.2.2) encIn encRat :=
    (snd encNat encRat).comp (snd encBits (encPair encNat encRat))
  have hcond1 : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℚ) => decide (1 ≤ p.2.2 ∨ p.2.2 ≤ 0)) encIn encBool := by
    have ha : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => decide (1 ≤ p.2.2))
        encIn encBool := rat_le' (const (1 : ℚ)) hε
    have hb : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => decide (p.2.2 ≤ 0))
        encIn encBool := rat_le' hε (const (0 : ℚ))
    have hor : ComputableInPolyTime (fun b : Bool × Bool => b.1 || b.2)
        (encPair encBool encBool) encBool := of_finite _
    convert hor.comp (ha.prod hb) using 1
    funext p
    simp only [Function.comp_def]
    by_cases h1 : 1 ≤ p.2.2 <;> by_cases h2 : p.2.2 ≤ 0 <;> simp [h1, h2]
  refine IsPPTOn.ite hcond1 ((const ([] : List Bool)).isPPTOn) ?_
  have hcond2 : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => decide (bzCap p.1 ≤ p.2.1))
      encIn encBool := by
    have hcapB : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => bzCap p.1) encIn encNat :=
      unary_to_binary.comp (computableInPolyTime_bzCap.comp hx)
    have hlt : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => decide (p.2.1 < bzCap p.1))
        encIn encBool := binary_lt' hm hcapB
    have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := of_finite _
    convert hnot.comp hlt using 1
    funext p
    simp only [Function.comp_def]
    by_cases h : bzCap p.1 ≤ p.2.1
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hfallback : IsPPTOn encIn encBits
      (fun p => pure (hdr ++ (false :: selfDelimitingCode p.1))) := by
    have hf : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) =>
        hdr ++ ([false] ++ selfDelimitingCode p.1)) encIn encBits :=
      bitsAppend (const hdr)
        (bitsAppend (const [false]) (computableInPolyTime_selfDelimitingCode.comp hx))
    simpa only [List.cons_append, List.nil_append] using hf.isPPTOn
  refine IsPPTOn.ite hcond2 hfallback ?_
  have hn : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => p.1.length) encIn encUnary :=
    length_bits.comp hx
  have hmu : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => bzBudget p.1 p.2.1)
      encIn encUnary := computableInPolyTime_bzBudget.comp (hx.prod hm)
  have heLog : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => bzELog p.2.2)
      encIn encUnary := computableInPolyTime_bzELog.comp hε
  have heLog3 : ComputableInPolyTime (fun p : List Bool × (ℕ × ℚ) => bzELog p.2.2 + 3)
      encIn encUnary := unary_add' heLog (const 3)
  have hdc : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℚ) => allScalesSeedLen p.1.length (bzBudget p.1 p.2.1)
        (bzELog p.2.2 + 3)) encIn encUnary :=
    computableInPolyTime_allScalesSeedLen.comp ((hn.prod hmu).prod heLog3)
  have hneed : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℚ) => bzFPNeed p.1.length (bzBudget p.1 p.2.1) (bzELog p.2.2))
      encIn encUnary :=
    computableInPolyTime_bzFPNeed.comp ((hn.prod hmu).prod heLog)
  have hwfp : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℚ) => fpWidth (bzFPNeed p.1.length (bzBudget p.1 p.2.1)
        (bzELog p.2.2))) encIn encUnary :=
    computableInPolyTime_fpWidth.comp hneed
  have hcount : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℚ) =>
        allScalesSeedLen p.1.length (bzBudget p.1 p.2.1) (bzELog p.2.2 + 3) +
          fpWidth (bzFPNeed p.1.length (bzBudget p.1 p.2.1) (bzELog p.2.2)))
      encIn encUnary := unary_add' hdc hwfp
  have hbzEnc : ComputableInPolyTime (fun q : (List Bool × (ℕ × ℚ)) × List Bool =>
      bzEncode hdr q.1 q.2) (encPair encIn encBits) encBits := by
    unfold bzEncode
    set encQ := encPair encIn encBits
    have hp : ComputableInPolyTime (fun q : (List Bool × (ℕ × ℚ)) × List Bool => q.1)
        encQ encIn := fst encIn encBits
    have hcoins : ComputableInPolyTime (fun q : (List Bool × (ℕ × ℚ)) × List Bool => q.2)
        encQ encBits := snd encIn encBits
    have hxQ : ComputableInPolyTime (fun q : (List Bool × (ℕ × ℚ)) × List Bool => q.1.1)
        encQ encBits := hx.comp hp
    have hnQ : ComputableInPolyTime (fun q : (List Bool × (ℕ × ℚ)) × List Bool => q.1.1.length)
        encQ encUnary := hn.comp hp
    have hmuQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool => bzBudget q.1.1 q.1.2.1)
        encQ encUnary := hmu.comp hp
    have heQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool => bzELog q.1.2.2)
        encQ encUnary := heLog.comp hp
    have he3Q : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool => bzELog q.1.2.2 + 3)
        encQ encUnary := heLog3.comp hp
    have hdcQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool =>
          allScalesSeedLen q.1.1.length (bzBudget q.1.1 q.1.2.1) (bzELog q.1.2.2 + 3))
        encQ encUnary := hdc.comp hp
    have hneedQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool =>
          bzFPNeed q.1.1.length (bzBudget q.1.1 q.1.2.1) (bzELog q.1.2.2))
        encQ encUnary := hneed.comp hp
    have hsQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool =>
          q.2.take (allScalesSeedLen q.1.1.length (bzBudget q.1.1 q.1.2.1) (bzELog q.1.2.2 + 3)))
        encQ encBits := bitsTakeWithInput hcoins hdcQ
    have hαQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool =>
          q.2.drop (allScalesSeedLen q.1.1.length (bzBudget q.1.1 q.1.2.1) (bzELog q.1.2.2 + 3)))
        encQ encBits := bitsDropWithInput hcoins hdcQ
    have hvQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool =>
          allScalesCondBits q.1.1.length (bzBudget q.1.1 q.1.2.1) (bzELog q.1.2.2 + 3) q.1.1
            (q.2.take (allScalesSeedLen q.1.1.length (bzBudget q.1.1 q.1.2.1)
              (bzELog q.1.2.2 + 3))))
        encQ encBits := by
      simpa only [Function.comp_def] using
        computableInPolyTime_allScalesCondBits.comp
          (((hnQ.prod hmuQ).prod he3Q).prod (hxQ.prod hsQ))
    have hfpQ : ComputableInPolyTime
        (fun q : (List Bool × (ℕ × ℚ)) × List Bool =>
          polyFPBits (fpLimb (bzFPNeed q.1.1.length (bzBudget q.1.1 q.1.2.1) (bzELog q.1.2.2)))
            q.1.1
            (q.2.drop (allScalesSeedLen q.1.1.length (bzBudget q.1.1 q.1.2.1)
              (bzELog q.1.2.2 + 3))))
        encQ encBits := by
      simpa only [Function.comp_def] using
        computableInPolyTime_polyFPBits.comp
          ((computableInPolyTime_fpLimb.comp hneedQ).prod (hxQ.prod hαQ))
    have hsd (f : (List Bool × (ℕ × ℚ)) × List Bool → ℕ)
        (hf : ComputableInPolyTime f encQ encUnary) :
        ComputableInPolyTime (fun q => selfDelimitingCode (f q).bits) encQ encBits :=
      computableInPolyTime_selfDelimitingCode.comp (natBits.comp (unary_to_binary.comp hf))
    have hbody := bitsAppend (const hdr) (bitsAppend (const [true])
      (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend
        (hsd _ hnQ) (hsd _ hmuQ)) (hsd _ heQ)) hsQ) hvQ) hαQ) hfpQ))
    simpa only [List.cons_append, List.nil_append] using hbody
  exact IsPPTOn.of_seeded hcount hbzEnc

end PolyTime

/-! ### 2. Theorem 3 (`t:bau-zim`, `main.tex:182-188`) -/

private theorem toOuterMeasure_bind_uniformOfFintype_prod {a b : ℕ}
    (S : Set (BitString a × BitString b)) [DecidablePred (· ∈ S)] :
    (((PMF.uniformOfFintype (BitString a)).bind fun s =>
      (PMF.uniformOfFintype (BitString b)).map fun α => (s, α)).toOuterMeasure S).toReal =
    ((Finset.univ.filter fun p : BitString a × BitString b => p ∈ S).card : ℝ) /
      (2 : ℝ) ^ (a + b) := by
  have hpair :
      ((PMF.uniformOfFintype (BitString a)).bind fun s =>
        (PMF.uniformOfFintype (BitString b)).map fun α => (s, α)) =
      PMF.uniformOfFintype (BitString a × BitString b) := by
    ext ⟨s, α⟩
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [tsum_eq_single s (fun s' hs' => by
      have h0 : ∑' a' : BitString b,
          (if (s, α) = (s', a') then ((2 ^ b : ℕ) : ENNReal)⁻¹ else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun a' => ?_
        have : (s, α) ≠ (s', a') := fun h => hs' (congrArg Prod.fst h).symm
        simp [this]
      rw [h0, mul_zero])]
    rw [tsum_eq_single α (fun a' ha' => by
      have : (s, α) ≠ (s, a') := fun h => ha' (congrArg Prod.snd h).symm
      simp [this])]
    simp only [↓reduceIte, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  have hS : S = ((Finset.univ.filter fun p : BitString a × BitString b => p ∈ S) : Set _) := by
    ext p; simp
  rw [hpair]
  conv_lhs => rw [hS]
  rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have hsum :
      ∑ p ∈ Finset.univ.filter (fun p : BitString a × BitString b => p ∈ S),
        (PMF.uniformOfFintype (BitString a × BitString b) p).toReal =
      ∑ _p ∈ Finset.univ.filter (fun p : BitString a × BitString b => p ∈ S),
        ((2 : ℝ) ^ (a + b))⁻¹ :=
    Finset.sum_congr rfl fun _ _ => by
      simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, pow_add]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem card_filter_prod_le_sum {a b : ℕ}
    {P : BitString a × BitString b → Prop} {Q : BitString (a + b) → Prop}
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ s α, P (s, α) → Q ((splitEquiv a b).symm (s, α))) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
  refine Finset.card_le_card_of_injOn (fun p => (splitEquiv a b).symm (p.1, p.2)) ?_ ?_
  · intro ⟨s, α⟩ hp
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h s α (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩)
  · intro _ _ _ _ heq
    exact (splitEquiv a b).symm.injective heq

private theorem take_ofFn_splitEquiv_symm {a b : ℕ} (s : BitString a) (α : BitString b) :
    (List.ofFn ((splitEquiv a b).symm (s, α))).take a = List.ofFn s := by
  rw [ofFn_splitEquiv_symm, List.take_left' (by simp)]

private theorem drop_ofFn_splitEquiv_symm {a b : ℕ} (s : BitString a) (α : BitString b) :
    (List.ofFn ((splitEquiv a b).symm (s, α))).drop a = List.ofFn α := by
  rw [ofFn_splitEquiv_symm, List.drop_left' (by simp)]

section MainProof

attribute [local irreducible] allScalesSeedLen allScalesLoss allScalesOutLen
  allScalesCondBits bzFPNeed fpExp fpWidth fpLimb polyFPBits peelRun enumK BitString.enumList

/-- **Theorem 3** (`t:bau-zim`, `main.tex:182-188`, Bauwens–Zimand universal compression):
there exists a strict probabilistic polynomial-time algorithm `compress` and a constant `c : ℕ`
such that for every binary string `x`, natural budget `m`, and rational `ε > 0`, every output `z`
in the support of `compress (x, m, ε)` has length at most
`m + c * log₂(m + 2) * (log₂(|x| + 2) + log₂(1 / ε + 2)²)` (and in particular at most
`m + c * log₂(m + 2) * log₂(|x| + 2) / ε`), and whenever `K x ≤ m`, `z` is a valid
`universalPrefixBits`-program for `x` with probability at least `1 - ε`. -/
theorem bauwens_zimand_compress :
    ∃ (compress : List Bool × (ℕ × ℚ) → ProbComp (List Bool)) (c : ℕ),
      IsPPTOn (encPair encBits (encPair encNat encRat)) encBits compress ∧
      ∀ (x : List Bool) (m : ℕ) (ε : ℚ), 0 < ε →
        (∀ z ∈ (ProbComp.eval (compress (x, m, ε))).support,
          (z.length : ℝ) ≤ (m : ℝ) +
            (c : ℝ) * Real.logb 2 ((m : ℝ) + 2) *
              (Real.logb 2 ((x.length : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2)) ∧
        (∀ z ∈ (ProbComp.eval (compress (x, m, ε))).support,
          (z.length : ℝ) ≤ (m : ℝ) +
            (c : ℝ) * Real.logb 2 ((m : ℝ) + 2) *
              Real.logb 2 ((x.length : ℝ) + 2) / (ε : ℝ)) ∧
        (K x ≤ m →
          1 - (ε : ℝ) ≤
            ((ProbComp.eval (compress (x, m, ε))).toOuterMeasure
              {z | universalPrefixBits.Produces z x}).toReal) := by
  classical
  obtain ⟨cU, hcU_raw⟩ := isPartrec_universalPrefix.exists_produces_iff
  have hcU : ∀ p k, universalPrefix.Produces p k ↔ k ∈ cU.eval (encode p) := by
    intro p k; rw [hcU_raw p k, ofCode_produces_iff]
  obtain ⟨cDec, hcDec⟩ := exists_bauwensZimandCode cU
  obtain ⟨C_as, hC_as⟩ := allScalesSeedLen_add_loss_le
  generalize hhdr : codeHeader cDec = hdr
  have hcDec' :
      ∀ p x, x ∈ bauwensZimandDecode cU p → universalPrefixBits.Produces (hdr ++ p) x := by
    rw [← hhdr]; exact hcDec
  set c : ℕ := 300 * (hdr.length + 260 + 13 * C_as)
  refine ⟨bauwensZimandCompress hdr, c, isPPTOn_bauwensZimandCompress hdr, ?_⟩
  intro x m ε hε0
  have hlogm_ge1 : 1 ≤ Real.logb 2 ((m : ℝ) + 2) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((m : ℝ) + 2) :=
          Real.logb_le_logb_of_le one_lt_two two_pos (by linarith)
  have hlogx_ge1 : 1 ≤ Real.logb 2 ((x.length : ℝ) + 2) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((x.length : ℝ) + 2) :=
          Real.logb_le_logb_of_le one_lt_two two_pos (by linarith)
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
  by_cases hε1 : 1 ≤ ε
  · have hcond1 : 1 ≤ ε ∨ ε ≤ 0 := Or.inl hε1
    have heval : ProbComp.eval (bauwensZimandCompress hdr (x, m, ε)) = PMF.pure [] := by
      simp [bauwensZimandCompress, hcond1]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [heval, PMF.mem_support_pure_iff] at hz
      subst hz
      simp only [List.length_nil, Nat.cast_zero]
      have hterm : 0 ≤ (c : ℝ) * Real.logb 2 ((m : ℝ) + 2) *
          (Real.logb 2 ((x.length : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2) := by
        positivity
      linarith
    · intro z hz
      rw [heval, PMF.mem_support_pure_iff] at hz
      subst hz
      simp only [List.length_nil, Nat.cast_zero]
      have hterm : 0 ≤ (c : ℝ) * Real.logb 2 ((m : ℝ) + 2) *
          Real.logb 2 ((x.length : ℝ) + 2) / (ε : ℝ) := by
        positivity
      linarith
    · intro _
      have h1 : (1 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε1
      have h0 : 0 ≤ ((ProbComp.eval (bauwensZimandCompress hdr (x, m, ε))).toOuterMeasure
          {z | universalPrefixBits.Produces z x}).toReal := ENNReal.toReal_nonneg
      linarith
  · push Not at hε1
    have hcond1 : ¬ (1 ≤ ε ∨ ε ≤ 0) := by push Not; exact ⟨hε1, hε0⟩
    by_cases hcap : bzCap x ≤ m
    · have heval : ProbComp.eval (bauwensZimandCompress hdr (x, m, ε)) =
          PMF.pure (hdr ++ (false :: selfDelimitingCode x)) := by
        simp [bauwensZimandCompress, hcond1, hcap]
      have hlen_le : (hdr ++ (false :: selfDelimitingCode x)).length ≤ m + hdr.length := by
        simp only [List.length_append, List.length_cons, length_selfDelimitingCode]
        unfold bzCap at hcap
        omega
      have hhdr_le_c : (hdr.length : ℝ) ≤ (c : ℝ) := by
        exact_mod_cast (show hdr.length ≤ c by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rw [heval, PMF.mem_support_pure_iff] at hz
        subst hz
        have h1 : ((hdr ++ (false :: selfDelimitingCode x)).length : ℝ) ≤
            (m : ℝ) + (hdr.length : ℝ) := by exact_mod_cast hlen_le
        have hsq : 0 ≤ (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2 := sq_nonneg _
        have hmul : 1 ≤ Real.logb 2 ((m : ℝ) + 2) *
            (Real.logb 2 ((x.length : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2) := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ Real.logb 2 ((m : ℝ) + 2) *
                  (Real.logb 2 ((x.length : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2) :=
              mul_le_mul hlogm_ge1 (by linarith) zero_le_one (by linarith)
        have h2 : (hdr.length : ℝ) ≤ (c : ℝ) * Real.logb 2 ((m : ℝ) + 2) *
            (Real.logb 2 ((x.length : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2) := by
          rw [mul_assoc]
          calc (hdr.length : ℝ) = (hdr.length : ℝ) * 1 := (mul_one _).symm
            _ ≤ (c : ℝ) * (Real.logb 2 ((m : ℝ) + 2) *
                  (Real.logb 2 ((x.length : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2)) :=
              mul_le_mul hhdr_le_c hmul zero_le_one (by positivity)
        linarith
      · intro z hz
        rw [heval, PMF.mem_support_pure_iff] at hz
        subst hz
        have h1 : ((hdr ++ (false :: selfDelimitingCode x)).length : ℝ) ≤
            (m : ℝ) + (hdr.length : ℝ) := by exact_mod_cast hlen_le
        have hε_le1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1.le
        have hprod1 : 1 ≤ Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((x.length : ℝ) + 2) := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((x.length : ℝ) + 2) :=
              mul_le_mul hlogm_ge1 hlogx_ge1 zero_le_one (by linarith)
        have hmul : 1 ≤ Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((x.length : ℝ) + 2) / (ε : ℝ) := by
          rw [le_div_iff₀ hεr]; linarith
        have h2 : (hdr.length : ℝ) ≤ (c : ℝ) * Real.logb 2 ((m : ℝ) + 2) *
            Real.logb 2 ((x.length : ℝ) + 2) / (ε : ℝ) := by
          rw [mul_div_assoc, mul_assoc]
          calc (hdr.length : ℝ) = (hdr.length : ℝ) * 1 := (mul_one _).symm
            _ ≤ (c : ℝ) * (Real.logb 2 ((m : ℝ) + 2) *
                  (Real.logb 2 ((x.length : ℝ) + 2) / (ε : ℝ))) := by
              rw [← mul_div_assoc]
              exact mul_le_mul hhdr_le_c hmul zero_le_one (by positivity)
        linarith
      · intro _
        rw [heval]
        have hprod : universalPrefixBits.Produces (hdr ++ (false :: selfDelimitingCode x)) x := by
          apply hcDec'
          rw [mem_bauwensZimandDecode_iff]
          exact ⟨0, by rw [bauwensZimandStep_false]; rfl⟩
        have hmeas : ((PMF.pure (hdr ++ (false :: selfDelimitingCode x))).toOuterMeasure
            {z | universalPrefixBits.Produces z x}).toReal = 1 := by
          rw [PMF.toOuterMeasure_pure_apply]
          have hmem : hdr ++ (false :: selfDelimitingCode x) ∈
              {z | universalPrefixBits.Produces z x} := hprod
          simp [hmem]
        rw [hmeas]
        linarith
    · push Not at hcap
      set n := x.length
      set eLog := bzELog ε
      have hbudget : bzBudget x m = m := by unfold bzBudget; omega
      have hm_le_4n : m ≤ 4 * n + 20 := by
        have hsz := nat_size_le_self n
        have hcap' : m < n + 2 * n.size + 10 := hcap
        omega
      have heLog_ge1 : 1 ≤ eLog := by unfold eLog bzELog; omega
      have heLog3_ge1 : 1 ≤ eLog + 3 := by omega
      set d_c := allScalesSeedLen n m (eLog + 3)
      set need := bzFPNeed n m eLog
      set w_fp := fpWidth need
      have heval : ProbComp.eval (bauwensZimandCompress hdr (x, m, ε)) =
          (BitString.uniformList (d_c + w_fp)).map (bzEncode hdr (x, m, ε)) := by
        simp [bauwensZimandCompress, hcond1, not_le.mpr hcap, hbudget, ProbComp.eval_map,
          BitString.eval_sampleList, d_c, w_fp, need, eLog, n]
      obtain ⟨hpow_ε, heLog_log, heLog_sq⟩ := bzELog_bounds hε0 hε1
      have hlen_nat : ∀ coins ∈ (BitString.uniformList (d_c + w_fp)).support,
          (bzEncode hdr (x, m, ε) coins).length ≤
            m + (hdr.length + 260 + 13 * C_as) *
              (Nat.clog 2 (m + 2) * (Nat.clog 2 (n + 2) + (eLog + 3) ^ 2)) := by
        intro coins hcoins
        have hclen : coins.length = d_c + w_fp :=
          BitString.length_of_mem_support_uniformList hcoins
        have hslen : (coins.take d_c).length = d_c := by simp [hclen]
        have hαlen : (coins.drop d_c).length = w_fp := by simp [hclen]
        have hvlen : (allScalesCondBits n m (eLog + 3) x (coins.take d_c)).length ≤ m :=
          length_allScalesCondBits n m (eLog + 3) x (coins.take d_c)
        have hfplen : (polyFPBits (fpLimb need) x (coins.drop d_c)).length = w_fp := by
          rw [length_polyFPBits (one_le_fpLimb need), fpLimb_eq_three_pow]
          exact (fpWidth_eq_two_mul_three_pow need).symm
        have hsd_n : (selfDelimitingCode n.bits).length ≤ 3 * Nat.clog 2 (n + 2) + 1 := by
          rw [length_selfDelimitingCode, Nat.size_eq_bits_len]
          have h1 := nat_size_le_clog_add_two n
          have h2 := nat_size_le_self n.size
          omega
        have hsd_m : (selfDelimitingCode m.bits).length ≤ 3 * Nat.clog 2 (m + 2) + 1 := by
          rw [length_selfDelimitingCode, Nat.size_eq_bits_len]
          have h1 := nat_size_le_clog_add_two m
          have h2 := nat_size_le_self m.size
          omega
        have hsd_e : (selfDelimitingCode eLog.bits).length ≤ 3 * (eLog + 3) + 1 := by
          rw [length_selfDelimitingCode, Nat.size_eq_bits_len]
          have h1 := nat_size_le_self eLog
          have h2 := nat_size_le_self eLog.size
          omega
        have hw_le : w_fp ≤ 6 * need + 6 := fpWidth_le need
        have has_le := hC_as n m (eLog + 3) heLog3_ge1 hm_le_4n
        set M := Nat.clog 2 (m + 2)
        set L := Nat.clog 2 (n + 2)
        have hM1 : 1 ≤ M := Nat.clog_pos (by decide) (by omega)
        have hL1 : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
        have hE1 : eLog + 3 ≤ (eLog + 3) ^ 2 := Nat.le_self_pow (by decide) _
        have h1_le : 1 ≤ M * (L + (eLog + 3) ^ 2) := Nat.mul_pos hM1 (by omega)
        have hM_le : M ≤ M * (L + (eLog + 3) ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
        have hL_le : L ≤ M * (L + (eLog + 3) ^ 2) :=
          (by omega : L ≤ L + (eLog + 3) ^ 2).trans (Nat.le_mul_of_pos_left _ hM1)
        have hE_le : eLog + 3 ≤ M * (L + (eLog + 3) ^ 2) :=
          (hE1.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hM1)
        have henc_len : (bzEncode hdr (x, m, ε) coins).length =
            hdr.length + 1 + (selfDelimitingCode n.bits).length +
              (selfDelimitingCode m.bits).length + (selfDelimitingCode eLog.bits).length +
              d_c + (allScalesCondBits n m (eLog + 3) x (coins.take d_c)).length +
              w_fp + (polyFPBits (fpLimb need) x (coins.drop d_c)).length := by
          unfold bzEncode
          simp only [hbudget, List.length_append, List.length_cons, hslen, hαlen,
            d_c, eLog, n, need, w_fp]
          omega
        rw [henc_len, hfplen]
        have hneed_eq : need = allScalesLoss n m (eLog + 3) + M + L + 2 * eLog + 10 :=
          bzFPNeed_eq_add n m eLog
        have h13 : d_c + 12 * allScalesLoss n m (eLog + 3) ≤
            13 * (C_as * (M * (L + (eLog + 3) ^ 2))) := by
          have := has_le
          change d_c + allScalesLoss n m (eLog + 3) ≤ _ at this
          omega
        have hA : hdr.length + 136 ≤ (hdr.length + 136) * (M * (L + (eLog + 3) ^ 2)) :=
          Nat.le_mul_of_pos_right _ h1_le
        have hcomb : hdr.length + 1 + (3 * L + 1) + (3 * M + 1) + (3 * (eLog + 3) + 1) +
            d_c + 2 * (6 * (allScalesLoss n m (eLog + 3) + M + L + 2 * eLog + 10) + 6) ≤
            (hdr.length + 260 + 13 * C_as) * (M * (L + (eLog + 3) ^ 2)) := by
          have h1 : hdr.length + 1 + (3 * L + 1) + (3 * M + 1) + (3 * (eLog + 3) + 1) +
              d_c + 2 * (6 * (allScalesLoss n m (eLog + 3) + M + L + 2 * eLog + 10) + 6) ≤
              (hdr.length + 136) + (15 * M + 15 * L + 39 * (eLog + 3)) +
                (d_c + 12 * allScalesLoss n m (eLog + 3)) := by omega
          have h2 : (hdr.length + 136) + (15 * M + 15 * L + 39 * (eLog + 3)) +
              (d_c + 12 * allScalesLoss n m (eLog + 3)) ≤
              (hdr.length + 136) * (M * (L + (eLog + 3) ^ 2)) +
                69 * (M * (L + (eLog + 3) ^ 2)) +
                13 * (C_as * (M * (L + (eLog + 3) ^ 2))) := by omega
          have h3 : (hdr.length + 136) * (M * (L + (eLog + 3) ^ 2)) +
              69 * (M * (L + (eLog + 3) ^ 2)) +
              13 * (C_as * (M * (L + (eLog + 3) ^ 2))) ≤
              (hdr.length + 260 + 13 * C_as) * (M * (L + (eLog + 3) ^ 2)) := by
            have heq : (hdr.length + 136) * (M * (L + (eLog + 3) ^ 2)) +
                69 * (M * (L + (eLog + 3) ^ 2)) +
                13 * (C_as * (M * (L + (eLog + 3) ^ 2))) =
                (hdr.length + 205 + 13 * C_as) * (M * (L + (eLog + 3) ^ 2)) := by ring
            rw [heq]
            exact Nat.mul_le_mul_right _ (by omega)
          exact h1.trans (h2.trans h3)
        omega
      have hM_real := clog_add_two_le_two_mul_logb m
      have hL_real := clog_add_two_le_two_mul_logb n
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rw [heval, PMF.mem_support_map_iff] at hz
        obtain ⟨coins, hcoins, rfl⟩ := hz
        have hnat : ((bzEncode hdr (x, m, ε) coins).length : ℝ) ≤
            (m : ℝ) + ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) *
              ((Nat.clog 2 (m + 2) : ℝ) *
                ((Nat.clog 2 (n + 2) : ℝ) + ((eLog + 3 : ℕ) : ℝ) ^ 2)) := by
          exact_mod_cast hlen_nat coins hcoins
        have hsq : ((eLog + 3 : ℕ) : ℝ) ^ 2 ≤ 49 * (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2 := by
          have h0 : (0 : ℝ) ≤ ((eLog + 3 : ℕ) : ℝ) := by positivity
          calc ((eLog + 3 : ℕ) : ℝ) ^ 2
              ≤ (7 * Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2 :=
                pow_le_pow_left₀ h0 heLog_log 2
            _ = 49 * (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2 := by ring
        have hsum : (Nat.clog 2 (n + 2) : ℝ) + ((eLog + 3 : ℕ) : ℝ) ^ 2 ≤
            49 * (Real.logb 2 ((n : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2) := by
          linarith
        have hprod : (Nat.clog 2 (m + 2) : ℝ) *
            ((Nat.clog 2 (n + 2) : ℝ) + ((eLog + 3 : ℕ) : ℝ) ^ 2) ≤
            300 * Real.logb 2 ((m : ℝ) + 2) *
              (Real.logb 2 ((n : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2) := by
          have h1 := mul_le_mul hM_real hsum (by positivity) (by positivity)
          have h2 : (2 * Real.logb 2 ((m : ℝ) + 2)) *
              (49 * (Real.logb 2 ((n : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2)) =
              98 * (Real.logb 2 ((m : ℝ) + 2) *
                (Real.logb 2 ((n : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2)) := by ring
          have hnn : 0 ≤ Real.logb 2 ((m : ℝ) + 2) *
              (Real.logb 2 ((n : ℝ) + 2) + (Real.logb 2 (1 / (ε : ℝ) + 2)) ^ 2) := by positivity
          linarith
        have hc_eq : (c : ℝ) = 300 * ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) := by
          simp only [c]; push_cast; ring
        have hK0 : (0 : ℝ) ≤ ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hprod hK0
        rw [hc_eq]
        linarith
      · intro z hz
        rw [heval, PMF.mem_support_map_iff] at hz
        obtain ⟨coins, hcoins, rfl⟩ := hz
        have hnat : ((bzEncode hdr (x, m, ε) coins).length : ℝ) ≤
            (m : ℝ) + ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) *
              ((Nat.clog 2 (m + 2) : ℝ) *
                ((Nat.clog 2 (n + 2) : ℝ) + ((eLog + 3 : ℕ) : ℝ) ^ 2)) := by
          exact_mod_cast hlen_nat coins hcoins
        have hε_le1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1.le
        have hL_div : (Nat.clog 2 (n + 2) : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by
          have : 2 * Real.logb 2 ((n : ℝ) + 2) ≤ 2 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by
            rw [le_div_iff₀ hεr]
            have h0 : 0 ≤ 2 * Real.logb 2 ((n : ℝ) + 2) := by linarith
            calc 2 * Real.logb 2 ((n : ℝ) + 2) * (ε : ℝ)
                ≤ 2 * Real.logb 2 ((n : ℝ) + 2) * 1 := mul_le_mul_of_nonneg_left hε_le1 h0
              _ = 2 * Real.logb 2 ((n : ℝ) + 2) := mul_one _
          linarith
        have hE_div : ((eLog + 3 : ℕ) : ℝ) ^ 2 ≤ 128 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by
          have : 128 / (ε : ℝ) ≤ 128 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by
            rw [div_le_div_iff_of_pos_right hεr]; linarith
          linarith [heLog_sq]
        have hsum : (Nat.clog 2 (n + 2) : ℝ) + ((eLog + 3 : ℕ) : ℝ) ^ 2 ≤
            130 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by
          have hadd : 2 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) +
              128 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) =
              130 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by ring
          linarith
        have hprod : (Nat.clog 2 (m + 2) : ℝ) *
            ((Nat.clog 2 (n + 2) : ℝ) + ((eLog + 3 : ℕ) : ℝ) ^ 2) ≤
            300 * Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by
          have h1 := mul_le_mul hM_real hsum (by positivity) (by positivity)
          have h2 : (2 * Real.logb 2 ((m : ℝ) + 2)) *
              (130 * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ)) =
              260 * (Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ)) := by ring
          have hnn : 0 ≤ Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) := by
            positivity
          have h3 : 300 * Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) =
              300 * (Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ)) := by ring
          linarith
        have hc_eq : (c : ℝ) = 300 * ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) := by
          simp only [c]; push_cast; ring
        have hK0 : (0 : ℝ) ≤ ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hprod hK0
        rw [hc_eq]
        have hring : 300 * ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) *
            Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ) =
            ((hdr.length + 260 + 13 * C_as : ℕ) : ℝ) *
              (300 * Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2) / (ε : ℝ)) := by ring
        linarith
      · intro hxK
        rw [heval]
        obtain ⟨t₀, ht₀⟩ := enumK_complete hcU (rfl : x.length = n) hxK
        let xb : BitString n := fun i => x[i.1]'i.2
        have hxb : List.ofFn xb = x := by
          apply List.ext_getElem (by simp [n]); intro i hi hi'; simp [xb]
        have hseeds_nd : (BitString.enumList d_c).Nodup := by
          rw [BitString.enumList_eq_ofFn]
          exact List.nodup_ofFn.mpr fun i j h =>
            (BitString.equivFin d_c).symm.injective (List.ofFn_injective h)
        have hrec := peelRun_good_recovery
          (C := allScalesCond n m (eLog + 3))
          (Cbits := allScalesCondBits n m (eLog + 3))
          (hCbits := allScalesCondBits_ofFn n m (eLog + 3))
          (seeds := BitString.enumList d_c)
          (hseeds_nd := hseeds_nd)
          (hseeds_mem := fun _ => BitString.mem_enumList)
          (hcond := fun k hk src hsrc => isSource_allScalesCond heLog3_ge1 hk src hsrc)
          (hfp_width := bzFPNeed_satisfies_bound n m eLog)
          (hnodup := enumK_nodup cU n m t₀)
          (hcap := enumK_length_le hcU n m t₀)
          (hlen := fun y hy => (enumK_sound hcU n m t₀ y hy).1)
          (x := xb) (hx_mem := hxb.symm ▸ ht₀)
        let Good : Set (BitString d_c × BitString (2 * 3 ^ fpExp need)) :=
          {p | peelRun (allScalesCondBits n m (eLog + 3)) (polyFPBits (3 ^ fpExp need))
            (BitString.enumList d_c) m (2 ^ (allScalesLoss n m (eLog + 3) + eLog + 5)) eLog d_c
            (List.ofFn p.1) (List.ofFn (allScalesCond n m (eLog + 3) xb p.1))
            (List.ofFn p.2) (List.ofFn (polyFP (fpExp need) xb p.2)) (enumK cU n m t₀) =
              some (List.ofFn xb)}
        have hGood_meas :
            (((PMF.uniformOfFintype (BitString d_c)).bind fun s =>
              (PMF.uniformOfFintype (BitString (2 * 3 ^ fpExp need))).map fun α =>
                (s, α)).toOuterMeasure Good).toReal =
            ((Finset.univ.filter fun p : BitString d_c × BitString (2 * 3 ^ fpExp need) =>
              p ∈ Good).card : ℝ) / (2 : ℝ) ^ (d_c + 2 * 3 ^ fpExp need) :=
          toOuterMeasure_bind_uniformOfFintype_prod Good
        have hw_eq : w_fp = 2 * 3 ^ fpExp need := fpWidth_eq_two_mul_three_pow need
        have hlimb_eq : fpLimb need = 3 ^ fpExp need := fpLimb_eq_three_pow need
        rw [hw_eq, BitString.toOuterMeasure_map_uniformList_toReal]
        have hcard_ge :
            (Finset.univ.filter fun p : BitString d_c × BitString (2 * 3 ^ fpExp need) =>
              p ∈ Good).card ≤
            (Finset.univ.filter fun r : BitString (d_c + 2 * 3 ^ fpExp need) =>
              universalPrefixBits.Produces (bzEncode hdr (x, m, ε) (List.ofFn r)) x).card := by
          refine card_filter_prod_le_sum fun s α hgood => ?_
          have htake := take_ofFn_splitEquiv_symm s α
          have hdrop := drop_ofFn_splitEquiv_symm s α
          have hv_eq : allScalesCondBits n m (eLog + 3) x (List.ofFn s) =
              List.ofFn (allScalesCond n m (eLog + 3) xb s) := by
            rw [← hxb, allScalesCondBits_ofFn]
          have hfp_eq : polyFPBits (fpLimb need) x (List.ofFn α) =
              List.ofFn (polyFP (fpExp need) xb α) := by
            rw [← hxb, hlimb_eq]; exact polyFPBits_ofFn (fpExp need) xb α
          have henc_eq : bzEncode hdr (x, m, ε)
                (List.ofFn ((splitEquiv d_c (2 * 3 ^ fpExp need)).symm (s, α))) =
              hdr ++ (true :: (selfDelimitingCode n.bits ++ selfDelimitingCode m.bits ++
                selfDelimitingCode eLog.bits ++ List.ofFn s ++
                List.ofFn (allScalesCond n m (eLog + 3) xb s) ++
                List.ofFn α ++ List.ofFn (polyFP (fpExp need) xb α))) := by
            unfold bzEncode
            simp only [hbudget, htake, hdrop, hv_eq, hfp_eq, d_c, eLog, n, need]
          rw [henc_eq]
          apply hcDec'
          rw [mem_bauwensZimandDecode_iff]
          refine ⟨t₀, ?_⟩
          rw [bauwensZimandStep_true cU heLog_ge1 (by simp [d_c]) (by simp)
            (by simp [← hw_eq, w_fp, need]) (by simp [← hw_eq, w_fp, need]),
            fpLimb_eq_three_pow, ← hxb]
          exact hgood
        have hprob_ge : 1 - (2 : ℝ) ^ (-(eLog : ℤ)) ≤
            ((Finset.univ.filter fun r : BitString (d_c + 2 * 3 ^ fpExp need) =>
              universalPrefixBits.Produces (bzEncode hdr (x, m, ε) (List.ofFn r)) x).card : ℝ) /
              (2 : ℝ) ^ (d_c + 2 * 3 ^ fpExp need) := by
          calc 1 - (2 : ℝ) ^ (-(eLog : ℤ))
              ≤ (((PMF.uniformOfFintype (BitString d_c)).bind fun s =>
                  (PMF.uniformOfFintype (BitString (2 * 3 ^ fpExp need))).map fun α =>
                    (s, α)).toOuterMeasure Good).toReal := hrec
            _ = ((Finset.univ.filter fun p : BitString d_c × BitString (2 * 3 ^ fpExp need) =>
                  p ∈ Good).card : ℝ) / (2 : ℝ) ^ (d_c + 2 * 3 ^ fpExp need) := hGood_meas
            _ ≤ ((Finset.univ.filter fun r : BitString (d_c + 2 * 3 ^ fpExp need) =>
                  universalPrefixBits.Produces (bzEncode hdr (x, m, ε) (List.ofFn r)) x).card : ℝ) /
                  (2 : ℝ) ^ (d_c + 2 * 3 ^ fpExp need) := by gcongr
        have hmem_eq :
            (Finset.univ.filter fun r : BitString (d_c + 2 * 3 ^ fpExp need) =>
              bzEncode hdr (x, m, ε) (List.ofFn r) ∈ {z | universalPrefixBits.Produces z x}) =
            Finset.univ.filter fun r : BitString (d_c + 2 * 3 ^ fpExp need) =>
              universalPrefixBits.Produces (bzEncode hdr (x, m, ε) (List.ofFn r)) x := rfl
        rw [hmem_eq]
        linarith

end MainProof

end Papers.arxiv_2412_03392
