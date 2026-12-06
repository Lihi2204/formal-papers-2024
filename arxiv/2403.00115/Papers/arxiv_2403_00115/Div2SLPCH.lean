module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.ResidueSign
public import Papers.arxiv_2403_00115.Defs

import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.BoundedSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting Hierarchy Upper Bounds: `PosSLP ∈ CH` and `Div2SLP ∈ CH` (`lem:divslpinch`)

Unconditional proofs that `PosSLP ∈ CH` and `Div2SLP ∈ CH` using `CslibFrontier`'s counting
hierarchy and prime-window CRT circle approximation (`arXiv:2403.00115`, Lemma `lem:divslpinch`).
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity Turing.MultiTapeTM IntSLP

/-! ### Counting Hierarchy Upper Bounds: `PosSLP ∈ CH` and `Div2SLP ∈ CH` (`lem:divslpinch`) -/

/-- `IntegerResidueAccess` instance for `IntSLP.eval`, with magnitude exponent `2 ^ P.size`
and polynomial-time modular evaluator `IntSLP.evalMod`. -/
def intSLPResidueAccess : IntegerResidueAccess IntSLP.eval where
  magnitudeExponent P := 2 ^ P.size
  admissible _ p := 0 < p
  modulus_pos _ _ hp := hp
  residue q := q.1.evalMod q.2
  magnitude_le P := P.natAbs_eval_le
  residue_eq P p hp := by
    have h1 := P.evalMod_modEq hp
    have h2 := P.evalMod_lt hp
    rw [Int.ModEq] at h1
    rw [← h1, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem intSLPResidueAccess_inCountingFunction :
    intSLPResidueAccess.InCountingFunction 0 encIntSLP := by
  refine ⟨ComputableInPolyTime.binary_two_pow.comp IntSLP.computableInPolyTime_size, ?_⟩
  exact CountingFunction.of_polyTime IntSLP.computableInPolyTime_evalMod

/-- `IntSLP.eval.sign` lies in `CountingFunction 8 encIntSLP encIntBin`. -/
theorem intSLP_sign_mem_CountingFunction :
    (fun P : IntSLP => P.eval.sign) ∈ CountingFunction 8 encIntSLP encIntBin :=
  IntegerResidueAccess.sign_mem_CountingFunction IntSLP.decoderIntSLP intSLPResidueAccess
    intSLPResidueAccess_inCountingFunction (ComputableInPolyTime.const 2)
    (fun _ p hp => (Cslib.PrimeWindowSign.prime _ _ ⟨p, hp⟩).pos)

/-- **`PosSLP ∈ CH`** (Allender–Bürgisser–Kjeldgaard-Pedersen–Miltersen 2009):
follows directly from `intSLP_sign_mem_CountingFunction`. -/
theorem posSLP_mem_CH : PosSLP ∈ CH encIntSLP := by
  refine ⟨9, ?_⟩
  have hpos : (fun P : IntSLP => decide (0 < P.eval.sign)) ∈ CountingFunction 8 encIntSLP encBool :=
    CountingFunction.map intSLP_sign_mem_CountingFunction ComputableInPolyTime.intBin_isPos
  have hdec := CountingFunction.decision hpos
  convert hdec using 1
  ext P
  simp only [mem_PosSLP, Set.mem_ofPred_eq, decide_eq_true_eq, Int.sign_pos_iff]

/-- Helper: `CircleClose (1/1024)` separates `[0, 1/6)` from `(1/2, 7/12)` using `[1/4, 3/4]`. -/
private theorem circleClose_not_middle_of_lt_sixth {u v : ℚ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv6 : v < 1 / 6)
    (hclose : Cslib.CircleClose (1 / 1024) u v) :
    ¬ (1 / 4 ≤ u ∧ u ≤ 3 / 4) := by
  obtain ⟨z, hz⟩ := hclose
  rw [abs_lt] at hz
  have hz_range : z = 0 ∨ z = 1 := by
    have hlo : (-1 : ℚ) < (z : ℚ) := by linarith
    have hhi : (z : ℚ) < 2 := by linarith
    have h1 : (-1 : ℤ) < z := by exact_mod_cast hlo
    have h2 : z < 2 := by exact_mod_cast hhi
    omega
  rintro ⟨hlo, hhi⟩
  rcases hz_range with rfl | rfl <;> push_cast at hz <;> linarith

private theorem circleClose_middle_of_half_to_seven_twelfths {u v : ℚ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hvlo : 1 / 2 < v) (hvhi : v < 7 / 12)
    (hclose : Cslib.CircleClose (1 / 1024) u v) :
    1 / 4 ≤ u ∧ u ≤ 3 / 4 := by
  obtain ⟨z, hz⟩ := hclose
  rw [abs_lt] at hz
  have hz0 : z = 0 := by
    have hlo : (-1 : ℚ) < (z : ℚ) := by linarith
    have hhi : (z : ℚ) < 1 := by linarith
    have h1 : (-1 : ℤ) < z := by exact_mod_cast hlo
    have h2 : z < 1 := by exact_mod_cast hhi
    omega
  subst hz0
  push_cast at hz
  constructor <;> linarith

private def div2SLPAbsMod (q : ((IntSLP × ℕ) × ℕ) × ℕ) : ℕ :=
  if decide (q.1.1.1.eval < 0) then (q.2 - q.1.1.1.evalMod q.2) % q.2
  else q.1.1.1.evalMod q.2

private def div2SLPShiftRes (q : ((IntSLP × ℕ) × ℕ) × ℕ) : ℕ :=
  (div2SLPAbsMod q * powMod q.2 ((q.2 + 1) / 2) q.1.2) % q.2

private def div2SLPY (w : (IntSLP × ℕ) × ℕ) : ℕ :=
  Cslib.PrimeWindowSign.cutoff (2 ^ w.1.1.size) 2

private def div2SLPB (w : (IntSLP × ℕ) × ℕ) : ℕ :=
  (div2SLPY w).size + 10

private noncomputable def div2SLPNum (w : (IntSLP × ℕ) × ℕ) : ℕ :=
  residueWindowNumerator (div2SLPY w) 2 (div2SLPB w) (fun p => div2SLPShiftRes (w, p)) 0

private noncomputable def div2SLPStepOk (w : (IntSLP × ℕ) × ℕ) : Bool :=
  let twoB := 2 ^ div2SLPB w
  decide (w.2 = 0) || !(decide (twoB ≤ 4 * div2SLPNum w) && decide (4 * div2SLPNum w ≤ 3 * twoB))

private def div2SLPBound (p : IntSLP × ℕ) : ℕ :=
  min p.2 (2 ^ p.1.size) + 1

private noncomputable def div2SLPDecider (p : IntSLP × ℕ) : Bool :=
  decide (p.1.eval = 0) ||
    (decide (p.2 ≤ 2 ^ p.1.size) && decide (∀ j < div2SLPBound p, div2SLPStepOk (p, j) = true))

private theorem div2SLPShiftRes_mem_CountingFunction :
    div2SLPShiftRes ∈
      CountingFunction 8 (encPair (encPair (encPair encIntSLP encNat) encNat) encNat) encNat := by
  let encP := encPair encIntSLP encNat
  let encT := encPair encP encNat
  let encQ := encPair encT encNat
  have hfstT : ComputableInPolyTime (fun p : (IntSLP × ℕ) × ℕ => p.1.1) encT encIntSLP :=
    (ComputableInPolyTime.fst encIntSLP encNat).comp (ComputableInPolyTime.fst encP encNat)
  have hsignP : (fun p : (IntSLP × ℕ) × ℕ => p.1.1.eval.sign) ∈
      CountingFunction 8 encT encIntBin :=
    CountingFunction.preprocess (g := fun p : (IntSLP × ℕ) × ℕ => p.1.1)
      intSLP_sign_mem_CountingFunction hfstT
  have hnegP : (fun p : (IntSLP × ℕ) × ℕ => decide (p.1.1.eval < 0)) ∈
      CountingFunction 8 encT encBool := by
    have h := CountingFunction.map hsignP ComputableInPolyTime.intBin_isNeg
    convert h using 1
    funext p
    rcases lt_trichotomy p.1.1.eval 0 with hlt | heq | hgt
    · simp [Int.sign_eq_neg_one_of_neg hlt, hlt]
    · simp [heq]
    · simp [Int.sign_eq_one_of_pos hgt, not_lt.mpr hgt.le]
  have hfstQ : ComputableInPolyTime (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => q.1.1.1) encQ encIntSLP :=
    hfstT.comp (ComputableInPolyTime.fst encT encNat)
  have hsndQ : ComputableInPolyTime (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd encT encNat
  have hmodP : (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => q.1.1.1.evalMod q.2) ∈
      CountingFunction 8 encQ encNat :=
    CountingFunction.of_polyTime
      (IntSLP.computableInPolyTime_evalMod.comp (hfstQ.prod hsndQ))
  have hnegQ : (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => decide (q.1.1.1.eval < 0)) ∈
      CountingFunction 8 encQ encBool :=
    CountingFunction.preprocess (g := fun q : ((IntSLP × ℕ) × ℕ) × ℕ => q.1) hnegP
      (ComputableInPolyTime.fst encT encNat)
  have hp : (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => q.2) ∈ CountingFunction 8 encQ encNat :=
    CountingFunction.of_polyTime hsndQ
  have habsMod : div2SLPAbsMod ∈ CountingFunction 8 encQ encNat := by
    have hsub : (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => q.2 - q.1.1.1.evalMod q.2) ∈
        CountingFunction 8 encQ encNat :=
      CountingFunction.map (CountingFunction.prod hp hmodP)
        ((ComputableInPolyTime.fst encNat encNat).binary_sub'
          (ComputableInPolyTime.snd encNat encNat))
    have hnegMod : (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => (q.2 - q.1.1.1.evalMod q.2) % q.2) ∈
        CountingFunction 8 encQ encNat :=
      CountingFunction.nat_mod hsub hp
    exact CountingFunction.ite hnegQ hnegMod hmodP
  have hhalf : (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => (q.2 + 1) / 2) ∈
      CountingFunction 8 encQ encNat :=
    CountingFunction.of_polyTime
      ((hsndQ.binary_add' (ComputableInPolyTime.const 1)).binary_div'
        (ComputableInPolyTime.const 2))
  have hj : (fun q : ((IntSLP × ℕ) × ℕ) × ℕ => q.1.2) ∈ CountingFunction 8 encQ encNat :=
    CountingFunction.of_polyTime
      ((ComputableInPolyTime.snd encP encNat).comp (ComputableInPolyTime.fst encT encNat))
  exact CountingFunction.nat_mod
    (CountingFunction.nat_mul habsMod (CountingFunction.powMod hp hhalf hj)) hp

private theorem div2SLPNum_mem_CountingFunction :
    div2SLPNum ∈ CountingFunction 9 (encPair (encPair encIntSLP encNat) encNat) encNat := by
  let encP := encPair encIntSLP encNat
  let encT := encPair encP encNat
  have hfstT : ComputableInPolyTime (fun p : (IntSLP × ℕ) × ℕ => p.1.1) encT encIntSLP :=
    (ComputableInPolyTime.fst encIntSLP encNat).comp (ComputableInPolyTime.fst encP encNat)
  have hmExp : ComputableInPolyTime (fun w : (IntSLP × ℕ) × ℕ => 2 ^ w.1.1.size) encT encNat :=
    ComputableInPolyTime.binary_two_pow.comp (IntSLP.computableInPolyTime_size.comp hfstT)
  have hYfn : ComputableInPolyTime div2SLPY encT encNat :=
    Cslib.PrimeWindowSign.cutoff_polyTime hmExp (ComputableInPolyTime.const 2)
  have hBfn : ComputableInPolyTime div2SLPB encT encUnary :=
    Cslib.PrimeWindowSign.precision_polyTime hmExp (ComputableInPolyTime.const 2)
  let Dpair : Decoder encP := Decoder.pair IntSLP.decoderIntSLP Decoder.nat
  let Dtriple : Decoder encT := Decoder.pair Dpair Decoder.nat
  have hnum0 := CountingFunction.residueWindowNumerator_mem Dtriple hYfn
    (ComputableInPolyTime.const 2) hBfn div2SLPShiftRes_mem_CountingFunction
  have hpre := CountingFunction.preprocess
    (g := fun w : (IntSLP × ℕ) × ℕ => (w, 0)) hnum0
    ((ComputableInPolyTime.id' (encIn := encT)).prod (ComputableInPolyTime.const 0))
  convert hpre using 1 <;> rfl

private theorem stepOk_of_cf {α : Type} {enc : α ↪ List Bool} {c : ℕ}
    {fB fNum fJ : α → ℕ}
    (hB : ComputableInPolyTime fB enc encUnary)
    (hNum : fNum ∈ CountingFunction c enc encNat)
    (hJ : ComputableInPolyTime fJ enc encNat) :
    (fun w =>
      let twoB := 2 ^ fB w
      decide (fJ w = 0) || !(decide (twoB ≤ 4 * fNum w) && decide (4 * fNum w ≤ 3 * twoB))) ∈
      CountingFunction c enc encBool := by
  have htwoB : (fun w => 2 ^ fB w) ∈ CountingFunction c enc encNat :=
    CountingFunction.mono (Nat.zero_le c)
      (CountingFunction.of_polyTime (ComputableInPolyTime.binary_two_pow.comp hB))
  have h4num : (fun w => 4 * fNum w) ∈ CountingFunction c enc encNat :=
    CountingFunction.nat_mul
      (CountingFunction.mono (Nat.zero_le c)
        (CountingFunction.of_polyTime (ComputableInPolyTime.const 4)))
      hNum
  have h3twoB : (fun w => 3 * 2 ^ fB w) ∈ CountingFunction c enc encNat :=
    CountingFunction.nat_mul
      (CountingFunction.mono (Nat.zero_le c)
        (CountingFunction.of_polyTime (ComputableInPolyTime.const 3)))
      htwoB
  have hlo : (fun w => decide (2 ^ fB w ≤ 4 * fNum w)) ∈ CountingFunction c enc encBool :=
    CountingFunction.map (CountingFunction.prod htwoB h4num) ComputableInPolyTime.binary_le
  have hhi : (fun w => decide (4 * fNum w ≤ 3 * 2 ^ fB w)) ∈ CountingFunction c enc encBool :=
    CountingFunction.map (CountingFunction.prod h4num h3twoB) ComputableInPolyTime.binary_le
  have hj0 : (fun w => decide (fJ w = 0)) ∈ CountingFunction c enc encBool :=
    CountingFunction.mono (Nat.zero_le c)
      (CountingFunction.of_polyTime
        ((ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.binary_pos.comp hJ)).of_enc_eq
          fun w => congrArg encBool (by cases h : fJ w <;> simp [h])))
  have hcomb : ComputableInPolyTime
      (fun b : Bool × Bool × Bool => b.1 || !(b.2.1 && b.2.2))
      (encPair encBool (encPair encBool encBool)) encBool := by
    have hb1 := ComputableInPolyTime.fst encBool (encPair encBool encBool)
    have hb2 := ComputableInPolyTime.snd encBool (encPair encBool encBool)
    have hb21 := (ComputableInPolyTime.fst encBool encBool).comp hb2
    have hb22 := (ComputableInPolyTime.snd encBool encBool).comp hb2
    exact hb1.bool_or' (ComputableInPolyTime.bool_not.comp (hb21.bool_and' hb22))
  exact CountingFunction.map (CountingFunction.prod hj0 (CountingFunction.prod hlo hhi)) hcomb

private theorem div2SLPStepOk_mem_CountingFunction :
    div2SLPStepOk ∈ CountingFunction 9 (encPair (encPair encIntSLP encNat) encNat) encBool := by
  let encP := encPair encIntSLP encNat
  let encT := encPair encP encNat
  have hfstT : ComputableInPolyTime (fun p : (IntSLP × ℕ) × ℕ => p.1.1) encT encIntSLP :=
    (ComputableInPolyTime.fst encIntSLP encNat).comp (ComputableInPolyTime.fst encP encNat)
  have hmExp : ComputableInPolyTime (fun w : (IntSLP × ℕ) × ℕ => 2 ^ w.1.1.size) encT encNat :=
    ComputableInPolyTime.binary_two_pow.comp (IntSLP.computableInPolyTime_size.comp hfstT)
  have hBfn : ComputableInPolyTime div2SLPB encT encUnary :=
    Cslib.PrimeWindowSign.precision_polyTime hmExp (ComputableInPolyTime.const 2)
  exact stepOk_of_cf hBfn div2SLPNum_mem_CountingFunction (ComputableInPolyTime.snd encP encNat)

private theorem div2SLPDecider_mem_CountingFunction :
    div2SLPDecider ∈ CountingFunction 10 (encPair encIntSLP encNat) encBool := by
  let Dpair : Decoder (encPair encIntSLP encNat) := Decoder.pair IntSLP.decoderIntSLP Decoder.nat
  have hbound : ComputableInPolyTime div2SLPBound (encPair encIntSLP encNat) encNat := by
    have h2s : ComputableInPolyTime (fun p : IntSLP × ℕ => 2 ^ p.1.size)
        (encPair encIntSLP encNat) encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        (IntSLP.computableInPolyTime_size.comp (ComputableInPolyTime.fst encIntSLP encNat))
    have hℓ := ComputableInPolyTime.snd encIntSLP encNat
    have hmin : ComputableInPolyTime (fun p : IntSLP × ℕ => min p.2 (2 ^ p.1.size))
        (encPair encIntSLP encNat) encNat :=
      ComputableInPolyTime.ite (hℓ.binary_le' h2s) hℓ h2s |>.of_enc_eq fun p => congrArg encNat (by
        by_cases h : p.2 ≤ 2 ^ p.1.size <;> simp [h, le_of_not_ge])
    exact hmin.binary_add' (ComputableInPolyTime.const 1)
  have hforall := CountingFunction.forall_range Dpair div2SLPStepOk_mem_CountingFunction hbound
  have hzero : (fun p : IntSLP × ℕ => decide (p.1.eval = 0)) ∈
      CountingFunction 10 (encPair encIntSLP encNat) encBool := by
    have h := CountingFunction.map
      (CountingFunction.preprocess (g := fun p : IntSLP × ℕ => p.1)
        intSLP_sign_mem_CountingFunction (ComputableInPolyTime.fst encIntSLP encNat))
      ComputableInPolyTime.intBin_isZero
    have h' : (fun p : IntSLP × ℕ => decide (p.1.eval = 0)) ∈
        CountingFunction 8 (encPair encIntSLP encNat) encBool := by
      convert h using 1; funext p; simp [Int.sign_eq_zero_iff_zero]
    exact CountingFunction.mono (by norm_num) h'
  have hleSize : (fun p : IntSLP × ℕ => decide (p.2 ≤ 2 ^ p.1.size)) ∈
      CountingFunction 10 (encPair encIntSLP encNat) encBool :=
    CountingFunction.of_polyTime
      ((ComputableInPolyTime.snd encIntSLP encNat).binary_le'
        (ComputableInPolyTime.binary_two_pow.comp
          (IntSLP.computableInPolyTime_size.comp (ComputableInPolyTime.fst encIntSLP encNat))))
  have hcomb : ComputableInPolyTime
      (fun b : Bool × Bool × Bool => b.1 || (b.2.1 && b.2.2))
      (encPair encBool (encPair encBool encBool)) encBool :=
    ComputableInPolyTime.of_finite _
  have hall :=
    CountingFunction.map (CountingFunction.prod hzero (CountingFunction.prod hleSize hforall))
      hcomb
  dsimp only at hall
  exact hall

private theorem div2SLP_iff_decider (P : IntSLP) (ℓ : ℕ) :
    2 ^ ℓ ∣ P.eval.natAbs ↔ div2SLPDecider (P, ℓ) = true := by
  classical
  simp only [div2SLPDecider, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h0 : P.eval = 0
  · simp [h0]
  · simp only [h0, false_or]
    set N₀ := P.eval.natAbs
    have hN₀_pos : 0 < N₀ := Int.natAbs_pos.mpr h0
    have hN₀_le : N₀ ≤ 2 ^ (2 ^ P.size) := P.natAbs_eval_le
    by_cases hℓ_le : ℓ ≤ 2 ^ P.size
    · simp only [hℓ_le, true_and]
      have hbound_eq : div2SLPBound (P, ℓ) = ℓ + 1 := by
        simp [div2SLPBound, min_eq_left hℓ_le]
      rw [hbound_eq]
      let m := 2 ^ P.size
      let Y := Cslib.PrimeWindowSign.cutoff m 2
      let B := Y.size + 10
      let S := Nat.primesLE Y \ Nat.primesLE 2
      let M : ℕ := ∏ p ∈ S, p
      have hM_pos : 0 < M := Finset.prod_pos fun p hp =>
        (Cslib.PrimeWindowSign.prime m 2 ⟨p, hp⟩).pos
      have hM_odd : Odd M := by
        refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun p hp => ?_
        have hmem := Nat.mem_primesLE_sdiff_primesLE_iff.mp hp
        have hp_gt2 : 2 < p := hmem.2.1
        exact hmem.1.odd_of_ne_two (by omega)
      have h6N₀_lt_M : 6 * N₀ < M := by
        have hmag := Cslib.PrimeWindowSign.magnitude_lt m 2 (N₀ : ℤ) (by
          rw [abs_of_nonneg (Nat.cast_nonneg N₀)]; exact_mod_cast hN₀_le)
        have hprod : (∏ p : Cslib.PrimeWindowSign.primes m 2,
            Cslib.PrimeWindowSign.modulus m 2 p : ℤ) = (M : ℤ) := by
          change (∏ p : S, (p.val : ℤ)) = (∏ p ∈ S, p : ℕ)
          rw [Finset.prod_coe_sort, Nat.cast_prod]
        rw [hprod, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N₀)] at hmag
        have : (6 : ℚ) * (N₀ : ℚ) < (M : ℚ) := by linarith
        exact_mod_cast this
      have hclose_of : ∀ (j : ℕ) (X : ℤ),
          (2 : ℤ) ^ j * X ≡ (N₀ : ℤ) [ZMOD (M : ℤ)] →
          Cslib.CircleClose (1 / 1024) ((div2SLPNum ((P, ℓ), j) : ℚ) / (2 : ℚ) ^ B)
            ((X : ℚ) / (M : ℚ)) := by
        intro j X hX
        have hcrt :=
          residueWindowNumerator_eq_crt Y 2 B 0 (fun p => div2SLPShiftRes (((P, ℓ), j), p))
        change Cslib.CircleClose (1 / 1024)
          ((residueWindowNumerator Y 2 B (fun p => div2SLPShiftRes (((P, ℓ), j), p)) 0 : ℚ) /
            (2 : ℚ) ^ B)
          ((X : ℚ) / (M : ℚ))
        rw [hcrt]
        have hprod_eq : (∏ p : S, (p.val : ℤ)) = (M : ℤ) := by
          rw [Finset.prod_coe_sort, Nat.cast_prod]
        rw [← Int.cast_natCast (R := ℚ) M, ← hprod_eq]
        apply Cslib.crt_dyadicCircleApprox_close (fun p : S => (p.val : ℤ))
          (fun p => (primeWindowCoefficient Y 2 p.val 0
            (div2SLPShiftRes (((P, ℓ), j), p.val)) : ℤ)) X B
          (fun p => Int.natCast_pos.mpr (Cslib.PrimeWindowSign.prime m 2 p).pos)
          (fun p q hpq => (Nat.isCoprime_iff_coprime.mpr (by
            exact (Nat.coprime_primes (Cslib.PrimeWindowSign.prime m 2 p)
              (Cslib.PrimeWindowSign.prime m 2 q)).mpr (fun h => hpq (Subtype.ext h)))))
          ?_ (Cslib.PrimeWindowSign.precision_error_lt m 2)
        intro p
        have hp_prime : p.val.Prime := Cslib.PrimeWindowSign.prime m 2 p
        have hp_gt2 : 2 < p.val := (Nat.mem_primesLE_sdiff_primesLE_iff.mp p.property).2.1
        have hp_odd : Odd p.val := hp_prime.odd_of_ne_two (by omega)
        have hres_mod : (div2SLPShiftRes (((P, ℓ), j), p.val) : ℤ) ≡ X [ZMOD (p.val : ℤ)] := by
          have habs_zmod :
              (div2SLPAbsMod (((P, ℓ), j), p.val) : ZMod p.val) = (N₀ : ZMod p.val) := by
            dsimp only [div2SLPAbsMod]
            have hcast := P.evalMod_cast hp_prime.pos
            by_cases hneg : P.eval < 0
            · simp only [hneg, decide_true, ↓reduceIte]
              have hle : P.evalMod p.val ≤ p.val := (P.evalMod_lt hp_prime.pos).le
              rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, hcast]
              have hN : (N₀ : ℤ) = -P.eval := Int.ofNat_natAbs_of_nonpos hneg.le
              rw [← Int.cast_natCast (R := ZMod p.val) N₀, hN, Int.cast_neg]
            · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, hcast]
              have hN : (N₀ : ℤ) = P.eval := Int.natAbs_of_nonneg (not_lt.mp hneg)
              rw [← Int.cast_natCast (R := ZMod p.val) N₀, hN]
          have hhalf : (2 : ZMod p.val) * (((p.val + 1) / 2 : ℕ) : ZMod p.val) = 1 := by
            have h2 : 2 * ((p.val + 1) / 2) = p.val + 1 := by
              obtain ⟨t, ht⟩ := hp_odd; omega
            have := congrArg (Nat.cast (R := ZMod p.val)) h2
            simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using this
          have h2_ne : (2 : ZMod p.val) ≠ 0 := by
            intro h20
            have h2dvd : p.val ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p.val).mp (by simpa using h20)
            have := Nat.le_of_dvd (by norm_num) h2dvd
            omega
          have hshift_zmod :
              (2 : ZMod p.val) ^ j * (div2SLPShiftRes (((P, ℓ), j), p.val) : ZMod p.val) =
              (N₀ : ZMod p.val) := by
            dsimp only [div2SLPShiftRes]
            rw [ZMod.natCast_mod, Nat.cast_mul, habs_zmod, powMod_of_ne_zero hp_prime.ne_zero,
              ZMod.natCast_mod, Nat.cast_pow]
            calc (2 : ZMod p.val) ^ j *
                    ((N₀ : ZMod p.val) * (((p.val + 1) / 2 : ℕ) : ZMod p.val) ^ j)
                = (N₀ : ZMod p.val) *
                    ((2 : ZMod p.val) * (((p.val + 1) / 2 : ℕ) : ZMod p.val)) ^ j := by
                  rw [mul_pow]; ring
              _ = (N₀ : ZMod p.val) := by rw [hhalf, one_pow, mul_one]
          have hX_zmod : (2 : ZMod p.val) ^ j * (X : ZMod p.val) = (N₀ : ZMod p.val) := by
            have hdvd : (p.val : ℤ) ∣ (M : ℤ) := by
              exact_mod_cast Finset.dvd_prod_of_mem _ p.property
            have hXp : (2 : ℤ) ^ j * X ≡ (N₀ : ℤ) [ZMOD (p.val : ℤ)] := hX.of_dvd hdvd
            have := (ZMod.intCast_eq_intCast_iff _ _ p.val).mpr hXp
            simpa using this
          have : Fact p.val.Prime := ⟨hp_prime⟩
          have heq : (div2SLPShiftRes (((P, ℓ), j), p.val) : ZMod p.val) = (X : ZMod p.val) :=
            mul_left_cancel₀ (pow_ne_zero j h2_ne) (hshift_zmod.trans hX_zmod.symm)
          rw [← ZMod.intCast_eq_intCast_iff]
          simpa using heq
        have hpw := primeWindowCoefficient_modEq_subtype Y 2 0
          (div2SLPShiftRes (((P, ℓ), j), p.val)) p hres_mod
        simp only [pow_zero, one_mul] at hpw
        convert hpw using 2
        unfold Cslib.crtCofactor
        congr 1
      have hnum_range : ∀ j, 0 ≤ (div2SLPNum ((P, ℓ), j) : ℚ) / (2 : ℚ) ^ B ∧
          (div2SLPNum ((P, ℓ), j) : ℚ) / (2 : ℚ) ^ B < 1 := by
        intro j
        change 0 ≤ (residueWindowNumerator Y 2 B
            (fun p => div2SLPShiftRes (((P, ℓ), j), p)) 0 : ℚ) / (2 : ℚ) ^ B ∧
          (residueWindowNumerator Y 2 B
            (fun p => div2SLPShiftRes (((P, ℓ), j), p)) 0 : ℚ) / (2 : ℚ) ^ B < 1
        rw [residueWindowNumerator_eq_crt]
        exact Cslib.dyadicCircleApprox_mem B _
      have hstep_iff : ∀ j, 0 < j →
          (div2SLPStepOk ((P, ℓ), j) = true ↔
            ¬ (1 / 4 ≤ (div2SLPNum ((P, ℓ), j) : ℚ) / (2 : ℚ) ^ B ∧
               (div2SLPNum ((P, ℓ), j) : ℚ) / (2 : ℚ) ^ B ≤ 3 / 4)) := by
        intro j hj
        have hposB : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
        simp only [div2SLPStepOk, Nat.ne_of_gt hj, decide_false, Bool.false_or, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and_or]
        have h1 : 2 ^ B ≤ 4 * div2SLPNum ((P, ℓ), j) ↔
            1 / 4 ≤ (div2SLPNum ((P, ℓ), j) : ℚ) / (2 : ℚ) ^ B := by
          rw [le_div_iff₀ hposB]
          constructor
          · intro h
            have hq : (2 : ℚ) ^ B ≤ 4 * (div2SLPNum ((P, ℓ), j) : ℚ) := by exact_mod_cast h
            linarith
          · intro h
            have hq : (2 : ℚ) ^ B ≤ 4 * (div2SLPNum ((P, ℓ), j) : ℚ) := by linarith
            exact_mod_cast hq
        have h2 : 4 * div2SLPNum ((P, ℓ), j) ≤ 3 * 2 ^ B ↔
            (div2SLPNum ((P, ℓ), j) : ℚ) / (2 : ℚ) ^ B ≤ 3 / 4 := by
          rw [div_le_iff₀ hposB]
          constructor
          · intro h
            have hq : 4 * (div2SLPNum ((P, ℓ), j) : ℚ) ≤ 3 * (2 : ℚ) ^ B := by exact_mod_cast h
            linarith
          · intro h
            have hq : 4 * (div2SLPNum ((P, ℓ), j) : ℚ) ≤ 3 * (2 : ℚ) ^ B := by linarith
            exact_mod_cast hq
        change ¬ (2 ^ B ≤ 4 * div2SLPNum ((P, ℓ), j)) ∨
          ¬ (4 * div2SLPNum ((P, ℓ), j) ≤ 3 * 2 ^ B) ↔ _
        rw [h1, h2]
      constructor
      · intro hdvd j hj
        by_cases hj0 : j = 0
        · subst hj0; simp [div2SLPStepOk]
        · rw [hstep_iff j (Nat.pos_of_ne_zero hj0)]
          have hjdvd : 2 ^ j ∣ N₀ := dvd_trans (pow_dvd_pow 2 (by omega : j ≤ ℓ)) hdvd
          obtain ⟨q, hq⟩ := hjdvd
          have hX : (2 : ℤ) ^ j * (q : ℤ) ≡ (N₀ : ℤ) [ZMOD (M : ℤ)] := by
            rw [hq]; push_cast; rfl
          have hcl := hclose_of j (q : ℤ) hX
          have hq_lt : (q : ℚ) / (M : ℚ) < 1 / 6 := by
            have hqle : q ≤ N₀ := by
              rw [hq]; exact Nat.le_mul_of_pos_left q (by positivity)
            have h6q : (6 : ℚ) * (q : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 6 * q < M)
            rw [div_lt_iff₀ (by exact_mod_cast hM_pos : (0 : ℚ) < M)]
            linarith
          exact circleClose_not_middle_of_lt_sixth (hnum_range j).1 (hnum_range j).2
            (by positivity) hq_lt hcl
      · intro hall
        by_contra hnotdvd
        have hex : ∃ j, ¬ 2 ^ j ∣ N₀ := ⟨ℓ, hnotdvd⟩
        let j := Nat.find hex
        have hj_not : ¬ 2 ^ j ∣ N₀ := Nat.find_spec hex
        have hj_le : j ≤ ℓ := Nat.find_min' hex hnotdvd
        have hj_pos : 0 < j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, pow_zero] at hj_not; exact hj_not (one_dvd _)
        have hj_prev : 2 ^ (j - 1) ∣ N₀ := by
          by_contra hprev
          exact Nat.find_min hex (by omega : j - 1 < j) hprev
        obtain ⟨u, hu⟩ := hj_prev
        have hu_pos : 0 < u := by
          by_contra hu0; have : u = 0 := by omega
          rw [this, mul_zero] at hu; omega
        have hu_odd : Odd u := by
          rw [Nat.odd_iff]
          by_contra heven
          have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
          apply hj_not
          rw [show j = (j - 1) + 1 by omega, pow_succ, hu]
          exact mul_dvd_mul_left _ h2u
        have hMu_even : 2 ∣ M + u := by
          obtain ⟨a, ha⟩ := hM_odd
          obtain ⟨b, hb⟩ := hu_odd
          exact ⟨a + b + 1, by omega⟩
        obtain ⟨X, hX_eq⟩ := hMu_even
        have hX_cong : (2 : ℤ) ^ j * (X : ℤ) ≡ (N₀ : ℤ) [ZMOD (M : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have h2X : (2 : ℤ) * (X : ℤ) = (M : ℤ) + (u : ℤ) := by exact_mod_cast hX_eq.symm
          have hN_eq : (N₀ : ℤ) = (2 : ℤ) ^ (j - 1) * (u : ℤ) := by exact_mod_cast hu
          refine ⟨-(2 : ℤ) ^ (j - 1), ?_⟩
          have hj1 : (2 : ℤ) ^ j = (2 : ℤ) ^ (j - 1) * 2 := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          rw [hj1, hN_eq]
          nlinarith [h2X]
        have hcl := hclose_of j (X : ℤ) hX_cong
        have hu_le : u ≤ N₀ := by
          rw [hu]; exact Nat.le_mul_of_pos_left u (by positivity)
        have hX_lo : 1 / 2 < (X : ℚ) / (M : ℚ) := by
          rw [lt_div_iff₀ (by exact_mod_cast hM_pos : (0 : ℚ) < M)]
          have h2X : (2 : ℚ) * (X : ℚ) = (M : ℚ) + (u : ℚ) := by exact_mod_cast hX_eq.symm
          have huq : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu_pos
          linarith
        have hX_hi : (X : ℚ) / (M : ℚ) < 7 / 12 := by
          rw [div_lt_iff₀ (by exact_mod_cast hM_pos : (0 : ℚ) < M)]
          have h2X : (2 : ℚ) * (X : ℚ) = (M : ℚ) + (u : ℚ) := by exact_mod_cast hX_eq.symm
          have h6u : (6 : ℚ) * (u : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 6 * u < M)
          linarith
        have hmid := circleClose_middle_of_half_to_seven_twelfths (hnum_range j).1
          (hnum_range j).2 hX_lo hX_hi hcl
        have hok := (hstep_iff j hj_pos).mp (hall j (by omega))
        exact hok hmid
    · simp only [hℓ_le, false_and, iff_false]
      intro hdvd
      have hle1 : 2 ^ ℓ ≤ N₀ := Nat.le_of_dvd hN₀_pos hdvd
      have hle2 : ℓ ≤ 2 ^ P.size :=
        (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hle1.trans hN₀_le)
      exact hℓ_le hle2

/-- **Lemma (`lem:divslpinch`)**: `Div2SLP ∈ CH`.
For `N₀ = |P.eval| > 0`, `2 ^ ℓ ∣ N₀` holds iff `ℓ ≤ 2 ^ P.size` and for every `1 ≤ j ≤ ℓ`,
the residue `X_j ≡ N₀ · 2^(-j) (mod M)` (where `M` is the odd prime-window product with `6 N₀ < M`)
satisfies `X_j / M ∉ [1/4, 3/4]`, tested by a single prime-window dyadic CRT numerator. -/
theorem div2SLP_mem_CH : Div2SLP ∈ CH (encPair encIntSLP encNat) := by
  refine ⟨11, ?_⟩
  have hdec := CountingFunction.decision div2SLPDecider_mem_CountingFunction
  convert hdec using 1
  ext ⟨P, ℓ⟩
  exact div2SLP_iff_decider P ℓ


end Papers.arxiv_2403_00115
