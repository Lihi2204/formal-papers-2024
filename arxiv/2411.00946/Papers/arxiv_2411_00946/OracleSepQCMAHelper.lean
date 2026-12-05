module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.Forrelation
public import Papers.arxiv_2411_00946.ComplexityClasses
public import Papers.arxiv_2411_00946.CircuitCombinators
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
public import CslibFrontier.Computability.DecisionTree.NormalForm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OR ∘ Forrelation Oracle (`def:oracle`), Sampler Circuit, and `NP^O` DNF Circuits

Supporting infrastructure for the `QCMA^O ⊄ BQP^{NP^O}` oracle separation (`prop:OracleSep`) and
`thm:2_ext` of Buhrman–Le Gall–Weggemans (`arXiv:2411.00946`):

* **OR ∘ Forrelation oracle (`def:oracle`, `main.tex:249-256`)**: `OrForrTable`, `oracleWithTable`,
  `oracleForrRow`, `orForrTableDistNo`, `orForrTableDistYes`, and `orForrProblem`.
* **Uniform sampler circuit (`forrSampleCircuit`) & threshold post-processor (`forrThreshBool`)**:
  proof-free uniform circuit components assembled into `qcmaForrVerifier` in
  `OracleSepQCMAVerifier`.
* **Deterministic oracle PTM → depth-3 `AC⁰` circuit**: `detRun`,
  `query_len_le_of_mem_queriesWith_detRun`,
  `configToTree`, and `npRowLanguage_exists_circuit`, converting an `NP^O` membership predicate
  as a function of a single row `z : BitString (2^(n^2))` into a depth-3 unbounded fan-in Boolean
  circuit of size `≤ 1 + 2^(p_NP + clock) + 2^(n^2)`.

## Main definitions

* `Papers.arxiv_2411_00946.OrForrTable`, `oracleWithTable`, `oracleForrRow`,
  `orForrTableDistNo`, `orForrTableDistYes`, `orForrLanguage`, `orForrProblem`
* `Papers.arxiv_2411_00946.forrSampleCircuit`, `forrThreshBool`
* `Papers.arxiv_2411_00946.detRun`, `configToTree`

## Main results

* `Papers.arxiv_2411_00946.isProofFree_forrSampleCircuit`, `computableInPolyTime_forrThreshBool`
* `Papers.arxiv_2411_00946.query_len_le_of_mem_queriesWith_detRun`
* `Papers.arxiv_2411_00946.npRowLanguage_exists_circuit`
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Circuits
open Cslib.Circuits.Boolean Cslib.Logic.PL Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators

/-! ### Definition `def:oracle`: The OR ∘ Forrelation Oracle Region -/

/-- For `n ≥ 15`, `2 ^ 200 ≤ 2 ^ (n ^ 2)` (since `15 ^ 2 = 225 ≥ 200`). -/
theorem orForr_hN {n : ℕ} (hn : 15 ≤ n) : 2 ^ forrMinLogN ≤ 2 ^ (n ^ 2) :=
  Nat.pow_le_pow_right (by omega) (by rw [forrMinLogN_eq]; nlinarith)

/-- A table `f_n : {0, 1}^{n^2} × {0, 1}^{n^2} → {0, 1}` for length `n` in the OR ∘ Forrelation
oracle (`def:oracle`, `main.tex:249-256`), indexed by row `x ∈ {0, 1}^{n^2}` and column
`y : Fin (2^(n^2))`. -/
abbrev OrForrTable (n : ℕ) := (Fin (n ^ 2) → Bool) → BitString (2 ^ (n ^ 2))

/-- Extend an oracle `O_prev` by inserting the length-`(2 * n^2)` region encoded by `X`. -/
@[expose] def oracleWithTable (O_prev : Set (List Bool)) (n : ℕ) (X : OrForrTable n) :
    Set (List Bool) :=
  O_prev ∪ {w | ∃ (row : Fin (n ^ 2) → Bool) (y : Fin (2 ^ (n ^ 2))),
    w = List.ofFn row ++ binaryWord (n ^ 2) y.1 ∧ X row y = true}

/-- Read row `row : Fin (n^2) → Bool` of an arbitrary oracle `O` at length `n`. -/
noncomputable def oracleForrRow (O : Set (List Bool)) (n : ℕ) (row : Fin (n ^ 2) → Bool) :
    BitString (2 ^ (n ^ 2)) :=
  let _ := Classical.decPred (· ∈ O)
  fun y => decide (List.ofFn row ++ binaryWord (n ^ 2) y.1 ∈ O)

/-- Pointwise evaluation of `oracleForrRow`. -/
theorem oracleForrRow_apply (O : Set (List Bool)) [DecidablePred (· ∈ O)] (n : ℕ)
    (row : Fin (n ^ 2) → Bool) (y : Fin (2 ^ (n ^ 2))) :
    oracleForrRow O n row y = decide (List.ofFn row ++ binaryWord (n ^ 2) y.1 ∈ O) := by
  unfold oracleForrRow
  exact decide_eq_decide.mpr Iff.rfl

/-- **NO-case distribution (`def:oracle (i)`)**: all entries of `f_n` are drawn uniformly at
random. -/
noncomputable def orForrTableDistNo (n : ℕ) : PMF (OrForrTable n) :=
  PMF.uniformOfFintype (OrForrTable n)

/-- **YES-case distribution (`def:oracle (ii)`)**: a uniformly random row `x*` is drawn from
`forrDist (2^(n^2))`, while all other rows are drawn uniformly at random. -/
noncomputable def orForrTableDistYes {n : ℕ} (hn : 15 ≤ n) : PMF (OrForrTable n) :=
  (PMF.uniformOfFintype (OrForrTable n)).bind fun X =>
    (PMF.uniformOfFintype (Fin (n ^ 2) → Bool)).bind fun x_star =>
      (forrDist (orForr_hN hn)).map fun z => Function.update X x_star z

/-- Expectation of any real-valued function under `orForrTableDistYes`. -/
theorem sum_orForrTableDistYes_mul {n : ℕ} (hn : 15 ≤ n) (f : OrForrTable n → ℝ) :
    ∑ Y : OrForrTable n, (orForrTableDistYes hn Y).toReal * f Y =
      Finset.univ.expect fun X : OrForrTable n =>
        Finset.univ.expect fun x_star : Fin (n ^ 2) → Bool =>
          ∑ z : BitString (2 ^ (n ^ 2)), (forrDist (orForr_hN hn) z).toReal *
            f (Function.update X x_star z) := by
  unfold orForrTableDistYes
  rw [PMF.sum_bind_mul]
  simp_rw [PMF.sum_bind_mul, PMF.sum_map_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum,
    Finset.card_univ]

/-- The unary OR ∘ Forrelation language determined by an oracle `O`: `0^n ∈ L^O` iff `n ≥ 15` and
some row `row ∈ {0, 1}^{n^2}` makes the multi-block Forrelation distinguisher accept with
probability at least `2 / 3`. -/
@[expose] def orForrLanguage (O : Set (List Bool)) : Set (List Bool) :=
  {x | (∀ b ∈ x, b = false) ∧ ∃ hn : 15 ≤ x.length, ∃ row : Fin (x.length ^ 2) → Bool,
    2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O x.length row)}

/-- The total promise problem `PromiseProblem.ofSet (orForrLanguage O)`. -/
@[expose] def orForrProblem (O : Set (List Bool)) : PromiseProblem (List Bool) :=
  PromiseProblem.ofSet (orForrLanguage O)

theorem mem_oracleWithTable_of_length_ne {O_prev : Set (List Bool)} {n : ℕ} {X : OrForrTable n}
    {w : List Bool} (hw : w.length ≠ 2 * n ^ 2) :
    w ∈ oracleWithTable O_prev n X ↔ w ∈ O_prev := by
  constructor
  · rintro (h | ⟨row, y, rfl, _⟩)
    · exact h
    · exfalso; apply hw
      rw [List.length_append, List.length_ofFn, length_binaryWord y.2]; omega
  · exact Or.inl

theorem mem_oracleWithTable_row {O_prev : Set (List Bool)} {n : ℕ} {X : OrForrTable n}
    (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2)
    (row : Fin (n ^ 2) → Bool) (y : Fin (2 ^ (n ^ 2))) :
    List.ofFn row ++ binaryWord (n ^ 2) y.1 ∈ oracleWithTable O_prev n X ↔ X row y = true := by
  constructor
  · rintro (h | ⟨row', y', heq, hx⟩)
    · exfalso
      have h1 := hprev _ h
      rw [List.length_append, List.length_ofFn, length_binaryWord y.2] at h1; omega
    · have hrow : row = row' := by
        have ht := congrArg (List.take (n ^ 2)) heq
        rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp),
          List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at ht
        exact List.ofFn_injective ht
      subst hrow
      have hbw := List.append_cancel_left heq
      have hy : y = y' := Fin.ext (by
        have := congrArg binaryValue hbw
        simpa [binaryValue_binaryWord] using this)
      subst hy
      exact hx
  · intro hx
    exact Or.inr ⟨row, y, rfl, hx⟩

theorem oracleForrRow_oracleWithTable {O_prev : Set (List Bool)} {n : ℕ}
    (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2) (X : OrForrTable n)
    (row : Fin (n ^ 2) → Bool) :
    oracleForrRow (oracleWithTable O_prev n X) n row = X row := by
  classical
  funext y
  unfold oracleForrRow
  simp [mem_oracleWithTable_row hprev]

theorem oracleForrRow_of_empty_layer {O : Set (List Bool)} {n : ℕ}
    (hno : ∀ v ∈ O, v.length ≠ 2 * n ^ 2) (row : Fin (n ^ 2) → Bool) :
    oracleForrRow O n row = fun _ => false := by
  classical
  funext y
  unfold oracleForrRow
  have hnot : List.ofFn row ++ binaryWord (n ^ 2) y.1 ∉ O := fun h => by
    have := hno _ h
    rw [List.length_append, List.length_ofFn, length_binaryWord y.2] at this; omega
  simp [hnot]

theorem oracleForrRow_congr {O₁ O₂ : Set (List Bool)} {n : ℕ}
    (hag : ∀ w, w.length = 2 * n ^ 2 → (w ∈ O₁ ↔ w ∈ O₂)) (row : Fin (n ^ 2) → Bool) :
    oracleForrRow O₁ n row = oracleForrRow O₂ n row := by
  classical
  funext y
  unfold oracleForrRow
  have hlen : (List.ofFn row ++ binaryWord (n ^ 2) y.1).length = 2 * n ^ 2 := by
    rw [List.length_append, List.length_ofFn, length_binaryWord y.2]; omega
  simp [hag _ hlen]

/-! ### Polynomial-Time Computability of Forrelation Parameters -/

private theorem unary_eq_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool := by
  have h1 := ComputableInPolyTime.unary_le' hf hg
  have h2 := ComputableInPolyTime.unary_le' hg hf
  exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun x =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]; omega))

private theorem log_two_succ_eq_length_encNat (a : ℕ) :
    Nat.log 2 (a + 1) + 1 = (encNat (a + 1)).length := by
  have hlen : (encNat (a + 1)).length = (a + 1).size := by
    change (a + 1).bits.length = (a + 1).size
    exact Nat.size_eq_bits_len (a + 1)
  rw [hlen]
  have hpos : 0 < a + 1 := Nat.succ_pos a
  have hsz_pos : 0 < (a + 1).size := Nat.size_pos.mpr hpos
  have hlo : 2 ^ ((a + 1).size - 1) ≤ a + 1 :=
    Nat.lt_size.mp (by omega)
  have hhi : a + 1 < 2 ^ (a + 1).size := Nat.lt_size_self (a + 1)
  have hge : (a + 1).size - 1 ≤ Nat.log 2 (a + 1) :=
    (Nat.le_log_iff_pow_le (by omega) hpos.ne').mpr hlo
  have hlt : Nat.log 2 (a + 1) < (a + 1).size :=
    (Nat.log_lt_iff_lt_pow (by omega) hpos.ne').mpr hhi
  omega

private theorem count_true_bits_pos {m : ℕ} (hm : m ≠ 0) : 0 < m.bits.count true := by
  induction m using Nat.binaryRec with
  | zero => exact absurd rfl hm
  | bit b n ih =>
    by_cases hn : n = 0
    · subst hn
      cases b
      · exact absurd (by simp) hm
      · have h1 : (Nat.bit true 0).bits = [true] := rfl
        rw [h1]; simp
    · have hbits : (Nat.bit b n).bits = b :: n.bits :=
        Nat.bits_append_bit n b (fun h => absurd h hn)
      rw [hbits, List.count_cons]
      have := ih hn
      omega

private theorem count_true_bits_eq_one_iff (m : ℕ) :
    m.bits.count true = 1 ↔ ∃ k : ℕ, m = 2 ^ k := by
  induction m using Nat.binaryRec with
  | zero =>
    have hb0 : (0 : ℕ).bits = [] := rfl
    rw [hb0, List.count_nil]
    refine ⟨fun h => absurd h (by omega), fun ⟨k, hk⟩ => absurd hk (Nat.two_pow_pos k).ne⟩
  | bit b n ih =>
    by_cases hn : n = 0
    · subst hn
      cases b
      · have hb0 : (Nat.bit false 0).bits = [] := rfl
        rw [hb0, List.count_nil]
        refine ⟨fun h => absurd h (by omega), fun ⟨k, hk⟩ => ?_⟩
        rw [Nat.bit_false] at hk
        exact absurd hk (Nat.two_pow_pos k).ne
      · simp only [Nat.bit_true, mul_zero, zero_add]
        have hb1 : (1 : ℕ).bits = [true] := rfl
        rw [hb1]
        exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    · have hbits : (Nat.bit b n).bits = b :: n.bits :=
        Nat.bits_append_bit n b (fun h => absurd h hn)
      rw [hbits, List.count_cons]
      cases b
      · simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte, add_zero, ih]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k + 1, by rw [Nat.bit_false, pow_succ']⟩
        · rintro ⟨k, hk⟩
          have hbf : Nat.bit false n = 2 * n := congrFun Nat.bit_false n
          rw [hbf] at hk
          cases k with
          | zero => rw [pow_zero] at hk; omega
          | succ k => rw [pow_succ'] at hk; exact ⟨k, by omega⟩
      · simp only [beq_self_eq_true, ↓reduceIte]
        have hnz : 0 < n.bits.count true := count_true_bits_pos hn
        constructor
        · intro h; omega
        · rintro ⟨k, hk⟩
          have hbt : Nat.bit true n = 2 * n + 1 := congrFun Nat.bit_true n
          rw [hbt] at hk
          cases k with
          | zero => rw [pow_zero] at hk; omega
          | succ k => rw [pow_succ'] at hk; omega

private theorem twoPowLogSucc_eq (L : ℕ) :
    ((List.range (2 * (L + 2) + 1)).filter fun m =>
      decide (L + 2 < m ∧ (encNat m).count true = 1)).headD 0 =
    2 ^ (Nat.log 2 (L + 2) + 1) := by
  set mstar := 2 ^ (Nat.log 2 (L + 2) + 1)
  have hmstar_gt : L + 2 < mstar := Nat.lt_pow_succ_log_self one_lt_two (L + 2)
  have hmstar_le : mstar ≤ 2 * (L + 2) := by
    dsimp only [mstar]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hmstar_mem : mstar ∈ (List.range (2 * (L + 2) + 1)).filter fun m =>
      decide (L + 2 < m ∧ (encNat m).count true = 1) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by omega, hmstar_gt, ?_⟩
    rw [encNat_apply, count_true_bits_eq_one_iff]
    exact ⟨Nat.log 2 (L + 2) + 1, rfl⟩
  have hall_eq : ∀ m ∈ (List.range (2 * (L + 2) + 1)).filter (fun m =>
      decide (L + 2 < m ∧ (encNat m).count true = 1)), m = mstar := by
    intro m hm
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
    obtain ⟨hm_lt, hm_gt, hcnt⟩ := hm
    rw [encNat_apply, count_true_bits_eq_one_iff] at hcnt
    obtain ⟨k, rfl⟩ := hcnt
    have hk_ge : Nat.log 2 (L + 2) + 1 ≤ k := by
      have : Nat.log 2 (L + 2) < k := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hm_gt
      omega
    have hk_lt : k < Nat.log 2 (L + 2) + 2 := by
      by_contra hge
      push Not at hge
      have h1 : 2 ^ (Nat.log 2 (L + 2) + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
      have h2 : 2 * (L + 2) < 2 ^ (Nat.log 2 (L + 2) + 2) := by
        rw [pow_succ', pow_succ']
        have := Nat.lt_pow_succ_log_self one_lt_two (L + 2)
        rw [pow_succ'] at this; omega
      omega
    have hk : k = Nat.log 2 (L + 2) + 1 := by omega
    rw [hk]
  cases hfl : (List.range (2 * (L + 2) + 1)).filter
      (fun m => decide (L + 2 < m ∧ (encNat m).count true = 1)) with
  | nil => rw [hfl] at hmstar_mem; simp at hmstar_mem
  | cons a tl =>
    simp only [List.headD_cons]
    exact hall_eq a (by rw [hfl]; exact List.mem_cons_self ..)

theorem computableInPolyTime_forrNumBlocksExp :
    ComputableInPolyTime forrNumBlocksExp encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun L => Nat.log 2 (L + 2) + 1) encUnary encUnary :=
    (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' .id' (.const 2)))).of_enc_eq fun L => by
      dsimp only [Function.comp_apply, id_eq]
      exact congrArg encUnary (log_two_succ_eq_length_encNat (L + 1))
  exact ComputableInPolyTime.unary_add' (.const 41)
    (ComputableInPolyTime.unary_mul' (.const 9) hlog)

theorem computableInPolyTime_forrNumBlocks :
    ComputableInPolyTime forrNumBlocks encUnary encUnary := by
  have htwo : ComputableInPolyTime (fun L => 2 ^ (Nat.log 2 (L + 2) + 1)) encUnary encUnary := by
    have hrange : ComputableInPolyTime (fun L => List.range (2 * (L + 2) + 1))
        encUnary (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2)
            (ComputableInPolyTime.unary_add' .id' (.const 2)))
          (.const 1))
    have hpred : ComputableInPolyTime
        (fun p : ℕ × ℕ => decide (p.1 + 2 < p.2 ∧ (encNat p.2).count true = 1))
        (encPair encUnary encUnary) encBool := by
      have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 + 2 < p.2))
          (encPair encUnary encUnary) encBool :=
        ComputableInPolyTime.unary_lt'
          (ComputableInPolyTime.unary_add' (.fst encUnary encUnary) (.const 2))
          (.snd encUnary encUnary)
      have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ => (encNat p.2).count true)
          (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.bitsCountWithInput
          (ComputableInPolyTime.natBits.comp
            (ComputableInPolyTime.unary_to_binary.comp (.snd encUnary encUnary)))
          (.const true)
      have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide ((encNat p.2).count true = 1))
          (encPair encUnary encUnary) encBool :=
        unary_eq_polyTime hcnt (.const 1)
      exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun p =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]))
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun L m => decide (L + 2 < m ∧ (encNat m).count true = 1)) hrange hpred
    exact ((ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
      hfilt).of_enc_eq fun L => by
        dsimp only [Function.comp_apply]
        exact congrArg encUnary (twoPowLogSucc_eq L).symm
  have hpow9 : ComputableInPolyTime (fun L => (2 ^ (Nat.log 2 (L + 2) + 1)) ^ 9)
      encUnary encUnary :=
    (ComputableInPolyTime.unary_pow 9).comp htwo
  have hc41 : ComputableInPolyTime (fun _ : ℕ => (2 : ℕ) ^ 41) encUnary encUnary :=
    (ComputableInPolyTime.unary_pow 41).comp (.const 2)
  exact (ComputableInPolyTime.unary_mul' hc41 hpow9).of_enc_eq fun L =>
    congrArg encUnary (by
      rw [forrNumBlocks_eq_two_pow, forrNumBlocksExp_eq]
      rw [pow_add, ← pow_mul, mul_comm 9])

theorem computableInPolyTime_forrBlockDim :
    ComputableInPolyTime forrBlockDim encUnary encUnary :=
  ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.unary_sub.comp
      (ComputableInPolyTime.id'.prod computableInPolyTime_forrNumBlocksExp)).prod (.const 1))

/-! ### Uniform Multi-Block Forrelation Sampler Circuit and Threshold Post-Processor -/

/-- Set `k` prefix wires `[pOff, pOff + k)` to `binaryWord k b` via NOT gates. -/
@[expose] def forrPrefixGates (pOff k b : ℕ) : List DualOracleGateCode :=
  (List.range k).flatMap fun i =>
    if (binaryWord k b).getD i false then [.elem (false, pOff + i, [])] else []

theorem proofQueryCount_forrPrefixGates (pOff k b : ℕ) :
    DualOracleGateCode.proofQueryCount (forrPrefixGates pOff k b) = 0 := by
  rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
  intro g hg
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
  split_ifs at hi
  · rw [List.mem_singleton.mp hi]; simp
  · simp at hi

theorem wellFormed_forrPrefixGates {W pOff k b : ℕ} (h : pOff + k ≤ W) :
    ∀ g ∈ forrPrefixGates pOff k b, g.WellFormed W := by
  intro g hg
  obtain ⟨i, hi, hg'⟩ := List.mem_flatMap.mp hg
  have hil := List.mem_range.mp hi
  split_ifs at hg'
  · rw [List.mem_singleton.mp hg']
    simp [GateCode.WellFormed]; omega
  · simp at hg'

theorem eval_forrPrefixGates_ket {W pOff k b : ℕ} (h : pOff + k ≤ W)
    (O : Set (List Bool)) (y : List Bool) (X : Fin W → Bool) :
    Circuit.eval (DualOracleGateCode.toCircuit W O y (forrPrefixGates pOff k b)) (ket X) =
      ket (fun idx : Fin W =>
        if pOff ≤ idx.1 ∧ idx.1 < pOff + k then
          X idx ^^ (binaryWord k b).getD (idx.1 - pOff) false
        else X idx) := by
  have haux : ∀ r : ℕ, r ≤ k →
      Circuit.eval (DualOracleGateCode.toCircuit W O y
        ((List.range r).flatMap fun i =>
          if (binaryWord k b).getD i false then [.elem (false, pOff + i, [])] else []))
        (ket X) =
      ket (fun idx : Fin W =>
        if pOff ≤ idx.1 ∧ idx.1 < pOff + r then
          X idx ^^ (binaryWord k b).getD (idx.1 - pOff) false
        else X idx) := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, DualOracleGateCode.toCircuit_nil,
        Circuit.eval_nil]
      congr 1; funext idx; simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, DualOracleGateCode.toCircuit_append,
        Quantum.Circuit.eval_append, ih (by omega), List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hb : (binaryWord k b).getD r false = true
      · rw [ite_eq_left hb,
          show [DualOracleGateCode.elem (false, pOff + r, [])] =
            [(false, pOff + r, [])].map .elem from rfl,
          DualOracleGateCode.toCircuit_map_elem, eval_notCode_ket (by omega)]
        congr 1; funext idx
        by_cases hidx : idx.1 = pOff + r
        · have heq : idx = ⟨pOff + r, by omega⟩ := Fin.ext hidx
          rw [heq, Function.update_self]
          have h1 : ¬ (pOff ≤ pOff + r ∧ pOff + r < pOff + r) := by omega
          have h2 : pOff ≤ pOff + r ∧ pOff + r < pOff + (r + 1) := by omega
          rw [ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left, hb, Bool.xor_true]
        · have hne : idx ≠ ⟨pOff + r, by omega⟩ := fun h => hidx (congrArg Fin.val h)
          rw [Function.update_of_ne hne]
          have hiff : (pOff ≤ idx.1 ∧ idx.1 < pOff + r) ↔
              (pOff ≤ idx.1 ∧ idx.1 < pOff + (r + 1)) := by omega
          simp [hiff]
      · have hbf : (binaryWord k b).getD r false = false := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right hb, DualOracleGateCode.toCircuit_nil, Circuit.eval_nil]
        congr 1; funext idx
        by_cases hidx : idx.1 = pOff + r
        · have h1 : ¬ (pOff ≤ idx.1 ∧ idx.1 < pOff + r) := by omega
          have h2 : pOff ≤ idx.1 ∧ idx.1 < pOff + (r + 1) := by omega
          have hbf' : (binaryWord k b).getD (idx.1 - pOff) false = false := by
            rw [show idx.1 - pOff = r by omega]; exact hbf
          rw [ite_eq_right h1, ite_eq_left h2, hbf', Bool.xor_false]
        · have hiff : (pOff ≤ idx.1 ∧ idx.1 < pOff + r) ↔
              (pOff ≤ idx.1 ∧ idx.1 < pOff + (r + 1)) := by omega
          simp [hiff]
  exact haux k le_rfl

/-- Recover `n` from `L_in = (n + 1)^2` via bounded search over `0 .. L_in`. -/
@[expose] def sqPredRoot (L_in : ℕ) : ℕ :=
  ((List.range (L_in + 1)).filter fun k => decide ((k + 1) * (k + 1) = L_in)).headD 0

theorem sqPredRoot_apply (n : ℕ) : sqPredRoot ((n + 1) * (n + 1)) = n := by
  unfold sqPredRoot
  have hmem : n ∈ (List.range ((n + 1) * (n + 1) + 1)).filter
      fun k => decide ((k + 1) * (k + 1) = (n + 1) * (n + 1)) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by nlinarith, rfl⟩
  have hall : ∀ k ∈ (List.range ((n + 1) * (n + 1) + 1)).filter
      (fun k => decide ((k + 1) * (k + 1) = (n + 1) * (n + 1))), k = n := by
    intro k hk
    rw [List.mem_filter, decide_eq_true_eq] at hk
    nlinarith
  cases hfl : (List.range ((n + 1) * (n + 1) + 1)).filter
      fun k => decide ((k + 1) * (k + 1) = (n + 1) * (n + 1)) with
  | nil => rw [hfl] at hmem; simp at hmem
  | cons a tl =>
    simp only [List.headD_cons]
    exact hall a (by rw [hfl]; exact List.mem_cons_self ..)

private theorem computableInPolyTime_sqPredRoot :
    ComputableInPolyTime sqPredRoot encUnary encUnary := by
  have hrange := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_add' .id' (.const 1))
  have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => decide ((p.2 + 1) * (p.2 + 1) = p.1))
      (encPair encUnary encUnary) encBool := by
    have hs := ComputableInPolyTime.unary_add' (.snd encUnary encUnary) (.const 1)
    have hsq := ComputableInPolyTime.unary_mul' hs hs
    exact unary_eq_polyTime hsq (.fst encUnary encUnary)
  exact ((ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
    (ComputableInPolyTime.filterWithInput hrange hpred)).of_enc_eq fun _ => rfl

/-- Activation predicate for `forrSampleCircuit`: `L_in = (n + 1)^2` with `n ≥ 15`. -/
@[expose] def forrSampleIsAct (L_in : ℕ) : Bool :=
  decide (15 ≤ sqPredRoot L_in ∧ (sqPredRoot L_in + 1) * (sqPredRoot L_in + 1) = L_in)

/-- Output-register start wire of `forrSampleCircuit`. -/
@[expose] def forrSampleOutStart (L_in : ℕ) : ℕ :=
  if forrSampleIsAct L_in then
    L_in + 2 + forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in)
  else L_in

/-- Output-register length of `forrSampleCircuit`. -/
@[expose] def forrSampleOutLen (L_in : ℕ) : ℕ :=
  if forrSampleIsAct L_in then
    (2 * L_in + 1) + forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in) *
      forrBlockDim (sqPredRoot L_in * sqPredRoot L_in)
  else 2 * L_in + 1

/-- Total qubit width of `forrSampleCircuit`. -/
@[expose] def forrSampleWidth (L_in : ℕ) : ℕ :=
  forrSampleOutStart L_in + forrSampleOutLen L_in

/-- Gate sequence for block `b` inside `forrSampleCircuit`. -/
@[expose] def forrSampleBlockSeq (L_in b : ℕ) : List DualOracleGateCode :=
  let n := sqPredRoot L_in
  let L := n * n
  let k := forrNumBlocksExp L
  let m := forrBlockDim L
  let bIdxOff := L_in + 2
  let outOff := L_in + 2 + k + (2 * L_in + 1)
  forrPrefixGates bIdxOff k b ++
    forrBlockGates (List.range' (2 * n + 1) L ++ List.range' bIdxOff k)
      (outOff + b * m) L_in (L_in + 1) m ++
    forrPrefixGates bIdxOff k b

/-- Full gate list of `forrSampleCircuit`. -/
@[expose] def forrSampleGates (L_in : ℕ) : List DualOracleGateCode :=
  if forrSampleIsAct L_in then
    (frameCopyCodes 0 (forrSampleOutStart L_in) L_in).map .elem ++
      (List.range (forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in))).flatMap
        (forrSampleBlockSeq L_in)
  else
    (frameCopyCodes 0 L_in L_in).map .elem

/-- Characterization of `forrSampleIsAct`. -/
theorem forrSampleIsAct_eq_decide (L_in : ℕ) :
    forrSampleIsAct L_in =
      decide (15 ≤ sqPredRoot L_in ∧ (sqPredRoot L_in + 1) * (sqPredRoot L_in + 1) = L_in) := rfl

/-- Characterization of `forrSampleOutStart`. -/
theorem forrSampleOutStart_eq_ite (L_in : ℕ) :
    forrSampleOutStart L_in =
      if forrSampleIsAct L_in then
        L_in + 2 + forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in)
      else L_in := rfl

/-- Characterization of `forrSampleOutLen`. -/
theorem forrSampleOutLen_eq_ite (L_in : ℕ) :
    forrSampleOutLen L_in =
      if forrSampleIsAct L_in then
        (2 * L_in + 1) + forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in) *
          forrBlockDim (sqPredRoot L_in * sqPredRoot L_in)
      else 2 * L_in + 1 := rfl

/-- Characterization of `forrSampleWidth`. -/
theorem forrSampleWidth_eq_add (L_in : ℕ) :
    forrSampleWidth L_in = forrSampleOutStart L_in + forrSampleOutLen L_in := rfl

/-- Characterization of `forrSampleBlockSeq`. -/
theorem forrSampleBlockSeq_eq_append (L_in b : ℕ) :
    forrSampleBlockSeq L_in b =
      let n := sqPredRoot L_in
      let L := n * n
      let k := forrNumBlocksExp L
      let m := forrBlockDim L
      let bIdxOff := L_in + 2
      let outOff := L_in + 2 + k + (2 * L_in + 1)
      forrPrefixGates bIdxOff k b ++
        forrBlockGates (List.range' (2 * n + 1) L ++ List.range' bIdxOff k)
          (outOff + b * m) L_in (L_in + 1) m ++
        forrPrefixGates bIdxOff k b := rfl

/-- Characterization of `forrSampleGates`. -/
theorem forrSampleGates_eq_ite (L_in : ℕ) :
    forrSampleGates L_in =
      if forrSampleIsAct L_in then
        (frameCopyCodes 0 (forrSampleOutStart L_in) L_in).map .elem ++
          (List.range (forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in))).flatMap
            (forrSampleBlockSeq L_in)
      else (frameCopyCodes 0 L_in L_in).map .elem := rfl

/-- Stage 1 of `qcmaForrVerifier`: frames input `w` and runs `forrBlockGates` on all `K(n^2)`
blocks using wires `[2*n+1, (n+1)^2)` as row address prefix whenever `|w| = (n+1)^2` and
`n ≥ 15`. -/
noncomputable def forrSampleCircuit : UniformDualOracleCircuit := by
  let LOf (L_in : ℕ) : ℕ := sqPredRoot L_in * sqPredRoot L_in
  let kOf (L_in : ℕ) : ℕ := forrNumBlocksExp (LOf L_in)
  let KOf (L_in : ℕ) : ℕ := forrNumBlocks (LOf L_in)
  let mOf (L_in : ℕ) : ℕ := forrBlockDim (LOf L_in)
  have hn_pt := computableInPolyTime_sqPredRoot
  have hL_pt : ComputableInPolyTime LOf encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hn_pt hn_pt
  have hk_pt : ComputableInPolyTime kOf encUnary encUnary :=
    computableInPolyTime_forrNumBlocksExp.comp hL_pt
  have hK_pt : ComputableInPolyTime KOf encUnary encUnary :=
    computableInPolyTime_forrNumBlocks.comp hL_pt
  have hm_pt : ComputableInPolyTime mOf encUnary encUnary :=
    computableInPolyTime_forrBlockDim.comp hL_pt
  have hisAct_pt : ComputableInPolyTime forrSampleIsAct encUnary encBool := by
    have h1 : ComputableInPolyTime (fun L_in => decide (15 ≤ sqPredRoot L_in)) encUnary encBool :=
      ComputableInPolyTime.unary_le' (.const 15) hn_pt
    have hs := ComputableInPolyTime.unary_add' hn_pt (.const 1)
    have h2 : ComputableInPolyTime
        (fun L_in => decide ((sqPredRoot L_in + 1) * (sqPredRoot L_in + 1) = L_in))
        encUnary encBool :=
      unary_eq_polyTime (ComputableInPolyTime.unary_mul' hs hs) .id'
    exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by
        simp only [Function.comp_apply, forrSampleIsAct, Bool.and_eq_true, decide_eq_true_eq]))
  have hframeOff_pt : ComputableInPolyTime forrSampleOutStart encUnary encUnary :=
    ComputableInPolyTime.ite hisAct_pt
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' .id' (.const 2)) hk_pt)
      .id'
  have houtLen_pt : ComputableInPolyTime forrSampleOutLen encUnary encUnary :=
    ComputableInPolyTime.ite hisAct_pt
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) .id')
          (.const 1))
        (ComputableInPolyTime.unary_mul' hK_pt hm_pt))
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) .id') (.const 1))
  have hrange'_pt : ComputableInPolyTime (fun p : ℕ × ℕ => List.range' p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
    have hadd : ComputableInPolyTime (fun v : (ℕ × ℕ) × ℕ => v.1.1 + v.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.fst encUnary encUnary).comp
          (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary))
        (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary)
    refine (ComputableInPolyTime.mapWithInput (f := fun (p : ℕ × ℕ) (i : ℕ) => p.1 + i)
      (ComputableInPolyTime.range.comp (.snd encUnary encUnary)) hadd).of_enc_eq fun p => ?_
    congr 1; dsimp only [Function.comp_apply]
    exact List.ext_getElem (by simp) fun i hi _ => by simp
  have hpref_pt : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × ℕ => forrPrefixGates u.1.1 u.1.2 u.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList DualOracleGateCode.enc) := by
    have hpOff := (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
    have hk_u := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
    have hb_u := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hbw := binaryWord_polyTime hk_u (ComputableInPolyTime.unary_to_binary.comp hb_u)
    have hstep : ComputableInPolyTime
        (fun v : ((ℕ × ℕ) × ℕ) × ℕ =>
          if (binaryWord v.1.1.2 v.1.2).getD v.2 false then
            [DualOracleGateCode.elem (false, v.1.1.1 + v.2, [])]
          else [])
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
        (encList DualOracleGateCode.enc) := by
      have hcond := ComputableInPolyTime.bitsGetDWithInput
        (hbw.comp (.fst _ _)) (.snd _ _) false
      have hwire := ComputableInPolyTime.unary_add' (hpOff.comp (.fst _ _)) (.snd _ _)
      have hgate := DualOracleGateCode.computableInPolyTime_elem
        ((ComputableInPolyTime.const false).prod (hwire.prod (.const [])))
      have hsing := (ComputableInPolyTime.cons DualOracleGateCode.enc).comp (hgate.prod (.const []))
      exact ComputableInPolyTime.ite hcond hsing (.const [])
    exact (ComputableInPolyTime.flatMapWithInput
      (f := fun (u : (ℕ × ℕ) × ℕ) (i : ℕ) =>
        if (binaryWord u.1.2 u.2).getD i false then
          [DualOracleGateCode.elem (false, u.1.1 + i, [])]
        else [])
      (ComputableInPolyTime.range.comp hk_u) hstep).of_enc_eq fun _ => rfl
  have hblockSeq_pt : ComputableInPolyTime (fun p : ℕ × ℕ => forrSampleBlockSeq p.1 p.2)
      (encPair encUnary encUnary) (encList DualOracleGateCode.enc) := by
    have hLin := ComputableInPolyTime.fst encUnary encUnary
    have hb := ComputableInPolyTime.snd encUnary encUnary
    have hn := hn_pt.comp hLin
    have hL := hL_pt.comp hLin
    have hk := hk_pt.comp hLin
    have hm := hm_pt.comp hLin
    have hbIdx := ComputableInPolyTime.unary_add' hLin (.const 2)
    have hframe := ComputableInPolyTime.unary_add' hbIdx hk
    have houtOff := ComputableInPolyTime.unary_add' hframe
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hLin) (.const 1))
    have hqOff := ComputableInPolyTime.unary_add' houtOff (ComputableInPolyTime.unary_mul' hb hm)
    have htW := ComputableInPolyTime.unary_add' hLin (.const 1)
    have hsp := hpref_pt.comp ((hbIdx.prod hk).prod hb)
    have hyW := hrange'_pt.comp
      ((ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hn)
        (.const 1)).prod hL)
    have hbiW := hrange'_pt.comp (hbIdx.prod hk)
    have hqW := hrange'_pt.comp (hqOff.prod hm)
    have happN := @ComputableInPolyTime.listAppend _ encUnary
    have hconsN := @ComputableInPolyTime.cons _ encUnary
    have hprefW := happN.comp (hyW.prod hbiW)
    have haddrW := happN.comp ((happN.comp (hprefW.prod (hconsN.comp (hLin.prod (.const []))))).prod
      hqW)
    have hH := (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
      (computableInPolyTime_hadamardCodes hqOff hm)
    have hXt := DualOracleGateCode.computableInPolyTime_elem
      ((ComputableInPolyTime.const false).prod (htW.prod (.const [])))
    have hHt := DualOracleGateCode.computableInPolyTime_elem
      ((ComputableInPolyTime.const true).prod (htW.prod (.const [])))
    have hXb := DualOracleGateCode.computableInPolyTime_elem
      ((ComputableInPolyTime.const false).prod (hLin.prod (.const [])))
    have hQ := DualOracleGateCode.computableInPolyTime_extQuery haddrW htW
    have happG := @ComputableInPolyTime.listAppend _ DualOracleGateCode.enc
    have hconsG := @ComputableInPolyTime.cons _ DualOracleGateCode.enc
    have h1 := hconsG.comp (hXt.prod (hconsG.comp (hHt.prod (.const []))))
    have h2 := hconsG.comp (hQ.prod (.const []))
    have h3 := hconsG.comp (hXb.prod (.const []))
    have h4 := hconsG.comp (hHt.prod (hconsG.comp (hXt.prod (.const []))))
    have hfg : ComputableInPolyTime
        (fun p : ℕ × ℕ => forrBlockGates
          (List.range' (2 * sqPredRoot p.1 + 1) (LOf p.1) ++ List.range' (p.1 + 2) (kOf p.1))
          (p.1 + 2 + kOf p.1 + (2 * p.1 + 1) + p.2 * mOf p.1) p.1 (p.1 + 1) (mOf p.1))
        (encPair encUnary encUnary) (encList DualOracleGateCode.enc) :=
      (happG.comp ((happG.comp ((happG.comp ((happG.comp ((happG.comp ((happG.comp ((happG.comp
        ((happG.comp (hH.prod h1)).prod h2)).prod hH)).prod h3)).prod h2)).prod hH)).prod h4)).prod
        h3)).of_enc_eq fun _ =>
          congrArg (encList DualOracleGateCode.enc) (by
            simp only [Function.comp_apply, forrBlockGates_eq_append])
    exact (happG.comp ((happG.comp (hsp.prod hfg)).prod hsp)).of_enc_eq fun _ =>
      congrArg (encList DualOracleGateCode.enc) (by
        dsimp only [Function.comp_apply, forrSampleBlockSeq])
  have hgates_pt :
      ComputableInPolyTime forrSampleGates encUnary (encList DualOracleGateCode.enc) := by
    have hfc1 := (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
      (computableInPolyTime_frameCopyCodes (.const 0) hframeOff_pt .id')
    have hfc2 := (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
      (computableInPolyTime_frameCopyCodes (.const 0) .id' .id')
    have hbody := ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp hK_pt) hblockSeq_pt
    exact (ComputableInPolyTime.ite hisAct_pt
      ((ComputableInPolyTime.listAppend DualOracleGateCode.enc).comp (hfc1.prod hbody))
      hfc2).of_enc_eq fun _ =>
      congrArg (encList DualOracleGateCode.enc) (by
        dsimp only [Function.comp_apply, forrSampleGates, KOf])
  exact {
    width := forrSampleWidth
    outStart := forrSampleOutStart
    outLen := forrSampleOutLen
    gates := forrSampleGates
    computableInPolyTime_width := ComputableInPolyTime.unary_add' hframeOff_pt houtLen_pt
    computableInPolyTime_outStart := hframeOff_pt
    computableInPolyTime_outLen := houtLen_pt
    computableInPolyTime_gates := hgates_pt
    le_width := fun L_in => by dsimp only [forrSampleWidth, forrSampleOutStart]; split_ifs <;> omega
    out_le_width := fun L_in => by dsimp only [forrSampleWidth]; omega
    width_pos := fun L_in => by dsimp only [forrSampleWidth, forrSampleOutLen]; split_ifs <;> omega
    wellFormed := fun L_in g hg => by
      dsimp only [forrSampleGates] at hg
      by_cases hact : forrSampleIsAct L_in = true
      · rw [ite_eq_left hact] at hg
        have hact' : 15 ≤ sqPredRoot L_in ∧
            (sqPredRoot L_in + 1) * (sqPredRoot L_in + 1) = L_in := by
          simpa [forrSampleIsAct] using hact
        have hsq : 2 * sqPredRoot L_in + 1 + sqPredRoot L_in * sqPredRoot L_in = L_in := by
          nlinarith [hact'.2]
        rcases List.mem_append.mp hg with hfc | hbd
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hfc
          exact (isClassical_frameCopyCodes (W := forrSampleWidth L_in)
            (Or.inl (by dsimp only [forrSampleOutStart]; rw [ite_eq_left hact]; omega))
            (by
              dsimp only [forrSampleWidth, forrSampleOutStart, forrSampleOutLen]
              rw [ite_eq_left hact, ite_eq_left hact]; omega)
            (by
              dsimp only [forrSampleWidth, forrSampleOutStart, forrSampleOutLen]
              rw [ite_eq_left hact, ite_eq_left hact]; omega)
            c hc).2
        · obtain ⟨b, hb, hgb⟩ := List.mem_flatMap.mp hbd
          have hbK : b < forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in) :=
            List.mem_range.mp hb
          have hbm : b * forrBlockDim (sqPredRoot L_in * sqPredRoot L_in) +
              forrBlockDim (sqPredRoot L_in * sqPredRoot L_in) ≤
              forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in) *
              forrBlockDim (sqPredRoot L_in * sqPredRoot L_in) := by
            calc b * forrBlockDim (sqPredRoot L_in * sqPredRoot L_in) +
                  forrBlockDim (sqPredRoot L_in * sqPredRoot L_in)
                = (b + 1) * forrBlockDim (sqPredRoot L_in * sqPredRoot L_in) := by ring
              _ ≤ forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in) *
                  forrBlockDim (sqPredRoot L_in * sqPredRoot L_in) := Nat.mul_le_mul_right _ hbK
          have hW_eq : forrSampleWidth L_in =
              L_in + 2 + forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in) + (2 * L_in + 1) +
              forrNumBlocks (sqPredRoot L_in * sqPredRoot L_in) *
              forrBlockDim (sqPredRoot L_in * sqPredRoot L_in) := by
            dsimp only [forrSampleWidth, forrSampleOutStart, forrSampleOutLen]
            rw [ite_eq_left hact, ite_eq_left hact]; omega
          dsimp only [forrSampleBlockSeq] at hgb
          rcases List.mem_append.mp hgb with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact wellFormed_forrPrefixGates (by omega) g h1
            · refine wellFormed_forrBlockGates ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) g h2
              · rw [List.nodup_append]
                exact ⟨List.nodup_range', List.nodup_range', fun a ha b hb heq => by
                  subst heq
                  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
                  obtain ⟨j, hj, heq2⟩ := List.mem_range'.mp hb
                  omega⟩
              · intro i hi
                rcases List.mem_append.mp hi with hi | hi <;>
                  (obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi; omega)
              · intro i hi
                rcases List.mem_append.mp hi with hi | hi <;>
                  (obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi; omega)
              · intro hi
                rcases List.mem_append.mp hi with hi | hi <;>
                  (obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega)
              · intro hi
                rcases List.mem_append.mp hi with hi | hi <;>
                  (obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hi; omega)
          · exact wellFormed_forrPrefixGates (by omega) g h3
      · rw [ite_eq_right hact] at hg
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        exact (isClassical_frameCopyCodes (W := forrSampleWidth L_in)
          (Or.inl (by omega))
          (by
            dsimp only [forrSampleWidth, forrSampleOutStart, forrSampleOutLen]
            rw [ite_eq_right hact, ite_eq_right hact]; omega)
          (by
            dsimp only [forrSampleWidth, forrSampleOutStart, forrSampleOutLen]
            rw [ite_eq_right hact, ite_eq_right hact]; omega)
          c hc).2
  }

theorem forrSampleCircuit_width : forrSampleCircuit.width = forrSampleWidth := by rfl
theorem forrSampleCircuit_outStart : forrSampleCircuit.outStart = forrSampleOutStart := by rfl
theorem forrSampleCircuit_outLen : forrSampleCircuit.outLen = forrSampleOutLen := by rfl
theorem forrSampleCircuit_gates : forrSampleCircuit.gates = forrSampleGates := by rfl

theorem isProofFree_forrSampleCircuit : forrSampleCircuit.IsProofFree := by
  intro L_in
  rw [forrSampleCircuit_gates]
  dsimp only [forrSampleGates]
  split_ifs
  · rw [DualOracleGateCode.proofQueryCount_append, DualOracleGateCode.proofQueryCount_map_elem,
      zero_add, DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro g hg
    obtain ⟨b, _, hgb⟩ := List.mem_flatMap.mp hg
    dsimp only [forrSampleBlockSeq] at hgb
    rcases List.mem_append.mp hgb with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · have h0 := proofQueryCount_forrPrefixGates (L_in + 2)
          (forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in)) b
        rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero] at h0
        exact h0 g h1
      · have h0 := proofQueryCount_forrBlockGates
          (List.range' (2 * sqPredRoot L_in + 1) (sqPredRoot L_in * sqPredRoot L_in) ++
            List.range' (L_in + 2) (forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in)))
          (L_in + 2 + forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in) + (2 * L_in + 1) +
            b * forrBlockDim (sqPredRoot L_in * sqPredRoot L_in))
          L_in (L_in + 1) (forrBlockDim (sqPredRoot L_in * sqPredRoot L_in))
        rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero] at h0
        exact h0 g h2
    · have h0 := proofQueryCount_forrPrefixGates (L_in + 2)
        (forrNumBlocksExp (sqPredRoot L_in * sqPredRoot L_in)) b
      rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero] at h0
      exact h0 g h3
  · exact DualOracleGateCode.proofQueryCount_map_elem _

/-- Classical post-processing threshold check for `qcmaForrVerifier`: decodes `(w, sample)`,
decodes `(x, y)` from `w`, checks `x = 0^n` with `n ≥ 15` and `|y| = n^2`, counts blocks in
`sample` equal to `0^m`, and checks `3 * K ≤ 16 * (16 * m)^4 * count`. -/
@[expose] def forrThreshBool (raw : List Bool) : Bool :=
  let ws := (Decoder.pair Decoder.bits Decoder.bits).decode raw
  let xy := (Decoder.pair Decoder.bits Decoder.bits).decode ws.1
  let x := xy.1
  let y := xy.2
  let n := x.length
  let L := n * n
  let K := forrNumBlocks L
  let m := forrBlockDim L
  let cnt := ((List.range K).filter fun b =>
    ((ws.2.drop (b * m)).take m).all (fun bit => !bit)).length
  x.all (fun bit => !bit) && decide (15 ≤ n) && decide (y.length = L) &&
    decide (3 * K ≤ 16 * (16 * m) ^ 4 * cnt)

/-- Characterization of `forrThreshBool` from its decoded `(x, y)` and `sample` components. -/
theorem forrThreshBool_eq_and (raw : List Bool) :
    forrThreshBool raw =
      let ws := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let xy := (Decoder.pair Decoder.bits Decoder.bits).decode ws.1
      let x := xy.1
      let y := xy.2
      let n := x.length
      let L := n * n
      let K := forrNumBlocks L
      let m := forrBlockDim L
      let cnt := ((List.range K).filter fun b =>
        ((ws.2.drop (b * m)).take m).all (fun bit => !bit)).length
      x.all (fun bit => !bit) && decide (15 ≤ n) && decide (y.length = L) &&
        decide (3 * K ≤ 16 * (16 * m) ^ 4 * cnt) := rfl

private def forrThreshSample (raw : List Bool) : List Bool :=
  ((Decoder.pair Decoder.bits Decoder.bits).decode raw).2

private def forrThreshX (raw : List Bool) : List Bool :=
  ((Decoder.pair Decoder.bits Decoder.bits).decode
    ((Decoder.pair Decoder.bits Decoder.bits).decode raw).1).1

private def forrThreshY (raw : List Bool) : List Bool :=
  ((Decoder.pair Decoder.bits Decoder.bits).decode
    ((Decoder.pair Decoder.bits Decoder.bits).decode raw).1).2

private def forrThreshL (raw : List Bool) : ℕ :=
  (forrThreshX raw).length * (forrThreshX raw).length

private def forrThreshBlkZero (p : List Bool × ℕ) : Bool :=
  let m := forrBlockDim (forrThreshL p.1)
  (((forrThreshSample p.1).drop (p.2 * m)).take m).all fun bit => !bit

private def forrThreshCnt (raw : List Bool) : ℕ :=
  ((List.range (forrNumBlocks (forrThreshL raw))).filter fun b =>
    forrThreshBlkZero (raw, b)).length

private theorem computableInPolyTime_forrThreshSample :
    ComputableInPolyTime forrThreshSample encBits encBits :=
  ((ComputableInPolyTime.snd encBits encBits).comp
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime).of_enc_eq fun _ =>
      congrArg encBits (by dsimp only [Function.comp_apply, forrThreshSample])

private theorem computableInPolyTime_forrThreshX :
    ComputableInPolyTime forrThreshX encBits encBits :=
  ((ComputableInPolyTime.fst encBits encBits).comp
    ((Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      ((ComputableInPolyTime.fst encBits encBits).comp
        (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime))).of_enc_eq fun _ =>
      congrArg encBits (by dsimp only [Function.comp_apply, forrThreshX])

private theorem computableInPolyTime_forrThreshY :
    ComputableInPolyTime forrThreshY encBits encBits :=
  ((ComputableInPolyTime.snd encBits encBits).comp
    ((Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      ((ComputableInPolyTime.fst encBits encBits).comp
        (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime))).of_enc_eq fun _ =>
      congrArg encBits (by dsimp only [Function.comp_apply, forrThreshY])

private theorem computableInPolyTime_forrThreshL :
    ComputableInPolyTime forrThreshL encBits encUnary := by
  have hn : ComputableInPolyTime (fun raw => (forrThreshX raw).length) encBits encUnary :=
    ((ComputableInPolyTime.length encBool).comp
      (ComputableInPolyTime.bitsToList.comp computableInPolyTime_forrThreshX)).of_enc_eq fun _ =>
        congrArg encUnary (by dsimp only [Function.comp_apply])
  exact (ComputableInPolyTime.unary_mul' hn hn).of_enc_eq fun _ =>
    congrArg encUnary (by dsimp only [forrThreshL])

private theorem computableInPolyTime_forrThreshBlkZero :
    ComputableInPolyTime forrThreshBlkZero (encPair encBits encUnary) encBool := by
  have hs' := computableInPolyTime_forrThreshSample.comp (.fst encBits encUnary)
  have hm : ComputableInPolyTime (fun raw => forrBlockDim (forrThreshL raw)) encBits encUnary :=
    (computableInPolyTime_forrBlockDim.comp computableInPolyTime_forrThreshL).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hm' := hm.comp (.fst encBits encUnary)
  have hb' := ComputableInPolyTime.snd encBits encUnary
  have hdrop := ComputableInPolyTime.bitsDropWithInput hs'
    (ComputableInPolyTime.unary_mul' hb' hm')
  have htake := ComputableInPolyTime.bitsTakeWithInput hdrop hm'
  exact (ComputableInPolyTime.bitsAllWithInput htake
    (ComputableInPolyTime.bool_not.comp (.snd _ _))).of_enc_eq fun _ =>
      congrArg encBool (by dsimp only [Function.comp_apply, forrThreshBlkZero])

private theorem computableInPolyTime_forrThreshCnt :
    ComputableInPolyTime forrThreshCnt encBits encUnary := by
  have hK : ComputableInPolyTime (fun raw => forrNumBlocks (forrThreshL raw)) encBits encUnary :=
    (computableInPolyTime_forrNumBlocks.comp computableInPolyTime_forrThreshL).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  exact ((ComputableInPolyTime.length encUnary).comp
    (ComputableInPolyTime.filterWithInput (test := fun raw b => forrThreshBlkZero (raw, b))
      (ComputableInPolyTime.range.comp hK) computableInPolyTime_forrThreshBlkZero)).of_enc_eq
    fun _ => congrArg encUnary (by dsimp only [Function.comp_apply, forrThreshCnt])

theorem computableInPolyTime_forrThreshBool :
    ComputableInPolyTime forrThreshBool encBits encBool := by
  have hx := computableInPolyTime_forrThreshX
  have hy := computableInPolyTime_forrThreshY
  have hn : ComputableInPolyTime (fun raw => (forrThreshX raw).length) encBits encUnary :=
    ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hx)).of_enc_eq
      fun _ => congrArg encUnary (by dsimp only [Function.comp_apply])
  have hylen : ComputableInPolyTime (fun raw => (forrThreshY raw).length) encBits encUnary :=
    ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hy)).of_enc_eq
      fun _ => congrArg encUnary (by dsimp only [Function.comp_apply])
  have hL := computableInPolyTime_forrThreshL
  have hK : ComputableInPolyTime (fun raw => forrNumBlocks (forrThreshL raw)) encBits encUnary :=
    (computableInPolyTime_forrNumBlocks.comp hL).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hm : ComputableInPolyTime (fun raw => forrBlockDim (forrThreshL raw)) encBits encUnary :=
    (computableInPolyTime_forrBlockDim.comp hL).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hx0 : ComputableInPolyTime (fun raw => (forrThreshX raw).all fun bit => !bit)
      encBits encBool :=
    (ComputableInPolyTime.bitsAllWithInput hx
      (ComputableInPolyTime.bool_not.comp (.snd _ _))).of_enc_eq fun _ =>
        congrArg encBool (by dsimp only [Function.comp_apply])
  have hn15 := ComputableInPolyTime.unary_le' (.const 15) hn
  have hyEq := unary_eq_polyTime hylen hL
  have hKb := ComputableInPolyTime.unary_to_binary.comp hK
  have hmb := ComputableInPolyTime.unary_to_binary.comp hm
  have hcb := ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_forrThreshCnt
  have hlhs := ComputableInPolyTime.binary_mul' (.const 3) hKb
  have hm16 := ComputableInPolyTime.binary_mul' (.const 16) hmb
  have hm16_2 := ComputableInPolyTime.binary_mul' hm16 hm16
  have hm16_4 := ComputableInPolyTime.binary_mul' hm16_2 hm16_2
  have hrhs := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (.const 16) hm16_4) hcb
  have hcmp := ComputableInPolyTime.binary_le' hlhs hrhs
  have ha1 := ComputableInPolyTime.bool_and.comp (hx0.prod hn15)
  have ha2 := ComputableInPolyTime.bool_and.comp (ha1.prod hyEq)
  exact (ComputableInPolyTime.bool_and.comp (ha2.prod hcmp)).of_enc_eq fun raw =>
    congrArg encBool <| Bool.eq_iff_iff.mpr (by
      have hpow :
          ((16 * forrBlockDim (forrThreshL raw)) * (16 * forrBlockDim (forrThreshL raw))) *
            ((16 * forrBlockDim (forrThreshL raw)) * (16 * forrBlockDim (forrThreshL raw))) =
          (16 * forrBlockDim (forrThreshL raw)) ^ 4 := by ring
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      rw [hpow]
      simp only [forrThreshBool, forrThreshCnt, forrThreshBlkZero, forrThreshL, forrThreshX,
        forrThreshY, forrThreshSample, Bool.and_eq_true, decide_eq_true_eq, and_assoc])

/-! ### Deterministic Oracle PTM Runs, Query-Length Bounds, and Depth-3 `AC⁰` Circuits -/

/-- Clocked deterministic run of a `BakerGillSolovay.Candidate` on an arbitrary input `u` with all
coins fixed to `false`. -/
@[expose] def detRun (M : BakerGillSolovay.Candidate) (u : List Bool) :
    WordQueryComp Unit (List Bool) :=
  M.2.2.1.run (pure false) (fun op w => OracleComp.query (op, w)) (M.clock u.length) u

/-- A deterministic clocked run makes at most `M.clock u.length` oracle queries. -/
theorem length_queriesWith_detRun_le (M : BakerGillSolovay.Candidate) (u : List Bool)
    (O : Set (List Bool)) :
    (OracleComp.queriesWith (languageOracle O) (detRun M u)).length ≤ M.clock u.length := by
  simp only [detRun, Turing.MultiTapePTM.run, Turing.MultiTapePTM.runFrom,
    Turing.MultiTapePTM.runConfigFrom, OracleComp.queriesWith_map]
  exact Turing.MultiTapeMachine.length_queriesWith_runConfigFrom_le M.2.2.1
    (fun choices => choices false) _ _ _

/-- Every oracle query made by `detRun M u` has length at most `M.clock u.length`. -/
theorem query_len_le_of_mem_queriesWith_detRun (M : BakerGillSolovay.Candidate) (u : List Bool)
    (O : Set (List Bool)) :
    ∀ q ∈ OracleComp.queriesWith (languageOracle O) (detRun M u),
      q.2.length ≤ M.clock u.length := by
  have haux : ∀ (fuel bound : ℕ)
      (cfg : Turing.MultiTapeMachine.Config M.1 Bool (Fin M.2.1) Unit u),
      (∀ op, (cfg.channels op).queryBuffer.length ≤ bound) →
      ∀ q ∈ OracleComp.queriesWith (languageOracle O)
        (M.2.2.1.runConfigFrom (pure false) (fun op w => OracleComp.query (op, w)) fuel cfg),
      q.2.length ≤ bound + fuel := by
    intro fuel
    induction fuel with
    | zero => intro bound cfg _ q hq; simp [Turing.MultiTapePTM.runConfigFrom] at hq
    | succ fuel ih =>
      intro bound cfg hbuf q hq
      unfold Turing.MultiTapePTM.runConfigFrom at hq
      cases hs : cfg.tapes.state with
      | none =>
        simp [Turing.MultiTapeMachine.runConfigFrom, hs] at hq
      | some st =>
        simp only [Turing.MultiTapeMachine.runConfigFrom, hs, map_pure, pure_bind] at hq
        cases ha : M.2.2.1.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with
        | step action symbol move =>
          rw [ha] at hq
          have hbuf' : ∀ op, ((cfg.step action symbol move).channels op).queryBuffer.length ≤
              bound + 1 := fun op => by
            simpa only [Turing.MultiTapeMachine.Config.step, List.length_append] using
              Nat.add_le_add (hbuf op) (symbol op).length_toList_le
          exact (ih (bound + 1) _ hbuf' q hq).trans (by omega)
        | query op next =>
          rw [ha, OracleComp.queriesWith_query_bind, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact (hbuf op).trans (by omega)
          · have hbuf' : ∀ op', ((cfg.receive op next
                (languageOracle O (op, (cfg.channels op).queryBuffer))).channels
                op').queryBuffer.length ≤ bound := fun op' => by
              have h : op' = op := Subsingleton.elim op' op
              subst h
              simp [Turing.MultiTapeMachine.Config.receive]
            exact (ih bound _ hbuf' q hq').trans (by omega)
  intro q hq
  simp only [detRun, Turing.MultiTapePTM.run, Turing.MultiTapePTM.runFrom,
    OracleComp.queriesWith_map] at hq
  simpa using haux (M.clock u.length) 0 (M.2.2.1.initialConfig u)
    (fun _ => by simp [Turing.MultiTapeMachine.initialConfig]) q hq

/-- Decision tree of depth `≤ fuel` simulating `M.2.2.1.runConfigFrom` against
`oracleWithTable O_prev n (Function.update X x_star z)` as a function of row `z`. -/
noncomputable def configToTree {k m n : ℕ} {u : List Bool}
    (machine : Turing.MultiTapePTM k Bool (Fin m) Unit)
    (O_prev : Set (List Bool)) (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) :
    ℕ → Turing.MultiTapeMachine.Config k Bool (Fin m) Unit u →
      DecisionTree (Fin (2 ^ (n ^ 2))) Bool
  | 0, cfg => .leaf (decide (cfg.tapes.output = [true]))
  | fuel + 1, cfg =>
    match cfg.tapes.state with
    | none => .leaf (decide (cfg.tapes.output = [true]))
    | some st =>
      match machine.tr st cfg.tapes.inputSymbol
          cfg.tapes.workTapeSymbols cfg.answerSymbols false with
      | .step action symbol move =>
        configToTree machine O_prev X x_star fuel (cfg.step action symbol move)
      | .query op next =>
        let q := (cfg.channels op).queryBuffer
        if hq : q.length = 2 * n ^ 2 ∧ q.take (n ^ 2) = List.ofFn x_star then
          let yIdx : Fin (2 ^ (n ^ 2)) :=
            ⟨binaryValue (q.drop (n ^ 2)), by
              have hdl : (q.drop (n ^ 2)).length = n ^ 2 := by rw [List.length_drop, hq.1]; omega
              have hlt := binaryValue_lt_two_pow (q.drop (n ^ 2))
              rwa [hdl] at hlt⟩
          .node yIdx
            (configToTree machine O_prev X x_star fuel (cfg.receive op next [false]))
            (configToTree machine O_prev X x_star fuel (cfg.receive op next [true]))
        else
          let _ := Classical.decPred (· ∈ oracleWithTable O_prev n X)
          configToTree machine O_prev X x_star fuel
            (cfg.receive op next [decide (q ∈ oracleWithTable O_prev n X)])

theorem depth_configToTree_le {k m n : ℕ} {u : List Bool}
    (machine : Turing.MultiTapePTM k Bool (Fin m) Unit)
    (O_prev : Set (List Bool)) (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool)
    (fuel : ℕ) (cfg : Turing.MultiTapeMachine.Config k Bool (Fin m) Unit u) :
    (configToTree machine O_prev X x_star fuel cfg).depth ≤ fuel := by
  induction fuel generalizing cfg with
  | zero => simp [configToTree]
  | succ fuel ih =>
    unfold configToTree
    cases hs : cfg.tapes.state with
    | none => dsimp only; simp
    | some st =>
      dsimp only
      cases ha : machine.tr st cfg.tapes.inputSymbol
          cfg.tapes.workTapeSymbols cfg.answerSymbols false with
      | step action symbol move =>
        dsimp only; exact (ih _).trans (Nat.le_succ _)
      | query op next =>
        dsimp only
        split_ifs
        · simp only [DecisionTree.depth_node]
          exact Nat.succ_le_succ (max_le (ih _) (ih _))
        · exact (ih _).trans (Nat.le_succ _)

theorem eval_configToTree {k m n : ℕ} {u : List Bool}
    (machine : Turing.MultiTapePTM k Bool (Fin m) Unit)
    {O_prev : Set (List Bool)} (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2)
    (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) (z : BitString (2 ^ (n ^ 2)))
    (fuel : ℕ) (cfg : Turing.MultiTapeMachine.Config k Bool (Fin m) Unit u) :
    (configToTree machine O_prev X x_star fuel cfg).eval z = true ↔
      OracleComp.interpret (m := Id)
        (languageOracle (oracleWithTable O_prev n (Function.update X x_star z)))
        (machine.runFrom (pure false) (fun op w => OracleComp.query (op, w)) fuel cfg) =
        [true] := by
  classical
  set Oz := oracleWithTable O_prev n (Function.update X x_star z)
  induction fuel generalizing cfg with
  | zero =>
    dsimp only [configToTree]
    simp only [DecisionTree.eval_leaf, decide_eq_true_eq, Turing.MultiTapePTM.runFrom_zero,
      OracleComp.interpret_pure]
    exact Iff.rfl
  | succ fuel ih =>
    unfold configToTree
    have hrun_succ :
        machine.runFrom (pure false) (fun op w => OracleComp.query (op, w)) (fuel + 1) cfg =
          match cfg.tapes.state with
          | none => pure cfg.tapes.output
          | some st =>
            match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                cfg.answerSymbols false with
            | .step action symbol move =>
              machine.runFrom (pure false) (fun op w => OracleComp.query (op, w)) fuel
                (cfg.step action symbol move)
            | .query op next =>
              (OracleComp.query (op, (cfg.channels op).queryBuffer) :
                  WordQueryComp Unit (List Bool)) >>= fun ans =>
                machine.runFrom (pure false) (fun op w => OracleComp.query (op, w)) fuel
                  (cfg.receive op next ans) := by
      simp only [Turing.MultiTapePTM.runFrom, Turing.MultiTapePTM.runConfigFrom,
        Turing.MultiTapeMachine.runConfigFrom]
      cases cfg.tapes.state with
      | none => simp
      | some st =>
        simp only [pure_bind, map_pure]
        cases machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with
        | step action symbol move => rfl
        | query op next => simp [map_bind]
    rw [hrun_succ]
    cases hs : cfg.tapes.state with
    | none =>
      dsimp only
      simp only [DecisionTree.eval_leaf, decide_eq_true_eq, OracleComp.interpret_pure]
      exact Iff.rfl
    | some st =>
      dsimp only
      cases ha : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action symbol move =>
        dsimp only; exact ih _
      | query op next =>
        dsimp only
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, languageOracle_apply]
        dsimp only [bind, Id.instMonad]
        by_cases hq : (cfg.channels op).queryBuffer.length = 2 * n ^ 2 ∧
            (cfg.channels op).queryBuffer.take (n ^ 2) = List.ofFn x_star
        · rw [dite_eq_left hq]
          let yIdx : Fin (2 ^ (n ^ 2)) :=
            ⟨binaryValue ((cfg.channels op).queryBuffer.drop (n ^ 2)), by
              have hdl : ((cfg.channels op).queryBuffer.drop (n ^ 2)).length = n ^ 2 := by
                rw [List.length_drop, hq.1]; omega
              have hlt := binaryValue_lt_two_pow ((cfg.channels op).queryBuffer.drop (n ^ 2))
              rwa [hdl] at hlt⟩
          have hq_eq : (cfg.channels op).queryBuffer =
              List.ofFn x_star ++ binaryWord (n ^ 2) yIdx.1 := by
            have hdl : ((cfg.channels op).queryBuffer.drop (n ^ 2)).length = n ^ 2 := by
              rw [List.length_drop, hq.1]; omega
            have hbw : binaryWord (n ^ 2) yIdx.1 = (cfg.channels op).queryBuffer.drop (n ^ 2) :=
              binaryValue_injective_of_length_eq (by rw [length_binaryWord yIdx.2, hdl])
                (by simp [yIdx])
            rw [hbw, ← hq.2, List.take_append_drop]
          have hmem : ((cfg.channels op).queryBuffer ∈ Oz) ↔ z yIdx = true := by
            rw [hq_eq, mem_oracleWithTable_row hprev, Function.update_self]
          simp only [DecisionTree.eval_node]
          cases hz : z yIdx
          · have hnot : (cfg.channels op).queryBuffer ∉ Oz :=
              fun h => by rw [hmem.mp h] at hz; cases hz
            rw [decide_eq_false hnot]
            simp only [Bool.cond_false]
            exact ih (cfg.receive op next [false])
          · have hyes : (cfg.channels op).queryBuffer ∈ Oz := hmem.mpr hz
            rw [decide_eq_true hyes]
            simp only [Bool.cond_true]
            exact ih (cfg.receive op next [true])
        · rw [dite_eq_right hq]
          have hmem_iff : (cfg.channels op).queryBuffer ∈ Oz ↔
              (cfg.channels op).queryBuffer ∈ oracleWithTable O_prev n X := by
            by_cases hlen : (cfg.channels op).queryBuffer.length = 2 * n ^ 2
            · let row : Fin (n ^ 2) → Bool := fun i => (cfg.channels op).queryBuffer[i.1]'(by omega)
              have htake : (cfg.channels op).queryBuffer.take (n ^ 2) = List.ofFn row :=
                List.ext_getElem (by simp [hlen]; omega) fun i hi _ => by
                  simp [row]
              have hne : row ≠ x_star := fun h => hq ⟨hlen, by rw [htake, h]⟩
              let yIdx : Fin (2 ^ (n ^ 2)) :=
                ⟨binaryValue ((cfg.channels op).queryBuffer.drop (n ^ 2)), by
                  have hdl : ((cfg.channels op).queryBuffer.drop (n ^ 2)).length = n ^ 2 := by
                    rw [List.length_drop, hlen]; omega
                  have hlt := binaryValue_lt_two_pow ((cfg.channels op).queryBuffer.drop (n ^ 2))
                  rwa [hdl] at hlt⟩
              have hq_eq : (cfg.channels op).queryBuffer =
                  List.ofFn row ++ binaryWord (n ^ 2) yIdx.1 := by
                have hdl : ((cfg.channels op).queryBuffer.drop (n ^ 2)).length = n ^ 2 := by
                  rw [List.length_drop, hlen]; omega
                have hbw : binaryWord (n ^ 2) yIdx.1 = (cfg.channels op).queryBuffer.drop (n ^ 2) :=
                  binaryValue_injective_of_length_eq (by rw [length_binaryWord yIdx.2, hdl])
                    (by simp [yIdx])
                rw [hbw, ← htake, List.take_append_drop]
              rw [hq_eq, mem_oracleWithTable_row hprev, mem_oracleWithTable_row hprev,
                Function.update_of_ne hne]
            · rw [mem_oracleWithTable_of_length_ne hlen, mem_oracleWithTable_of_length_ne hlen]
          by_cases hmq : (cfg.channels op).queryBuffer ∈ oracleWithTable O_prev n X
          · simp only [decide_eq_true hmq, decide_eq_true (hmem_iff.mpr hmq)]
            exact ih _
          · simp only [decide_eq_false hmq, decide_eq_false (mt hmem_iff.mp hmq)]
            exact ih _

private theorem length_toDNF_le_two_pow_depth {ι : Type*} [DecidableEq ι]
    (t : DecisionTree ι Bool) : t.toDNF.length ≤ 2 ^ t.depth := by
  have haux : ∀ (t : DecisionTree ι Bool) (p : Term ι),
      (DecisionTree.toDNFAux t p).length ≤ 2 ^ t.depth := by
    intro t
    induction t with
    | leaf b => intro p; cases b <;> simp [DecisionTree.toDNFAux]
    | node i t₀ t₁ ih₀ ih₁ =>
      intro p
      simp only [DecisionTree.toDNFAux, DecisionTree.depth_node]
      cases p.lookup i with
      | some b =>
        cases b
        · exact (ih₀ p).trans (Nat.pow_le_pow_right (by omega) (by omega))
        · exact (ih₁ p).trans (Nat.pow_le_pow_right (by omega) (by omega))
      | none =>
        rw [List.length_append, pow_succ]
        have h0 : (DecisionTree.toDNFAux t₀ ((i, false) :: p)).length ≤ 2 ^ max t₀.depth t₁.depth :=
          (ih₀ _).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
        have h1 : (DecisionTree.toDNFAux t₁ ((i, true) :: p)).length ≤ 2 ^ max t₀.depth t₁.depth :=
          (ih₁ _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        omega
  exact haux t []

private theorem altFormula_size_dnf {N : ℕ} (D : DNF (Fin N)) :
    AltFormula.size (n := N) (d := 2) D = 1 + D.length := by
  simp only [AltFormula.size]
  congr 1
  induction D with
  | nil => rfl
  | cons t D ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have h0 : (List.map (fun _ : Literal (Fin N) => 0) t).sum = 0 := by
      induction t <;> simp [*]
    rw [h0]; omega

/-- **Depth-3 `AC⁰` circuit for an `NP^O` membership predicate as a function of row `x*`**:
given any `BakerGillSolovay.Candidate` `M`, witness polynomial `p_NP`, base oracle `O_prev`
(all strings of length `< 2 * n^2`), table `X`, row `x_star`, and query word `w`, the function
`z ↦ decide (∃ c, |c| = p_NP(|w|) ∧ detRun M (encPair (w, c)) accepts on O(X[x* ← z]))`
is computed by an unbounded fan-in circuit `C` of depth `≤ 3` and size
`≤ 1 + 2^(p_NP(|w|) + M.clock (2*|w| + 1 + p_NP(|w|))) + 2^(n^2)`. -/
theorem npRowLanguage_exists_circuit {n : ℕ} (M : BakerGillSolovay.Candidate)
    (p_NP : Polynomial ℕ) {O_prev : Set (List Bool)}
    (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2)
    (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) (w : List Bool) :
    ∃ C : Circuit Unbounded.signature (2 ^ (n ^ 2)) 1,
      (∀ z : BitString (2 ^ (n ^ 2)),
        (C.eval Unbounded.interpretation z) 0 = true ↔
          ∃ c : List Bool, c.length = p_NP.eval w.length ∧
            OracleComp.interpret (m := Id)
              (languageOracle (oracleWithTable O_prev n (Function.update X x_star z)))
              (detRun M (encPair encBits encBits (w, c))) = [true]) ∧
      C.depth ≤ 3 ∧
      C.size ≤ 1 + 2 ^ (p_NP.eval w.length + M.clock (2 * w.length + 1 + p_NP.eval w.length)) +
        2 ^ (n ^ 2) := by
  classical
  let pw := p_NP.eval w.length
  let clk := M.clock (2 * w.length + 1 + pw)
  let treeOf (c : List Bool) : DecisionTree (Fin (2 ^ (n ^ 2))) Bool :=
    configToTree M.2.2.1 O_prev X x_star clk
      (M.2.2.1.initialConfig (encPair encBits encBits (w, c)))
  let D : DNF (Fin (2 ^ (n ^ 2))) := (enumList pw).flatMap fun c => (treeOf c).toDNF
  obtain ⟨C, hcomp, _, hdepth, hsize⟩ := AltFormula.exists_circuit (n := 2 ^ (n ^ 2)) (d := 2) .or D
  refine ⟨C, fun z => ?_, hdepth, ?_⟩
  · have hev : (C.eval Unbounded.interpretation z) 0 = DNF.eval z D := by
      have h1 := congrFun (hcomp z) 0
      simpa [AltFormula.eval_or_eq_dnf_eval] using h1
    rw [hev, DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, hte⟩
      obtain ⟨c, hc, htc⟩ := List.mem_flatMap.mp ht
      have hclen : c.length = pw := mem_enumList.mp hc
      refine ⟨c, hclen, ?_⟩
      have hdnf : DNF.eval z (treeOf c).toDNF = true :=
        DNF.eval_eq_true_iff _ _ |>.mpr ⟨t, htc, hte⟩
      rw [DecisionTree.eval_toDNF] at hdnf
      have hlen_pair : (encPair encBits encBits (w, c)).length = 2 * w.length + 1 + pw := by
        rw [length_encPair, encBits_apply, encBits_apply, hclen]
      have hevt := eval_configToTree M.2.2.1 hprev X x_star z clk
        (M.2.2.1.initialConfig (encPair encBits encBits (w, c)))
      rw [hevt] at hdnf
      simpa [detRun, Turing.MultiTapePTM.run, hlen_pair, clk, hclen] using hdnf
    · rintro ⟨c, hclen, hacc⟩
      have hlen_pair : (encPair encBits encBits (w, c)).length = 2 * w.length + 1 + pw := by
        rw [length_encPair, encBits_apply, encBits_apply, hclen]
      have htd : (treeOf c).eval z = true := by
        rw [eval_configToTree M.2.2.1 hprev X x_star z clk]
        simpa [detRun, Turing.MultiTapePTM.run, hlen_pair, clk, hclen] using hacc
      rw [← DecisionTree.eval_toDNF, DNF.eval_eq_true_iff] at htd
      obtain ⟨t, htc, hte⟩ := htd
      exact ⟨t, List.mem_flatMap.mpr ⟨c, mem_enumList.mpr hclen, htc⟩, hte⟩
  · rw [hsize, altFormula_size_dnf]
    have hDlen : D.length ≤ 2 ^ (pw + clk) := by
      dsimp only [D]
      rw [List.length_flatMap]
      have hbound : ∀ c ∈ enumList pw, ((treeOf c).toDNF).length ≤ 2 ^ clk := fun c _ =>
        (length_toDNF_le_two_pow_depth _).trans
          (Nat.pow_le_pow_right (by omega) (depth_configToTree_le ..))
      have hsum : ((enumList pw).map fun c => ((treeOf c).toDNF).length).sum ≤
          (enumList pw).length * 2 ^ clk := by
        have := List.sum_le_length_nsmul ((enumList pw).map fun c => ((treeOf c).toDNF).length)
          (2 ^ clk) (fun a ha => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha; exact hbound c hc)
        simpa [smul_eq_mul] using this
      rw [length_enumList, ← pow_add] at hsum
      exact hsum
    dsimp only [pw, clk] at hDlen
    omega

end Papers.arxiv_2411_00946
