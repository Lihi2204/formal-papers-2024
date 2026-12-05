module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2403_02198.Defs
public import Papers.arxiv_2403_02198.TimestampCompression

public import Papers.arxiv_2403_02198.Verifier

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02198.FPSmallWitness

/-!
# Section 2.5: NP Membership for All Four IDM Problems

Combines `TimestampCompression`, `FPSmallWitness`, and `Verifier` (Lemma 1) to prove NP
membership of `BankruptcyMinimization`, `PerfectScheduling`, `BailoutMinimization`, and
`BankruptcyMaximization` across all three variants (`AoN`, `PP`, `FP`), plus unary-encoded
`PerfectScheduling` for Theorem 6(b).
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime
open IDMInstance (paidBy)
open scoped Nat

/-! ### Encoding Size Bounds for Compressed Witnesses -/

private lemma nat_le_two_pow_encLen (a : ℕ) : a ≤ 2 ^ (encNat a).length := by
  suffices a < 2 ^ a.bits.length from le_of_lt this
  induction a using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all), List.length_cons,
        pow_succ, Nat.bit_val]
      cases b <;> simp <;> omega

private lemma encIDM_initAssets_len_le (I : IDMInstance) :
    I.initAssets.length ≤ (encIDM I).length :=
  (length_le_length_encList encNat I.initAssets).trans (encIDM_initAssets_length_le I)

private lemma encIDM_debts_len_le (I : IDMInstance) :
    I.debts.length ≤ (encIDM I).length :=
  (length_le_length_encList encDebt I.debts).trans (encIDM_debts_length_le I)

private lemma maxNumericParam_compressIDM_le (I : IDMInstance) (b : ℕ) :
    maxNumericParam (compressIDM I) b ≤ 2 ^ ((encIDM I).length + (encNat b).length) := by
  set E := (encIDM I).length + (encNat b).length
  have h1 : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by norm_num)
  have hb : b ≤ 2 ^ E :=
    (nat_le_two_pow_encLen b).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdebts : ((compressIDM I).debts.foldl (fun acc d => max acc d.amount) 0) ≤ 2 ^ E := by
    suffices ∀ l : List Debt, (∀ d ∈ l, d.amount ≤ 2 ^ E) →
        ∀ init ≤ 2 ^ E, l.foldl (fun acc d => max acc d.amount) init ≤ 2 ^ E by
      refine this (compressIDM I).debts (fun d hd => ?_) 0 (Nat.zero_le _)
      simp only [compressIDM_eq, List.mem_map] at hd
      rcases hd with ⟨d₀, hd₀, rfl⟩
      have hlen : (encNat d₀.amount).length ≤ (encIDM I).length :=
        (encDebt_amount_length_le d₀).trans
          ((length_le_encList_of_mem encDebt hd₀).trans (encIDM_debts_length_le I))
      exact (nat_le_two_pow_encLen d₀.amount).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    intro l hl
    induction l with
    | nil => intro init hi; exact hi
    | cons x xs ih =>
      intro init hi
      simp only [List.foldl_cons]
      exact ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) _
        (max_le hi (hl x List.mem_cons_self))
  have hassets : ((compressIDM I).initAssets.foldl max 0) ≤ 2 ^ E := by
    suffices ∀ l : List ℕ, (∀ x ∈ l, x ≤ 2 ^ E) →
        ∀ init ≤ 2 ^ E, l.foldl max init ≤ 2 ^ E by
      refine this I.initAssets (fun x hx => ?_) 0 (Nat.zero_le _)
      have hlen : (encNat x).length ≤ (encIDM I).length :=
        (length_le_encList_of_mem encNat hx).trans (encIDM_initAssets_length_le I)
      exact (nat_le_two_pow_encLen x).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    intro l hl
    induction l with
    | nil => intro init hi; exact hi
    | cons x xs ih =>
      intro init hi
      simp only [List.foldl_cons]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _
        (max_le hi (hl x List.mem_cons_self))
  dsimp only [maxNumericParam_eq]
  omega

private lemma fpWitnessBound_le_two_pow {n m T B L : ℕ}
    (hn : n ≤ L) (hm : m ≤ L) (hT : T ≤ 2 * L) (hB : B ≤ 2 ^ L) :
    fpWitnessBound n m T B ≤ 2 ^ ((20 * L ^ 2 + 12 * L + 8) * (6 * L + 24)) := by
  dsimp only [fpWitnessBound_eq]
  set nv := m * T + n + 1
  set nr := 3 * (m * T) + 2 * (n * T) + n + m + 2
  set K := 2 * nv + nr
  have hmT : m * T ≤ 2 * L ^ 2 := by
    have := Nat.mul_le_mul hm hT; nlinarith
  have hnT : n * T ≤ 2 * L ^ 2 := by
    have := Nat.mul_le_mul hn hT; nlinarith
  have hK : K ≤ 20 * L ^ 2 + 12 * L + 8 := by omega
  have hnr : nr ≤ 20 * L ^ 2 + 12 * L + 8 := by omega
  set E := 2 * L + 8
  have h2K : K ≤ 2 ^ E := by
    have hL_all : ∀ k, k + 1 ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have hL : L + 1 ≤ 2 ^ L := hL_all L
    have hsq : (L + 1) ^ 2 ≤ 2 ^ (2 * L) := by
      calc (L + 1) ^ 2 = (L + 1) * (L + 1) := sq _
        _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hL hL
        _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
    have hK_le : K ≤ 20 * (L + 1) ^ 2 := by nlinarith
    calc K ≤ 20 * (L + 1) ^ 2 := hK_le
      _ ≤ 2 ^ 8 * 2 ^ (2 * L) := Nat.mul_le_mul (by norm_num) hsq
      _ = 2 ^ E := by rw [← pow_add]; congr 1; omega
  have hbase : nr * (B + 1) ^ 2 + 1 ≤ 2 ^ (2 * E) := by
    have hB1 : B + 1 ≤ 2 ^ (L + 1) := by
      have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]; omega
    have hBsq : (B + 1) ^ 2 ≤ 2 ^ (2 * L + 2) := by
      calc (B + 1) ^ 2 = (B + 1) * (B + 1) := sq _
        _ ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hB1 hB1
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
    have hnr_le : nr ≤ 2 ^ E := (by omega : nr ≤ K).trans h2K
    have hprod : nr * (B + 1) ^ 2 ≤ 2 ^ E * 2 ^ (2 * L + 2) := Nat.mul_le_mul hnr_le hBsq
    have hpow : 2 ^ E * 2 ^ (2 * L + 2) + 1 ≤ 2 ^ (2 * E) := by
      rw [← pow_add]
      have hle : E + (2 * L + 2) + 1 ≤ 2 * E := by omega
      have h1 : 2 ^ (E + (2 * L + 2)) + 1 ≤ 2 ^ (E + (2 * L + 2) + 1) := by
        rw [pow_succ]
        have : 1 ≤ 2 ^ (E + (2 * L + 2)) := Nat.one_le_pow _ _ (by norm_num)
        omega
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) hle)
    omega
  have h1 : K ! ≤ (2 ^ E) ^ K := (Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left h2K K)
  have h2 : (nr * (B + 1) ^ 2 + 1) ^ K ≤ (2 ^ (2 * E)) ^ K := Nat.pow_le_pow_left hbase K
  calc K ! * (nr * (B + 1) ^ 2 + 1) ^ K
      ≤ (2 ^ E) ^ K * (2 ^ (2 * E)) ^ K := Nat.mul_le_mul h1 h2
    _ = 2 ^ (E * K) * 2 ^ (2 * E * K) := by rw [← pow_mul, ← pow_mul]
    _ = 2 ^ (K * (3 * E)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((20 * L ^ 2 + 12 * L + 8) * (6 * L + 24)) := by
      apply Nat.pow_le_pow_right (by norm_num)
      exact Nat.mul_le_mul hK (by omega)

/-- Polynomial upper bound on witness bit-length for schedule tables `(d, W)`. -/
private noncomputable def schedWitnessPoly : Polynomial ℕ :=
  let expP : Polynomial ℕ :=
    (20 * Polynomial.X ^ 2 + 12 * Polynomial.X + 8) * (6 * Polynomial.X + 24) + 1
  2 * (expP + 1) + 1 + Polynomial.X * (2 * (2 * Polynomial.X * (2 * expP + 3)) + 1)

/-- Polynomial upper bound on witness bit-length for bailout + schedule tuples `(Bnum, (d, W))`. -/
private noncomputable def bailoutWitnessPoly : Polynomial ℕ :=
  let expP : Polynomial ℕ :=
    (20 * Polynomial.X ^ 2 + 12 * Polynomial.X + 8) * (6 * Polynomial.X + 24) + 1
  2 * (Polynomial.X * (2 * expP + 3)) + 1 + schedWitnessPoly

private lemma enc_table_length_le {d : ℕ} {W : List (List ℕ)} {L E : ℕ}
    (hd : d ≤ 2 ^ E) (hWlen : W.length ≤ L)
    (hW : ∀ row ∈ W, row.length ≤ 2 * L ∧ ∀ x ∈ row, x ≤ 2 ^ E) :
    (encPair encNat (encList (encList encNat)) (d, W)).length ≤
      2 * (E + 1) + 1 + L * (2 * (2 * L * (2 * E + 3)) + 1) := by
  have hdlen : (encNat d).length ≤ E + 1 := length_encNat_le_of_le_two_pow hd
  have hrow_len : ∀ row ∈ W, (encList encNat row).length ≤ 2 * L * (2 * E + 3) := by
    intro row hrow
    have h1 := length_encList_le encNat row (b := E + 1) fun x hx =>
      length_encNat_le_of_le_two_pow ((hW row hrow).2 x hx)
    have h2 := (hW row hrow).1
    calc (encList encNat row).length ≤ row.length * (2 * (E + 1) + 1) := h1
      _ ≤ (2 * L) * (2 * E + 3) := Nat.mul_le_mul h2 (by omega)
  have hW_enc : (encList (encList encNat) W).length ≤ L * (2 * (2 * L * (2 * E + 3)) + 1) := by
    have h1 := length_encList_le (encList encNat) W (b := 2 * L * (2 * E + 3)) hrow_len
    exact h1.trans (Nat.mul_le_mul_right _ hWlen)
  simp only [length_encPair]
  omega

/-- Extract a bounded `(Bnum, d, W)` table for any valid `(B, σ)` on `compressIDM I`
in any variant. -/
private lemma exists_bounded_table_witness (variant : PaymentVariant)
    {I : IDMInstance} (hI : I.IsWellFormed) (b : ℕ) {B : ℕ → ℚ} {σ : Schedule}
    (hB : (compressIDM I).IsValidBailout variant b B)
    (hval : (compressIDM I).IsValidScheduleWithBailout variant B σ) :
    ∃ (d : ℕ) (Bnum : List ℕ) (W : List (List ℕ)),
      verifyCompressedSchedule variant I Bnum d W = true ∧
      checkBailoutBudget I b Bnum d = true ∧
      countBankruptCompressed I d W = (compressIDM I).bankruptcyCount σ ∧
      (∀ v, (compressIDM I).IsBankrupt (tableSchedule d W) v ↔ (compressIDM I).IsBankrupt σ v) ∧
      d ≤ fpWitnessBound I.numNodes I.debts.length (distinctTimes I).length
        (maxNumericParam (compressIDM I) b) ∧
      Bnum.length = I.numNodes ∧
      (∀ x ∈ Bnum, x ≤ fpWitnessBound I.numNodes I.debts.length (distinctTimes I).length
        (maxNumericParam (compressIDM I) b)) ∧
      W.length = I.debts.length ∧
      (∀ row ∈ W, row.length = (distinctTimes I).length ∧
        ∀ x ∈ row, x ≤ fpWitnessBound I.numNodes I.debts.length (distinctTimes I).length
          (maxNumericParam (compressIDM I) b)) := by
  set J := compressIDM I
  have hJwf : J.IsWellFormed := compressIDM_isWellFormed I hI
  have hJT : J.lifetime = (distinctTimes I).length := compressIDM_lifetime_eq I hI
  have hJm : J.debts.length = I.debts.length := List.length_map _
  set K := fpWitnessBound I.numNodes I.debts.length (distinctTimes I).length
    (maxNumericParam J b)
  have hB_le_K : maxNumericParam J b ≤ K := by
    have hKge : maxNumericParam J b + 1 ≤
        (3 * (I.debts.length * (distinctTimes I).length) +
          2 * (I.numNodes * (distinctTimes I).length) + I.numNodes + I.debts.length + 2) *
          (maxNumericParam J b + 1) ^ 2 + 1 := by
      have h1 : 2 ≤ 3 * (I.debts.length * (distinctTimes I).length) +
          2 * (I.numNodes * (distinctTimes I).length) + I.numNodes + I.debts.length + 2 := by omega
      have h2 : maxNumericParam J b + 1 ≤ (maxNumericParam J b + 1) ^ 2 := by nlinarith
      nlinarith
    have hexp_pos : 1 ≤ 2 * (I.debts.length * (distinctTimes I).length + I.numNodes + 1) +
        (3 * (I.debts.length * (distinctTimes I).length) +
          2 * (I.numNodes * (distinctTimes I).length) + I.numNodes + I.debts.length + 2) := by omega
    have hfac : 1 ≤ (2 * (I.debts.length * (distinctTimes I).length + I.numNodes + 1) +
        (3 * (I.debts.length * (distinctTimes I).length) +
          2 * (I.numNodes * (distinctTimes I).length) + I.numNodes + I.debts.length + 2))! :=
      Nat.factorial_pos _
    have hpow : maxNumericParam J b + 1 ≤
        ((3 * (I.debts.length * (distinctTimes I).length) +
          2 * (I.numNodes * (distinctTimes I).length) + I.numNodes + I.debts.length + 2) *
          (maxNumericParam J b + 1) ^ 2 + 1) ^
          (2 * (I.debts.length * (distinctTimes I).length + I.numNodes + 1) +
            (3 * (I.debts.length * (distinctTimes I).length) +
              2 * (I.numNodes * (distinctTimes I).length) + I.numNodes + I.debts.length + 2)) :=
      hKge.trans (Nat.le_self_pow (by omega) _)
    have hmul := Nat.mul_le_mul hfac hpow
    simp only [K, fpWitnessBound_eq, one_mul] at hmul ⊢
    omega
  cases variant with
  | FP =>
    obtain ⟨d, Bnum, W, hd1, hdK, hBlen, hBK, hWlen, hWK, hB', hS', _, hbank_iff, hbank_cnt⟩ :=
      exists_small_fp_witness hJwf hB hval
    rw [hJT, hJm] at hdK hBK hWK
    rw [hJm] at hWlen
    refine ⟨d, Bnum, W, ?_, ?_, ?_, hbank_iff, hdK, hBlen, hBK, hWlen, hWK⟩
    · exact (verifyCompressedSchedule_eq_true_iff .FP I Bnum d W).mpr ⟨hI, hd1, hS'⟩
    · exact (checkBailoutBudget_eq_true_iff .FP hI b Bnum hd1).mpr hB'
    · rw [countBankruptCompressed_eq hI hd1 W, hbank_cnt]
  | PP =>
    have hBnat : ∀ v : Fin I.numNodes, ∃ n : ℕ, B v.1 = (n : ℚ) := fun v => hB.1 v.1 v.2
    choose bfn hbfn using hBnat
    have hSnat : ∀ (e : Fin J.debts.length) (t : Fin (distinctTimes I).length),
        ∃ n : ℕ, σ e.1 (t.1 + 1) = (n : ℚ) := fun e t => hval.1 e (t.1 + 1) (by omega) (by omega)
    choose sfn hsfn using hSnat
    let Bnum : List ℕ := (List.finRange I.numNodes).map bfn
    let W : List (List ℕ) := (List.finRange J.debts.length).map fun e =>
      (List.finRange (distinctTimes I).length).map fun t => sfn e t
    have hBeq : ∀ v < I.numNodes, tableBailout 1 Bnum v = B v := by
      intro v hv
      dsimp only [tableBailout_eq]
      rw [List.getD_eq_getElem _ _ (by simp [Bnum, hv])]
      simp only [Bnum, List.getElem_map, List.getElem_finRange, Nat.cast_one, div_one]
      exact (hbfn ⟨v, hv⟩).symm
    have hSeq : ∀ (e : Fin J.debts.length) (t : ℕ), 1 ≤ t → t ≤ J.lifetime →
        tableSchedule 1 W e.1 t = σ e.1 t := by
      intro e t ht1 ht2
      dsimp only [tableSchedule_eq, tableEntry_eq]
      simp only [show t ≠ 0 by omega, ↓reduceIte, Nat.cast_one, div_one]
      rw [List.getD_eq_getElem W [] (by simp [W, e.2])]
      simp only [W, List.getElem_map, List.getElem_finRange]
      rw [List.getD_eq_getElem _ 0 (by simp; omega)]
      simp only [List.getElem_map, List.getElem_finRange]
      have h := hsfn e ⟨t - 1, by omega⟩
      simp only [Nat.sub_add_cancel ht1] at h
      exact h.symm
    have hpaid_eq : ∀ (e : Fin J.debts.length) (t : ℕ), t ≤ J.lifetime →
        paidBy (tableSchedule 1 W) e.1 t = paidBy σ e.1 t := by
      intro e t ht
      unfold paidBy
      apply Finset.sum_congr rfl
      intro τ hτ
      have hτ' := Finset.mem_Icc.mp hτ
      exact hSeq e τ hτ'.1 (hτ'.2.trans ht)
    have hcash_eq : ∀ v < I.numNodes, ∀ t ≤ J.lifetime,
        J.cashWithBailout (tableBailout 1 Bnum) (tableSchedule 1 W) v t =
          J.cashWithBailout B σ v t := by
      intro v hv t ht
      dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
      rw [hBeq v hv]
      congr 1
      apply Finset.sum_congr rfl
      intro τ hτ
      have hτ' := Finset.mem_Icc.mp hτ
      congr 1 <;>
      · apply Finset.sum_congr rfl
        intro e _
        split_ifs
        · exact hSeq e τ hτ'.1 (hτ'.2.trans ht)
        · rfl
    have hB' : J.IsValidBailout .PP b (tableBailout 1 Bnum) := by
      refine ⟨fun v hv => ⟨Bnum.getD v 0, by simp [tableBailout_eq]⟩, ?_⟩
      calc ∑ v ∈ Finset.range J.numNodes, tableBailout 1 Bnum v
          = ∑ v ∈ Finset.range J.numNodes, B v :=
            Finset.sum_congr rfl fun v hv => hBeq v (Finset.mem_range.mp hv)
        _ ≤ (b : ℚ) := hB.2
    have hS' : J.IsValidScheduleWithBailout .PP (tableBailout 1 Bnum) (tableSchedule 1 W) := by
      refine ⟨fun e t ht1 ht2 => by rw [hSeq e t ht1 ht2]; exact hval.1 e t ht1 ht2,
        fun v hv t ht => by rw [hcash_eq v hv t ht]; exact hval.2.1 v hv t ht,
        fun e => by
          dsimp only [IDMInstance.totalPaid_eq]; rw [hpaid_eq e J.lifetime le_rfl];
            exact hval.2.2.1 e,
        fun e t ht1 hlt => by
          have ht2 : t ≤ J.lifetime := by
            have h1 := (hJwf.2 J.debts[e] (List.getElem_mem e.2)).2.2.2.2
            have h2 := J.le_lifetime_of_mem (List.getElem_mem e.2)
            dsimp only [Fin.getElem_fin] at h1 hlt; omega
          rw [hSeq e t ht1 ht2]; exact hval.2.2.2.1 e t ht1 hlt,
        fun v hv t ⟨ht1, ht2, e, hdeb, ⟨hdle, htT, hpaid⟩, hcash⟩ =>
          hval.2.2.2.2 v hv t ⟨ht1, ht2, e, hdeb,
            ⟨hdle, htT, by rwa [hpaid_eq e t ht2] at hpaid⟩,
            by rwa [hcash_eq v hv t ht2] at hcash⟩⟩
    have hbank_iff : ∀ v, J.IsBankrupt (tableSchedule 1 W) v ↔ J.IsBankrupt σ v := by
      intro v; dsimp only [IDMInstance.IsBankrupt_eq, IDMInstance.IsBankruptAt_eq,
        IDMInstance.IsOverdue_eq]
      constructor <;> rintro ⟨t, e, hdeb, hdle, htT, hpaid⟩
      · exact ⟨t, e, hdeb, hdle, htT, by rwa [hpaid_eq e t htT] at hpaid⟩
      · exact ⟨t, e, hdeb, hdle, htT, by rwa [hpaid_eq e t htT]⟩
    have hbank_cnt : J.bankruptcyCount (tableSchedule 1 W) = J.bankruptcyCount σ :=
      IDMInstance.bankruptcyCount_congr rfl fun v _ => hbank_iff v
    refine ⟨1, Bnum, W,
      (verifyCompressedSchedule_eq_true_iff .PP I Bnum 1 W).mpr ⟨hI, rfl, hS'⟩,
      (checkBailoutBudget_eq_true_iff .PP hI b Bnum rfl).mpr hB',
      by rw [countBankruptCompressed_eq hI le_rfl W, hbank_cnt],
      hbank_iff, (one_le_maxNumericParam J b).trans hB_le_K, by simp [Bnum], ?_,
      by simp [W, hJm], ?_⟩
    · intro x hx
      simp only [Bnum, List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with ⟨v, rfl⟩
      have hle : (bfn v : ℚ) ≤ (b : ℚ) := by
        calc (bfn v : ℚ) = B v.1 := (hbfn v).symm
          _ ≤ ∑ u ∈ Finset.range J.numNodes, B u :=
            Finset.single_le_sum (fun u hu => hB.nonneg (Finset.mem_range.mp hu))
              (Finset.mem_range.mpr v.2)
          _ ≤ (b : ℚ) := hB.2
      have hleN : bfn v ≤ b := by exact_mod_cast hle
      exact (hleN.trans (b_le_maxNumericParam J b)).trans hB_le_K
    · intro row hrow
      simp only [W, List.mem_map, List.mem_finRange, true_and] at hrow
      rcases hrow with ⟨e, rfl⟩
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with ⟨t, rfl⟩
      have hle : (sfn e t : ℚ) ≤ (J.debts[e].amount : ℚ) := by
        calc (sfn e t : ℚ) = σ e.1 (t.1 + 1) := (hsfn e t).symm
          _ ≤ J.totalPaid σ e.1 :=
            Finset.single_le_sum
              (fun τ hτ => hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          _ ≤ (J.debts[e].amount : ℚ) := hval.2.2.1 e
      have hleN : sfn e t ≤ J.debts[e].amount := by exact_mod_cast hle
      exact (hleN.trans (amount_le_maxNumericParam (List.getElem_mem e.2) b)).trans hB_le_K
  | AoN =>
    have hBnat : ∀ v : Fin I.numNodes, ∃ n : ℕ, B v.1 = (n : ℚ) := fun v => hB.1 v.1 v.2
    choose bfn hbfn using hBnat
    have hSnat : ∀ (e : Fin J.debts.length) (t : Fin (distinctTimes I).length),
        ∃ n : ℕ, σ e.1 (t.1 + 1) = (n : ℚ) := by
      intro e t
      rcases hval.1 e (t.1 + 1) (by omega) (by omega) with h0 | ha
      · exact ⟨0, by simpa using h0⟩
      · exact ⟨J.debts[e].amount, ha⟩
    choose sfn hsfn using hSnat
    let Bnum : List ℕ := (List.finRange I.numNodes).map bfn
    let W : List (List ℕ) := (List.finRange J.debts.length).map fun e =>
      (List.finRange (distinctTimes I).length).map fun t => sfn e t
    have hBeq : ∀ v < I.numNodes, tableBailout 1 Bnum v = B v := by
      intro v hv
      dsimp only [tableBailout_eq]
      rw [List.getD_eq_getElem _ _ (by simp [Bnum, hv])]
      simp only [Bnum, List.getElem_map, List.getElem_finRange, Nat.cast_one, div_one]
      exact (hbfn ⟨v, hv⟩).symm
    have hSeq : ∀ (e : Fin J.debts.length) (t : ℕ), 1 ≤ t → t ≤ J.lifetime →
        tableSchedule 1 W e.1 t = σ e.1 t := by
      intro e t ht1 ht2
      dsimp only [tableSchedule_eq, tableEntry_eq]
      simp only [show t ≠ 0 by omega, ↓reduceIte, Nat.cast_one, div_one]
      rw [List.getD_eq_getElem W [] (by simp [W, e.2])]
      simp only [W, List.getElem_map, List.getElem_finRange]
      rw [List.getD_eq_getElem _ 0 (by simp; omega)]
      simp only [List.getElem_map, List.getElem_finRange]
      have h := hsfn e ⟨t - 1, by omega⟩
      simp only [Nat.sub_add_cancel ht1] at h
      exact h.symm
    have hpaid_eq : ∀ (e : Fin J.debts.length) (t : ℕ), t ≤ J.lifetime →
        paidBy (tableSchedule 1 W) e.1 t = paidBy σ e.1 t := by
      intro e t ht
      unfold paidBy
      apply Finset.sum_congr rfl
      intro τ hτ
      have hτ' := Finset.mem_Icc.mp hτ
      exact hSeq e τ hτ'.1 (hτ'.2.trans ht)
    have hcash_eq : ∀ v < I.numNodes, ∀ t ≤ J.lifetime,
        J.cashWithBailout (tableBailout 1 Bnum) (tableSchedule 1 W) v t =
          J.cashWithBailout B σ v t := by
      intro v hv t ht
      dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
      rw [hBeq v hv]
      congr 1
      apply Finset.sum_congr rfl
      intro τ hτ
      have hτ' := Finset.mem_Icc.mp hτ
      congr 1 <;>
      · apply Finset.sum_congr rfl
        intro e _
        split_ifs
        · exact hSeq e τ hτ'.1 (hτ'.2.trans ht)
        · rfl
    have hB' : J.IsValidBailout .AoN b (tableBailout 1 Bnum) := by
      refine ⟨fun v hv => ⟨Bnum.getD v 0, by simp [tableBailout_eq]⟩, ?_⟩
      calc ∑ v ∈ Finset.range J.numNodes, tableBailout 1 Bnum v
          = ∑ v ∈ Finset.range J.numNodes, B v :=
            Finset.sum_congr rfl fun v hv => hBeq v (Finset.mem_range.mp hv)
        _ ≤ (b : ℚ) := hB.2
    have hS' : J.IsValidScheduleWithBailout .AoN (tableBailout 1 Bnum) (tableSchedule 1 W) := by
      refine ⟨fun e t ht1 ht2 => by rw [hSeq e t ht1 ht2]; exact hval.1 e t ht1 ht2,
        fun v hv t ht => by rw [hcash_eq v hv t ht]; exact hval.2.1 v hv t ht,
        fun e => by
          dsimp only [IDMInstance.totalPaid_eq]; rw [hpaid_eq e J.lifetime le_rfl];
            exact hval.2.2.1 e,
        fun e t ht1 hlt => by
          have ht2 : t ≤ J.lifetime := by
            have h1 := (hJwf.2 J.debts[e] (List.getElem_mem e.2)).2.2.2.2
            have h2 := J.le_lifetime_of_mem (List.getElem_mem e.2)
            dsimp only [Fin.getElem_fin] at h1 hlt; omega
          rw [hSeq e t ht1 ht2]; exact hval.2.2.2.1 e t ht1 hlt,
        fun v hv t ⟨ht1, ht2, e, hdeb, ⟨hdle, htT, hpaid⟩, hcash⟩ =>
          hval.2.2.2.2 v hv t ⟨ht1, ht2, e, hdeb,
            ⟨hdle, htT, by rwa [hpaid_eq e t ht2] at hpaid⟩,
            by rwa [hcash_eq v hv t ht2] at hcash⟩⟩
    have hbank_iff : ∀ v, J.IsBankrupt (tableSchedule 1 W) v ↔ J.IsBankrupt σ v := by
      intro v; dsimp only [IDMInstance.IsBankrupt_eq, IDMInstance.IsBankruptAt_eq,
        IDMInstance.IsOverdue_eq]
      constructor <;> rintro ⟨t, e, hdeb, hdle, htT, hpaid⟩
      · exact ⟨t, e, hdeb, hdle, htT, by rwa [hpaid_eq e t htT] at hpaid⟩
      · exact ⟨t, e, hdeb, hdle, htT, by rwa [hpaid_eq e t htT]⟩
    have hbank_cnt : J.bankruptcyCount (tableSchedule 1 W) = J.bankruptcyCount σ :=
      IDMInstance.bankruptcyCount_congr rfl fun v _ => hbank_iff v
    refine ⟨1, Bnum, W,
      (verifyCompressedSchedule_eq_true_iff .AoN I Bnum 1 W).mpr ⟨hI, rfl, hS'⟩,
      (checkBailoutBudget_eq_true_iff .AoN hI b Bnum rfl).mpr hB',
      by rw [countBankruptCompressed_eq hI le_rfl W, hbank_cnt],
      hbank_iff, (one_le_maxNumericParam J b).trans hB_le_K, by simp [Bnum], ?_,
      by simp [W, hJm], ?_⟩
    · intro x hx
      simp only [Bnum, List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with ⟨v, rfl⟩
      have hle : (bfn v : ℚ) ≤ (b : ℚ) := by
        calc (bfn v : ℚ) = B v.1 := (hbfn v).symm
          _ ≤ ∑ u ∈ Finset.range J.numNodes, B u :=
            Finset.single_le_sum (fun u hu => hB.nonneg (Finset.mem_range.mp hu))
              (Finset.mem_range.mpr v.2)
          _ ≤ (b : ℚ) := hB.2
      have hleN : bfn v ≤ b := by exact_mod_cast hle
      exact (hleN.trans (b_le_maxNumericParam J b)).trans hB_le_K
    · intro row hrow
      simp only [W, List.mem_map, List.mem_finRange, true_and] at hrow
      rcases hrow with ⟨e, rfl⟩
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_map, List.mem_finRange, true_and] at hx
      rcases hx with ⟨t, rfl⟩
      have hle : (sfn e t : ℚ) ≤ (J.debts[e].amount : ℚ) := by
        calc (sfn e t : ℚ) = σ e.1 (t.1 + 1) := (hsfn e t).symm
          _ ≤ J.totalPaid σ e.1 :=
            Finset.single_le_sum
              (fun τ hτ => hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          _ ≤ (J.debts[e].amount : ℚ) := hval.2.2.1 e
      have hleN : sfn e t ≤ J.debts[e].amount := by exact_mod_cast hle
      exact (hleN.trans (amount_le_maxNumericParam (List.getElem_mem e.2) b)).trans hB_le_K

/-! ### NP Membership for All Four IDM Problems Across All Three Variants -/

private def schedDecoder : Decoder (encPair encNat (encList (encList encNat))) :=
  Decoder.pair Decoder.nat (Decoder.list (Decoder.list Decoder.nat))

private def bailoutSchedDecoder :
    Decoder (encPair (encList encNat) (encPair encNat (encList (encList encNat)))) :=
  Decoder.pair (Decoder.list Decoder.nat) schedDecoder

private lemma tableBailout_nil (d : ℕ) : tableBailout d [] = fun _ => 0 := by
  funext v; simp [tableBailout_eq]

private lemma encIDM_le_encIDMBound (I : IDMInstance) (k : ℕ) :
    (encIDM I).length ≤ (encIDMBound (I, k)).length := by
  simp only [encIDMBound_eq, length_encPair]; omega

private lemma encIDM_add_encNat_le_encIDMBound (I : IDMInstance) (k : ℕ) :
    (encIDM I).length + (encNat k).length ≤ (encIDMBound (I, k)).length := by
  simp only [encIDMBound_eq, length_encPair]; omega

/-- **Section 2.5**: `BankruptcyMinimization variant` is in `NP` for all
`variant ∈ {AoN, PP, FP}`. -/
theorem bankruptcyMinimization_mem_NP (variant : PaymentVariant) :
    BankruptcyMinimization variant ∈ NP encIDMBound := by
  let check : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) → Bool :=
    fun x =>
      verifyCompressedSchedule variant x.1.1 [] x.2.1 x.2.2 &&
        decide (countBankruptCompressed x.1.1 x.2.1 x.2.2 ≤ x.1.2)
  have hcheck_pt : ComputableInPolyTime check
      (encPair encIDMBound (encPair encNat (encList (encList encNat)))) encBool := by
    dsimp only [check]
    let encW := encPair encNat (encList (encList encNat))
    let encIn := encPair encIDMBound encW
    have hI : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) => x.1.1) encIn encIDM :=
      (fst encIDM encNat).comp (fst encIDMBound encW)
    have hk : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) => x.1.2) encIn encNat :=
      (snd encIDM encNat).comp (fst encIDMBound encW)
    have hw : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) => x.2) encIn encW :=
      snd encIDMBound encW
    have h1 : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          verifyCompressedSchedule variant x.1.1 [] x.2.1 x.2.2) encIn encBool :=
      (hI.prod ((const ([] : List ℕ)).prod hw)).trans
        (computableInPolyTime_verifyCompressedSchedule variant)
    have hcntU : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          countBankruptCompressed x.1.1 x.2.1 x.2.2) encIn encUnary :=
      (hI.prod hw).trans computableInPolyTime_countBankruptCompressed
    have hcntB : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          countBankruptCompressed x.1.1 x.2.1 x.2.2) encIn encNat :=
      unary_to_binary.comp hcntU
    have hle : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          decide (countBankruptCompressed x.1.1 x.2.1 x.2.2 ≤ x.1.2)) encIn encBool :=
      (hcntB.prod hk).trans (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encNat encNat) encBool by fun_prop)
    exact (h1.prod hle).trans (show ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool by fun_prop)
  let R : (IDMInstance × ℕ) → (ℕ × List (List ℕ)) → Prop := fun p w => check (p, w) = true
  have heq_set : BankruptcyMinimization variant = {p | ∃ w, R p w} := by
    ext ⟨I, k⟩
    simp only [Set.mem_ofPred_eq, R, check, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hmem
      have hI : I.IsWellFormed := hmem.1
      obtain ⟨_, σ', hval', hcnt'⟩ :=
        (compressIDM_mem_bankruptcyMinimization_iff variant hI k).mpr hmem
      have hB0 : (compressIDM I).IsValidBailout variant 0 (fun _ => 0) :=
        ⟨fun _ _ => by cases variant <;> first | exact ⟨0, rfl⟩ | exact le_rfl, by simp⟩
      obtain ⟨d, Bnum, W, hv, hbud, hcntW, _, _, _, _, _, _⟩ :=
        exists_bounded_table_witness variant hI 0 hB0 hval'
      -- Note: for B = 0, we can also check with `Bnum = []` since `Bnum` is zero!
      -- Wait: in FP, `Bnum` satisfies `∑ Bnum ≤ d * 0 = 0`, so every `Bnum.getD v 0 = 0`!
      have hB0_all : ∀ v < I.numNodes, Bnum.getD v 0 = 0 := by
        have hbud' := (checkBailoutBudget_eq_true_iff variant hI 0 Bnum
          ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1).mp hbud
        intro v hv'
        have h0 : tableBailout d Bnum v = 0 := by
          have hnn : ∀ u ∈ Finset.range (compressIDM I).numNodes, 0 ≤ tableBailout d Bnum u :=
            fun u hu => hbud'.nonneg (Finset.mem_range.mp hu)
          have hle0 : ∑ u ∈ Finset.range (compressIDM I).numNodes, tableBailout d Bnum u ≤ 0 := by
            simpa using hbud'.2
          have hsum0 : ∑ u ∈ Finset.range (compressIDM I).numNodes, tableBailout d Bnum u = 0 :=
            le_antisymm hle0 (Finset.sum_nonneg hnn)
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v (Finset.mem_range.mpr hv')
        have hd1 : 1 ≤ d := by
          have := ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1
          cases variant <;> simp at this <;> omega
        have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        dsimp only [tableBailout_eq] at h0
        rw [div_eq_zero_iff] at h0
        rcases h0 with h1 | h2
        · exact_mod_cast h1
        · exact absurd h2 hdQ
      have hv_nil : verifyCompressedSchedule variant I [] d W = true := by
        obtain ⟨_, hden, hS'⟩ := (verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv
        refine (verifyCompressedSchedule_eq_true_iff variant I [] d W).mpr ⟨hI, hden, ?_⟩
        have hcash_eq : ∀ v < (compressIDM I).numNodes, ∀ t,
            (compressIDM I).cashWithBailout (tableBailout d []) (tableSchedule d W) v t =
              (compressIDM I).cashWithBailout (tableBailout d Bnum) (tableSchedule d W) v t := by
          intro v hv' t
          dsimp only [IDMInstance.cashWithBailout_eq, tableBailout_eq]
          rw [hB0_all v hv']
          simp
        refine ⟨hS'.1, fun v hv' t ht => by rw [hcash_eq v hv' t]; exact hS'.2.1 v hv' t ht,
          hS'.2.2.1, hS'.2.2.2.1, fun v hv' t ⟨ht1, ht2, e, hdeb, hov, hc⟩ =>
            hS'.2.2.2.2 v hv' t ⟨ht1, ht2, e, hdeb, hov, by rwa [← hcash_eq v hv' t]⟩⟩
      dsimp only at hcnt'
      exact ⟨(d, W), hv_nil, by dsimp only; omega⟩
    · rintro ⟨⟨d, W⟩, hv, hcnt⟩
      obtain ⟨hI, hden, hS'⟩ := (verifyCompressedSchedule_eq_true_iff variant I [] d W).mp hv
      have hd1 : 1 ≤ d := by cases variant <;> simp at hden <;> omega
      rw [countBankruptCompressed_eq hI hd1 W] at hcnt
      rw [tableBailout_nil] at hS'
      exact (compressIDM_mem_bankruptcyMinimization_iff variant hI k).mp
        ⟨compressIDM_isWellFormed I hI, tableSchedule d W, hS', hcnt⟩
  rw [heq_set]
  refine mem_NP_of_witness (p := schedWitnessPoly) schedDecoder hcheck_pt (fun _ _ => Iff.rfl) ?_
  rintro ⟨I, k⟩ ⟨d₀, W₀⟩ hR
  have hmem : (I, k) ∈ BankruptcyMinimization variant := by
    rw [heq_set]; exact ⟨(d₀, W₀), hR⟩
  have hI : I.IsWellFormed := hmem.1
  obtain ⟨_, σ', hval', hcnt'⟩ :=
    (compressIDM_mem_bankruptcyMinimization_iff variant hI k).mpr hmem
  have hB0 : (compressIDM I).IsValidBailout variant 0 (fun _ => 0) :=
    ⟨fun _ _ => by cases variant <;> first | exact ⟨0, rfl⟩ | exact le_rfl, by simp⟩
  obtain ⟨d, Bnum, W, hv, hbud, hcntW, _, hdK, _, _, hWlen, hWK⟩ :=
    exists_bounded_table_witness variant hI 0 hB0 hval'
  have hB0_all : ∀ v < I.numNodes, Bnum.getD v 0 = 0 := by
    have hb := (checkBailoutBudget_eq_true_iff variant hI 0 Bnum
      ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1).mp hbud
    intro v hv'
    have hnn : ∀ u ∈ Finset.range (compressIDM I).numNodes, 0 ≤ tableBailout d Bnum u :=
      fun u hu => hb.nonneg (Finset.mem_range.mp hu)
    have hsum0 : ∑ u ∈ Finset.range (compressIDM I).numNodes, tableBailout d Bnum u = 0 :=
      le_antisymm (by simpa using hb.2) (Finset.sum_nonneg hnn)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v (Finset.mem_range.mpr hv')
    have hd1 : 1 ≤ d := by
      have := ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1
      cases variant <;> simp at this <;> omega
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    dsimp only [tableBailout_eq] at h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h1 | h2
    · exact_mod_cast h1
    · exact absurd h2 hdQ
  have hv_nil : verifyCompressedSchedule variant I [] d W = true := by
    obtain ⟨_, hden, hS'⟩ := (verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv
    refine (verifyCompressedSchedule_eq_true_iff variant I [] d W).mpr ⟨hI, hden, ?_⟩
    have hcash_eq : ∀ v < (compressIDM I).numNodes, ∀ t,
        (compressIDM I).cashWithBailout (tableBailout d []) (tableSchedule d W) v t =
          (compressIDM I).cashWithBailout (tableBailout d Bnum) (tableSchedule d W) v t := by
      intro v hv' t; dsimp only [IDMInstance.cashWithBailout_eq, tableBailout_eq];
        rw [hB0_all v hv']; simp
    refine ⟨hS'.1, fun v hv' t ht => by rw [hcash_eq v hv' t]; exact hS'.2.1 v hv' t ht,
      hS'.2.2.1, hS'.2.2.2.1, fun v hv' t ⟨ht1, ht2, e, hdeb, hov, hc⟩ =>
        hS'.2.2.2.2 v hv' t ⟨ht1, ht2, e, hdeb, hov, by rwa [← hcash_eq v hv' t]⟩⟩
  dsimp only at hcnt'
  refine ⟨(d, W),
    by simp only [R, check, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv_nil, by omega⟩, ?_⟩
  set L := (encIDMBound (I, k)).length
  have hIlen : (encIDM I).length ≤ L := encIDM_le_encIDMBound I k
  have hnL : I.numNodes ≤ L := (hI.1 ▸ encIDM_initAssets_len_le I).trans hIlen
  have hmL : I.debts.length ≤ L := (encIDM_debts_len_le I).trans hIlen
  have hTL : (distinctTimes I).length ≤ 2 * L := (distinctTimes_length_le I).trans (by omega)
  have hBL : maxNumericParam (compressIDM I) 0 ≤ 2 ^ L := by
    have h1 := maxNumericParam_compressIDM_le I 0
    have h0 : (encNat 0).length = 0 := by decide
    rw [h0, Nat.add_zero] at h1
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hIlen)
  set E := (20 * L ^ 2 + 12 * L + 8) * (6 * L + 24) + 1
  have hKE : fpWitnessBound I.numNodes I.debts.length (distinctTimes I).length
      (maxNumericParam (compressIDM I) 0) ≤ 2 ^ E :=
    (fpWitnessBound_le_two_pow hnL hmL hTL hBL).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlen_le := enc_table_length_le (L := L) (E := E) (hdK.trans hKE) (hWlen ▸ hmL)
    fun row hrow => ⟨(hWK row hrow).1.trans_le hTL, fun x hx => ((hWK row hrow).2 x hx).trans hKE⟩
  refine hlen_le.trans (le_of_eq ?_)
  simp [schedWitnessPoly, E]

/-- **Section 2.5**: `BankruptcyMaximization variant` is in `NP` for all
`variant ∈ {AoN, PP, FP}`. -/
theorem bankruptcyMaximization_mem_NP (variant : PaymentVariant) :
    BankruptcyMaximization variant ∈ NP encIDMBound := by
  let check : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) → Bool :=
    fun x =>
      verifyCompressedSchedule variant x.1.1 [] x.2.1 x.2.2 &&
        decide (x.1.2 ≤ countBankruptCompressed x.1.1 x.2.1 x.2.2)
  have hcheck_pt : ComputableInPolyTime check
      (encPair encIDMBound (encPair encNat (encList (encList encNat)))) encBool := by
    dsimp only [check]
    let encW := encPair encNat (encList (encList encNat))
    let encIn := encPair encIDMBound encW
    have hI : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) => x.1.1) encIn encIDM :=
      (fst encIDM encNat).comp (fst encIDMBound encW)
    have hk : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) => x.1.2) encIn encNat :=
      (snd encIDM encNat).comp (fst encIDMBound encW)
    have hw : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) => x.2) encIn encW :=
      snd encIDMBound encW
    have h1 : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          verifyCompressedSchedule variant x.1.1 [] x.2.1 x.2.2) encIn encBool :=
      (hI.prod ((const ([] : List ℕ)).prod hw)).trans
        (computableInPolyTime_verifyCompressedSchedule variant)
    have hcntU : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          countBankruptCompressed x.1.1 x.2.1 x.2.2) encIn encUnary :=
      (hI.prod hw).trans computableInPolyTime_countBankruptCompressed
    have hcntB : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          countBankruptCompressed x.1.1 x.2.1 x.2.2) encIn encNat :=
      unary_to_binary.comp hcntU
    have hle : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (ℕ × List (List ℕ)) =>
          decide (x.1.2 ≤ countBankruptCompressed x.1.1 x.2.1 x.2.2)) encIn encBool :=
      (hk.prod hcntB).trans (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encNat encNat) encBool by fun_prop)
    exact (h1.prod hle).trans (show ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool by fun_prop)
  let R : (IDMInstance × ℕ) → (ℕ × List (List ℕ)) → Prop := fun p w => check (p, w) = true
  have heq_set : BankruptcyMaximization variant = {p | ∃ w, R p w} := by
    ext ⟨I, k⟩
    simp only [Set.mem_ofPred_eq, R, check, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hmem
      have hI : I.IsWellFormed := hmem.1
      obtain ⟨_, σ', hval', hcnt'⟩ :=
        (compressIDM_mem_bankruptcyMaximization_iff variant hI k).mpr hmem
      have hB0 : (compressIDM I).IsValidBailout variant 0 (fun _ => 0) :=
        ⟨fun _ _ => by cases variant <;> first | exact ⟨0, rfl⟩ | exact le_rfl, by simp⟩
      obtain ⟨d, Bnum, W, hv, hbud, hcntW, _, _, _, _, _, _⟩ :=
        exists_bounded_table_witness variant hI 0 hB0 hval'
      have hB0_all : ∀ v < I.numNodes, Bnum.getD v 0 = 0 := by
        have hb := (checkBailoutBudget_eq_true_iff variant hI 0 Bnum
          ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1).mp hbud
        intro v hv'
        have hnn : ∀ u ∈ Finset.range (compressIDM I).numNodes, 0 ≤ tableBailout d Bnum u :=
          fun u hu => hb.nonneg (Finset.mem_range.mp hu)
        have hsum0 : ∑ u ∈ Finset.range (compressIDM I).numNodes, tableBailout d Bnum u = 0 :=
          le_antisymm (by simpa using hb.2) (Finset.sum_nonneg hnn)
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v (Finset.mem_range.mpr hv')
        have hd1 : 1 ≤ d := by
          have := ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1
          cases variant <;> simp at this <;> omega
        have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        dsimp only [tableBailout_eq] at h0
        rw [div_eq_zero_iff] at h0
        rcases h0 with h1 | h2
        · exact_mod_cast h1
        · exact absurd h2 hdQ
      have hv_nil : verifyCompressedSchedule variant I [] d W = true := by
        obtain ⟨_, hden, hS'⟩ := (verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv
        refine (verifyCompressedSchedule_eq_true_iff variant I [] d W).mpr ⟨hI, hden, ?_⟩
        have hcash_eq : ∀ v < (compressIDM I).numNodes, ∀ t,
            (compressIDM I).cashWithBailout (tableBailout d []) (tableSchedule d W) v t =
              (compressIDM I).cashWithBailout (tableBailout d Bnum) (tableSchedule d W) v t := by
          intro v hv' t; dsimp only [IDMInstance.cashWithBailout_eq, tableBailout_eq];
            rw [hB0_all v hv']; simp
        refine ⟨hS'.1, fun v hv' t ht => by rw [hcash_eq v hv' t]; exact hS'.2.1 v hv' t ht,
          hS'.2.2.1, hS'.2.2.2.1, fun v hv' t ⟨ht1, ht2, e, hdeb, hov, hc⟩ =>
            hS'.2.2.2.2 v hv' t ⟨ht1, ht2, e, hdeb, hov, by rwa [← hcash_eq v hv' t]⟩⟩
      dsimp only at hcnt'
      exact ⟨(d, W), hv_nil, by dsimp only; omega⟩
    · rintro ⟨⟨d, W⟩, hv, hcnt⟩
      obtain ⟨hI, hden, hS'⟩ := (verifyCompressedSchedule_eq_true_iff variant I [] d W).mp hv
      have hd1 : 1 ≤ d := by cases variant <;> simp at hden <;> omega
      rw [countBankruptCompressed_eq hI hd1 W] at hcnt
      rw [tableBailout_nil] at hS'
      exact (compressIDM_mem_bankruptcyMaximization_iff variant hI k).mp
        ⟨compressIDM_isWellFormed I hI, tableSchedule d W, hS', hcnt⟩
  rw [heq_set]
  refine mem_NP_of_witness (p := schedWitnessPoly) schedDecoder hcheck_pt (fun _ _ => Iff.rfl) ?_
  rintro ⟨I, k⟩ ⟨d₀, W₀⟩ hR
  have hmem : (I, k) ∈ BankruptcyMaximization variant := by
    rw [heq_set]; exact ⟨(d₀, W₀), hR⟩
  have hI : I.IsWellFormed := hmem.1
  obtain ⟨_, σ', hval', hcnt'⟩ :=
    (compressIDM_mem_bankruptcyMaximization_iff variant hI k).mpr hmem
  have hB0 : (compressIDM I).IsValidBailout variant 0 (fun _ => 0) :=
    ⟨fun _ _ => by cases variant <;> first | exact ⟨0, rfl⟩ | exact le_rfl, by simp⟩
  obtain ⟨d, Bnum, W, hv, hbud, hcntW, _, hdK, _, _, hWlen, hWK⟩ :=
    exists_bounded_table_witness variant hI 0 hB0 hval'
  have hB0_all : ∀ v < I.numNodes, Bnum.getD v 0 = 0 := by
    have hb := (checkBailoutBudget_eq_true_iff variant hI 0 Bnum
      ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1).mp hbud
    intro v hv'
    have hnn : ∀ u ∈ Finset.range (compressIDM I).numNodes, 0 ≤ tableBailout d Bnum u :=
      fun u hu => hb.nonneg (Finset.mem_range.mp hu)
    have hsum0 : ∑ u ∈ Finset.range (compressIDM I).numNodes, tableBailout d Bnum u = 0 :=
      le_antisymm (by simpa using hb.2) (Finset.sum_nonneg hnn)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 v (Finset.mem_range.mpr hv')
    have hd1 : 1 ≤ d := by
      have := ((verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv).2.1
      cases variant <;> simp at this <;> omega
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    dsimp only [tableBailout_eq] at h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h1 | h2
    · exact_mod_cast h1
    · exact absurd h2 hdQ
  have hv_nil : verifyCompressedSchedule variant I [] d W = true := by
    obtain ⟨_, hden, hS'⟩ := (verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv
    refine (verifyCompressedSchedule_eq_true_iff variant I [] d W).mpr ⟨hI, hden, ?_⟩
    have hcash_eq : ∀ v < (compressIDM I).numNodes, ∀ t,
        (compressIDM I).cashWithBailout (tableBailout d []) (tableSchedule d W) v t =
          (compressIDM I).cashWithBailout (tableBailout d Bnum) (tableSchedule d W) v t := by
      intro v hv' t; dsimp only [IDMInstance.cashWithBailout_eq, tableBailout_eq];
        rw [hB0_all v hv']; simp
    refine ⟨hS'.1, fun v hv' t ht => by rw [hcash_eq v hv' t]; exact hS'.2.1 v hv' t ht,
      hS'.2.2.1, hS'.2.2.2.1, fun v hv' t ⟨ht1, ht2, e, hdeb, hov, hc⟩ =>
        hS'.2.2.2.2 v hv' t ⟨ht1, ht2, e, hdeb, hov, by rwa [← hcash_eq v hv' t]⟩⟩
  dsimp only at hcnt'
  refine ⟨(d, W),
    by simp only [R, check, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv_nil, by omega⟩, ?_⟩
  set L := (encIDMBound (I, k)).length
  have hIlen : (encIDM I).length ≤ L := encIDM_le_encIDMBound I k
  have hnL : I.numNodes ≤ L := (hI.1 ▸ encIDM_initAssets_len_le I).trans hIlen
  have hmL : I.debts.length ≤ L := (encIDM_debts_len_le I).trans hIlen
  have hTL : (distinctTimes I).length ≤ 2 * L := (distinctTimes_length_le I).trans (by omega)
  have hBL : maxNumericParam (compressIDM I) 0 ≤ 2 ^ L := by
    have h1 := maxNumericParam_compressIDM_le I 0
    have h0 : (encNat 0).length = 0 := by decide
    rw [h0, Nat.add_zero] at h1
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hIlen)
  set E := (20 * L ^ 2 + 12 * L + 8) * (6 * L + 24) + 1
  have hKE : fpWitnessBound I.numNodes I.debts.length (distinctTimes I).length
      (maxNumericParam (compressIDM I) 0) ≤ 2 ^ E :=
    (fpWitnessBound_le_two_pow hnL hmL hTL hBL).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlen_le := enc_table_length_le (L := L) (E := E) (hdK.trans hKE) (hWlen ▸ hmL)
    fun row hrow => ⟨(hWK row hrow).1.trans_le hTL, fun x hx => ((hWK row hrow).2 x hx).trans hKE⟩
  refine hlen_le.trans (le_of_eq ?_)
  simp [schedWitnessPoly, E]

/-- **Section 2.5**: `BailoutMinimization variant` is in `NP` for all
`variant ∈ {AoN, PP, FP}`. -/
theorem bailoutMinimization_mem_NP (variant : PaymentVariant) :
    BailoutMinimization variant ∈ NP encIDMBound := by
  let check : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) → Bool :=
    fun x =>
      verifyCompressedSchedule variant x.1.1 x.2.1 x.2.2.1 x.2.2.2 &&
        checkBailoutBudget x.1.1 x.1.2 x.2.1 x.2.2.1 &&
        decide (countBankruptCompressed x.1.1 x.2.2.1 x.2.2.2 = 0)
  have hcheck_pt : ComputableInPolyTime check
      (encPair encIDMBound (encPair (encList encNat) (encPair encNat (encList (encList encNat)))))
      encBool := by
    dsimp only [check]
    let encS := encPair encNat (encList (encList encNat))
    let encW := encPair (encList encNat) encS
    let encIn := encPair encIDMBound encW
    have hI : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) => x.1.1) encIn encIDM :=
      (fst encIDM encNat).comp (fst encIDMBound encW)
    have hw : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) => x.2) encIn encW :=
      snd encIDMBound encW
    have hs : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) => x.2.2) encIn encS :=
      (snd (encList encNat) encS).comp hw
    have h1 : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
          verifyCompressedSchedule variant x.1.1 x.2.1 x.2.2.1 x.2.2.2) encIn encBool :=
      (hI.prod hw).trans (computableInPolyTime_verifyCompressedSchedule variant)
    have h2 : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
          checkBailoutBudget x.1.1 x.1.2 x.2.1 x.2.2.1) encIn encBool :=
      computableInPolyTime_checkBailoutBudget
    have hcntU : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
          countBankruptCompressed x.1.1 x.2.2.1 x.2.2.2) encIn encUnary :=
      (hI.prod hs).trans computableInPolyTime_countBankruptCompressed
    have hcnt0 : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
          decide (countBankruptCompressed x.1.1 x.2.2.1 x.2.2.2 = 0)) encIn encBool :=
      (hcntU.prod (const 0)).trans (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
        (encPair encUnary encUnary) encBool by fun_prop)
    have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
        (encPair encBool encBool) encBool := by fun_prop
    exact (((h1.prod h2).trans hand).prod hcnt0).trans hand
  let R : (IDMInstance × ℕ) → (List ℕ × (ℕ × List (List ℕ))) → Prop :=
    fun p w => check (p, w) = true
  have heq_set : BailoutMinimization variant = {p | ∃ w, R p w} := by
    ext ⟨I, b⟩
    simp only [Set.mem_ofPred_eq, R, check, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hmem
      have hI : I.IsWellFormed := hmem.1
      obtain ⟨_, B, σ', hB, hval', hnob⟩ :=
        (compressIDM_mem_bailoutMinimization_iff variant hI b).mpr hmem
      obtain ⟨d, Bnum, W, hv, hbud, hcntW, _, _, _, _, _, _⟩ :=
        exists_bounded_table_witness variant hI b hB hval'
      have hcnt0 : (compressIDM I).bankruptcyCount σ' = 0 := by
        classical
        rw [IDMInstance.bankruptcyCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ ⟨t, e, _, hov⟩
        exact hnob e t hov
      exact ⟨(Bnum, (d, W)), ⟨hv, hbud⟩, by dsimp only; omega⟩
    · rintro ⟨⟨Bnum, d, W⟩, ⟨hv, hbud⟩, hcnt0⟩
      obtain ⟨hI, hden, hS'⟩ := (verifyCompressedSchedule_eq_true_iff variant I Bnum d W).mp hv
      have hd1 : 1 ≤ d := by cases variant <;> simp at hden <;> omega
      have hB' := (checkBailoutBudget_eq_true_iff variant hI b Bnum hden).mp hbud
      rw [countBankruptCompressed_eq hI hd1 W] at hcnt0
      have hnob : ∀ v < (compressIDM I).numNodes,
        ¬ (compressIDM I).IsBankrupt (tableSchedule d W) v := by
        classical
        rw [IDMInstance.bankruptcyCount_eq_card, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff] at hcnt0
        exact fun v hv' => hcnt0 (Finset.mem_range.mpr hv')
      have hJwf := compressIDM_isWellFormed I hI
      have hnoov : ∀ e t, ¬ (compressIDM I).IsOverdue (tableSchedule d W) e t :=
        fun e t hov => hnob _ (hJwf.2 _ (List.getElem_mem e.2)).1 ⟨t, e, rfl, hov⟩
      exact (compressIDM_mem_bailoutMinimization_iff variant hI b).mp
        ⟨hJwf, tableBailout d Bnum, tableSchedule d W, hB', hS', hnoov⟩
  rw [heq_set]
  refine mem_NP_of_witness (p := bailoutWitnessPoly) bailoutSchedDecoder hcheck_pt
    (fun _ _ => Iff.rfl) ?_
  rintro ⟨I, b⟩ w₀ hR
  have hmem : (I, b) ∈ BailoutMinimization variant := by rw [heq_set]; exact ⟨w₀, hR⟩
  have hI : I.IsWellFormed := hmem.1
  obtain ⟨_, B, σ', hB, hval', hnob⟩ :=
    (compressIDM_mem_bailoutMinimization_iff variant hI b).mpr hmem
  obtain ⟨d, Bnum, W, hv, hbud, hcntW, _, hdK, hBlen, hBK, hWlen, hWK⟩ :=
    exists_bounded_table_witness variant hI b hB hval'
  have hcnt0 : (compressIDM I).bankruptcyCount σ' = 0 := by
    classical
    rw [IDMInstance.bankruptcyCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ ⟨t, e, _, hov⟩
    exact hnob e t hov
  refine ⟨(Bnum, (d, W)),
    by simp only [R, check, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hv, hbud⟩, by omega⟩, ?_⟩
  set L := (encIDMBound (I, b)).length
  have hIlen : (encIDM I).length ≤ L := encIDM_le_encIDMBound I b
  have hnL : I.numNodes ≤ L := (hI.1 ▸ encIDM_initAssets_len_le I).trans hIlen
  have hmL : I.debts.length ≤ L := (encIDM_debts_len_le I).trans hIlen
  have hTL : (distinctTimes I).length ≤ 2 * L := (distinctTimes_length_le I).trans (by omega)
  have hBL : maxNumericParam (compressIDM I) b ≤ 2 ^ L :=
    (maxNumericParam_compressIDM_le I b).trans
      (Nat.pow_le_pow_right (by norm_num) (encIDM_add_encNat_le_encIDMBound I b))
  set E := (20 * L ^ 2 + 12 * L + 8) * (6 * L + 24) + 1
  have hKE : fpWitnessBound I.numNodes I.debts.length (distinctTimes I).length
      (maxNumericParam (compressIDM I) b) ≤ 2 ^ E :=
    (fpWitnessBound_le_two_pow hnL hmL hTL hBL).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB_enc : (encList encNat Bnum).length ≤ L * (2 * E + 3) := by
    have h1 := length_encList_le encNat Bnum (b := E + 1) fun x hx =>
      length_encNat_le_of_le_two_pow ((hBK x hx).trans hKE)
    calc (encList encNat Bnum).length ≤ Bnum.length * (2 * (E + 1) + 1) := h1
      _ ≤ L * (2 * E + 3) := Nat.mul_le_mul (hBlen ▸ hnL) (by omega)
  have hW_enc := enc_table_length_le (L := L) (E := E) (hdK.trans hKE) (hWlen ▸ hmL)
    fun row hrow => ⟨(hWK row hrow).1.trans_le hTL, fun x hx => ((hWK row hrow).2 x hx).trans hKE⟩
  rw [length_encPair]
  simp only [bailoutWitnessPoly, schedWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  have hE : (20 * L ^ 2 + 12 * L + 8) * (6 * L + 24) + 1 = E := rfl
  rw [hE]
  omega

/-- **Section 2.5**: `PerfectScheduling variant` is in `NP` for all
`variant ∈ {AoN, PP, FP}`. -/
theorem perfectScheduling_mem_NP (variant : PaymentVariant) :
    PerfectScheduling variant ∈ NP encIDM := by
  have hred : PolyTimeReducible encIDM encIDMBound
      (PerfectScheduling variant) (BailoutMinimization variant) :=
    ⟨fun I => (I, 0),
      (by fun_prop : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM).prod (const 0),
      fun I => perfectScheduling_iff_bailoutMinimization_zero variant I⟩
  exact hred.mem_NP (bailoutMinimization_mem_NP variant)

/-- Unary-to-binary identity map on `IDMInstance` is computable in polynomial time. -/
theorem computableInPolyTime_id_encIDMUnary_to_encIDM :
    ComputableInPolyTime (fun I : IDMInstance => I) encIDMUnary encIDM := by
  have hdebt : ComputableInPolyTime (fun d : Debt => d) encDebtUnary encDebt := by
    have hidD : ComputableInPolyTime (fun d : Debt => d) encDebtUnary encDebtUnary := by fun_prop
    have h1 : ComputableInPolyTime (fun d : Debt => d.debtor) encDebtUnary encNat :=
      unary_to_binary.comp (encDebtUnary_debtor_polyTime hidD)
    have h2 : ComputableInPolyTime (fun d : Debt => d.creditor) encDebtUnary encNat :=
      unary_to_binary.comp (encDebtUnary_creditor_polyTime hidD)
    have h3 : ComputableInPolyTime (fun d : Debt => d.amount) encDebtUnary encNat :=
      unary_to_binary.comp (encDebtUnary_amount_polyTime hidD)
    have h4 : ComputableInPolyTime (fun d : Debt => d.start) encDebtUnary encNat :=
      unary_to_binary.comp (encDebtUnary_start_polyTime hidD)
    have h5 : ComputableInPolyTime (fun d : Debt => d.deadline) encDebtUnary encNat :=
      unary_to_binary.comp (encDebtUnary_deadline_polyTime hidD)
    have hmk := encDebt_mk_polyTime h1 h2 h3 h4 h5
    rwa [show (fun d : Debt => Debt.mk d.debtor d.creditor d.amount d.start d.deadline) =
        (fun d : Debt => d) from funext fun ⟨_, _, _, _, _⟩ => rfl] at hmk
  have hidI : ComputableInPolyTime (fun I : IDMInstance => I) encIDMUnary encIDMUnary := by fun_prop
  have hnum : ComputableInPolyTime (fun I : IDMInstance => I.numNodes) encIDMUnary encNat :=
    unary_to_binary.comp (encIDMUnary_numNodes_polyTime hidI)
  have hdebts : ComputableInPolyTime (fun I : IDMInstance => I.debts) encIDMUnary
      (encList encDebt) := by
    have hmap : ComputableInPolyTime (fun I : IDMInstance => I.debts.map (fun d : Debt => d))
        encIDMUnary (encList encDebt) :=
      ComputableInPolyTime.mapWithInput (encIDMUnary_debts_polyTime hidI) (hdebt.comp (snd _ _))
    rwa [show (fun I : IDMInstance => I.debts.map (fun d : Debt => d)) =
        (fun I : IDMInstance => I.debts) from funext fun I => by simp] at hmap
  have hassets : ComputableInPolyTime (fun I : IDMInstance => I.initAssets) encIDMUnary
      (encList encNat) := by
    have hmap : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.map (fun x : ℕ => x))
        encIDMUnary (encList encNat) :=
      ComputableInPolyTime.mapWithInput (encIDMUnary_initAssets_polyTime hidI)
        (unary_to_binary.comp (snd _ _))
    rwa [show (fun I : IDMInstance => I.initAssets.map (fun x : ℕ => x)) =
        (fun I : IDMInstance => I.initAssets) from funext fun I => by simp] at hmap
  have hmk := encIDM_mk_polyTime hnum hdebts hassets
  rwa [show (fun I : IDMInstance => IDMInstance.mk I.numNodes I.debts I.initAssets) =
      (fun I : IDMInstance => I) from funext fun ⟨_, _, _⟩ => rfl] at hmk

/-- Unary-encoded `PerfectScheduling variant` is in `NP encIDMUnary` (for Theorem 6(b) strong
NP-completeness). -/
theorem perfectScheduling_mem_NP_unary (variant : PaymentVariant) :
    PerfectScheduling variant ∈ NP encIDMUnary := by
  have hred : PolyTimeReducible encIDMUnary encIDM
      (PerfectScheduling variant) (PerfectScheduling variant) :=
    ⟨fun I => I, computableInPolyTime_id_encIDMUnary_to_encIDM, fun _ => Iff.rfl⟩
  exact hred.mem_NP (perfectScheduling_mem_NP variant)

end Papers.arxiv_2403_02198
