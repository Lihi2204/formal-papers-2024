module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Nobach, "Pseudo-random generators
   using linear feedback shift registers with output extraction", arXiv:2404.12011,
   https://arxiv.org/abs/2404.12011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import PaperLib.InformationTheory.Coding.BerlekampMassey.Basic
public import Papers.arxiv_2404_12011.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.List.Dot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Standard and Extended Linear Feedback Shift Registers (`arXiv:2404.12011`, §§1, 2, 4)

This module proves the structural, dynamical, and algebraic properties of standard Fibonacci LFSRs
(`sLFSR`, Section 2, `sec:sLFSR`, Fig. 1) and extended Fibonacci LFSRs (`eLFSR`, Section 4,
`sec:eLFSR`, Fig. 3), connecting them directly to upstream `Cslib.Crypto.PRG.LFSR` and
`PaperLib.InformationTheory.Coding.BerlekampMassey.Basic` declarations.

## Main results

* `ofFn_sLFSRStep`, `sLFSRStream_isLFSRGenerator`: exact 1:1 bridges to `Cslib.Crypto.PRG.LFSR.step`
  and `InformationTheory.IsLFSRGenerator`.
* `sLFSR_nextBit_predictable`, `sLFSR_berlekampMassey_recovery`: direct recalls of pure-LFSR
  predictability and Massey's `2n`-bit synthesis theorem (Section 1, `main.tex:42–45`).
* `IsPrimitiveTaps.isMaximalLFSR`: algebraic primitivity implies dynamical maximality (period
  `2 ^ n - 1` on every nonzero state).
* `IsMaximalLFSR.count_kTuple_ne_zero`, `IsMaximalLFSR.count_kTuple_zero`: exact `k`-tuple
  distribution over one period of a maximal-length `sLFSR` (`2^(n-k)` for nonzero `k`-tuples,
  `2^(n-k) - 1` for `0^k`).
* `IsMaximalLFSR.eLFSR_full_cycle`, `IsMaximalLFSR.eLFSR_count_kTuple`: splicing the all-zero state
  via `prefixNor` yields a full de Bruijn cycle of period `2 ^ n` in which every `k`-tuple occurs
  exactly `2^(n-k)` times (`sec:eLFSR`, lines 333–340).
* `coprime_two_pow_sub_one_two`, `coprime_two_pow_sub_one_three_iff`, `coprime_two_pow_three`,
  `coprime_two_pow_sub_one_four`: period-vs-chunk coprimality laws (`main.tex:217–219`, `327–340`,
  `762–763`).
* `prefixNand_firstFlipFlopState_eq_true`, `eLFSRNandStep_conj_eLFSRStep`,
  `IsMaximalLFSR.eLFSRNand_full_cycle`: formalization note comparing literal `NAND` prose wording
  (`main.tex:333–334`) against Fig. 3's `nor gate` (`main.tex:245`, `334–337`).
-/

public section

namespace Papers.arxiv_2404_12011

open Cslib

/-! ### Bridges to `Cslib.Crypto.PRG.LFSR` and `PaperLib` Berlekamp–Massey -/

/-- `sLFSRStep` matches `Cslib.Crypto.PRG.LFSR.step` on list representations (`List.ofFn`). -/
theorem ofFn_sLFSRStep {n : ℕ} (taps state : BitString n) :
    List.ofFn (sLFSRStep taps state) =
      Cslib.Crypto.PRG.LFSR.step (List.ofFn taps) (List.ofFn state) := by
  cases n with
  | zero =>
    simp [Cslib.Crypto.PRG.LFSR.step]
  | succ m =>
    rw [Cslib.Crypto.PRG.LFSR.step, Cslib.BitString.listDot_ofFn]
    refine List.ext_getElem ?_ ?_
    · simp
    · intro i hi1 hi2
      have him : i < m + 1 := by simpa using hi1
      simp only [List.getElem_ofFn, List.getElem_tail, List.getElem_append, List.length_ofFn]
      by_cases hlt : i + 1 < m + 1
      · simp [sLFSRStep_apply_lt, hlt]
      · have hi_eq : i = m := by omega
        subst hi_eq
        have hlast := sLFSRStep_apply_last taps state (Nat.succ_pos i)
        simpa [Nat.succ_sub_one] using hlast

/-- Iterated `sLFSRStep` matches iterated `Cslib.Crypto.PRG.LFSR.step`. -/
theorem ofFn_iterate_sLFSRStep {n : ℕ} (taps state : BitString n) (t : ℕ) :
    List.ofFn ((sLFSRStep taps)^[t] state) =
      (Cslib.Crypto.PRG.LFSR.step (List.ofFn taps))^[t] (List.ofFn state) := by
  induction t generalizing state with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ofFn_sLFSRStep]

/-- At clock step `t`, the `k`-th register coordinate equals the `(t + k)`-th stream bit. -/
theorem sLFSRStream_window {n : ℕ} (taps state : BitString n) (hn : 0 < n) (t : ℕ) (k : Fin n) :
    sLFSRStream taps state hn (t + k.val) = ((sLFSRStep taps)^[t] state) k := by
  rcases k with ⟨k, hk⟩
  induction k generalizing t with
  | zero => simp [sLFSRStream_eq]
  | succ k ih =>
    have h1 : t + (k + 1) = (t + 1) + k := by omega
    rw [h1, ih (t + 1) (Nat.lt_of_succ_lt hk), Function.iterate_succ_apply']
    exact sLFSRStep_apply_lt taps ((sLFSRStep taps)^[t] state) ⟨k, Nat.lt_of_succ_lt hk⟩ hk

/-- The `n`-bit standard LFSR stream satisfies the linear recurrence determined by `taps`. -/
theorem sLFSRStream_recurrence {n : ℕ} (taps state : BitString n) (hn : 0 < n) (t : ℕ) :
    sLFSRStream taps state hn (t + n) = taps ⬝ᵥ ((sLFSRStep taps)^[t] state) := by
  have h1 : t + n = (t + 1) + (n - 1) := by omega
  rw [h1, sLFSRStream_window taps state hn (t + 1) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
    Function.iterate_succ_apply']
  exact sLFSRStep_apply_last taps ((sLFSRStep taps)^[t] state) hn

/-- Connection polynomial `1 + ∑_{j < n} taps_j X^(n - j) ∈ (ZMod 2)[X]` (reciprocal of
`charPoly taps`) matching the Berlekamp–Massey recurrence convention in
`PaperLib.InformationTheory.Coding.BerlekampMassey.Basic`. -/
noncomputable def connPoly {n : ℕ} (taps : BitString n) : Polynomial (ZMod 2) :=
  1 + ∑ j : Fin n, Polynomial.C (boolToZMod2 (taps j)) * Polynomial.X ^ (n - j.val)

/-- The `ZMod 2`-encoded stream of `sLFSRStream taps state` satisfies
`InformationTheory.IsLFSRGenerator` with connection polynomial `connPoly taps` and length `n`
for every horizon `N : ℕ`. -/
theorem sLFSRStream_isLFSRGenerator {n : ℕ} (taps state : BitString n) (hn : 0 < n) (N : ℕ) :
    InformationTheory.IsLFSRGenerator (fun t ↦ boolToZMod2 (sLFSRStream taps state hn t))
      N (connPoly taps) n := by
  rw [InformationTheory.isLFSRGenerator_iff]
  have hcoeff0 : (connPoly taps).coeff 0 = 1 := by
    rw [connPoly, Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    · simp
    · intro j _
      have hj := j.isLt
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : (0 : ℕ) ≠ n - j.val := by omega
      simp [hne]
  have hcoeff_pos : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n),
      (connPoly taps).coeff i = boolToZMod2 (taps ⟨n - i, by omega⟩) := by
    intro i hi1 hin
    have hni : n - i < n := by omega
    rw [connPoly, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right (by omega : i ≠ 0), zero_add, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single ⟨n - i, hni⟩]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.sub_sub_self hin]
    · intro j _ hj
      have hjlt := j.isLt
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : i ≠ n - j.val := by
        intro h
        apply hj
        exact Fin.ext (by dsimp only; omega)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hdeg : (connPoly taps).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [connPoly, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right (by omega : k ≠ 0), zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    intro j _
    have hj := j.isLt
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ n - j.val := by omega
    simp [hne]
  refine ⟨hcoeff0, hdeg, ?_⟩
  intro k hk _
  rw [Finset.sum_range_succ', hcoeff0, one_mul, Nat.sub_zero]
  have hsum :
      ∑ i ∈ Finset.range n,
          (connPoly taps).coeff (i + 1) *
            boolToZMod2 (sLFSRStream taps state hn (k - (i + 1))) =
        ∑ j : Fin n, boolToZMod2 (taps j) * boolToZMod2 (((sLFSRStep taps)^[k - n] state) j) := by
    rw [← Fin.sum_univ_eq_sum_range _ n]
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ ⟨n - (i.val + 1), by have := i.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      have ha := a.isLt
      have hb := b.isLt
      have hval : n - (a.val + 1) = n - (b.val + 1) := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro j _
      have hj := j.isLt
      refine ⟨⟨n - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      omega
    · intro i _
      have hi := i.isLt
      rw [hcoeff_pos (i.val + 1) (by omega) (by omega)]
      congr 2
      have hidx : k - (i.val + 1) = (k - n) + (n - (i.val + 1)) := by omega
      rw [hidx, sLFSRStream_window taps state hn (k - n) ⟨n - (i.val + 1), by omega⟩]
  rw [hsum]
  have hrec := sLFSRStream_recurrence taps state hn (k - n)
  rw [Nat.sub_add_cancel hk] at hrec
  rw [hrec, boolToZMod2_dotProduct]
  exact CharTwo.add_self_eq_zero _

/-- Pure LFSR predictability (Section 1, `main.tex:42–45`): recalling
`Cslib.Crypto.PRG.LFSR.predictionExperiment_predictor` and `advantage_predictionTest_predictor`,
the next-bit predictor recovers every bit at index `i ≥ n` with probability `1` and distinguishing
advantage `1 / 2`. -/
theorem sLFSR_nextBit_predictable {n ℓ : ℕ} (taps : BitString n) (i : Fin ℓ) (hi : n ≤ i) :
    (Cslib.Crypto.PRG.LFSR.generator (List.ofFn taps) n ℓ).predictionExperiment i
        (Cslib.Crypto.PRG.LFSR.predictor (List.ofFn taps) n i) = PMF.pure true ∧
      (Cslib.Crypto.PRG.LFSR.generator (List.ofFn taps) n ℓ).advantage
        (Cslib.Crypto.PRG.predictionTest i
          (Cslib.Crypto.PRG.LFSR.predictor (List.ofFn taps) n i)) = 1 / 2 :=
  ⟨Cslib.Crypto.PRG.LFSR.predictionExperiment_predictor (List.ofFn taps) i hi,
    Cslib.Crypto.PRG.LFSR.advantage_predictionTest_predictor (List.ofFn taps) i hi⟩

/-- Massey's `2L`-bit LFSR synthesis theorem (Section 1, `main.tex:43–45`, citing Massey 1969):
direct recall of `InformationTheory.eq_connPoly_of_isLFSRGenerator_of_two_mul_le`. -/
theorem sLFSR_berlekampMassey_recovery {F : Type*} [Field F] {S : ℕ → F} {N L : ℕ}
    {Λ : Polynomial F} (h : InformationTheory.IsLFSRGenerator S N Λ L)
    (hmin : ∀ Λ' L', InformationTheory.IsLFSRGenerator S N Λ' L' → L ≤ L') (h2L : 2 * L ≤ N) :
    (InformationTheory.berlekampMasseyRun S N).connPoly = Λ ∧
      (InformationTheory.berlekampMasseyRun S N).lfsrLen = L :=
  InformationTheory.eq_connPoly_of_isLFSRGenerator_of_two_mul_le h hmin h2L

/-! ### Algebraic primitivity implies dynamical maximality (Section 2) -/

section PrimitiveToMaximal

private noncomputable def polyStateEval {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (q : Polynomial (ZMod 2)) : ZMod 2 :=
  q.sum fun j c ↦ c * boolToZMod2 (sLFSRStream taps state hn j)

private theorem polyStateEval_add {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (p q : Polynomial (ZMod 2)) :
    polyStateEval taps state hn (p + q) =
      polyStateEval taps state hn p + polyStateEval taps state hn q := by
  simp only [polyStateEval]
  exact Polynomial.sum_add_index _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private theorem polyStateEval_C_mul_X_pow {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (c : ZMod 2) (k : ℕ) :
    polyStateEval taps state hn (Polynomial.C c * Polynomial.X ^ k) =
      c * boolToZMod2 (sLFSRStream taps state hn k) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, polyStateEval, Polynomial.sum_monomial_index]
  exact zero_mul _

private theorem polyStateEval_X_pow {n : ℕ} (taps state : BitString n) (hn : 0 < n) (k : ℕ) :
    polyStateEval taps state hn (Polynomial.X ^ k) =
      boolToZMod2 (sLFSRStream taps state hn k) := by
  simpa using polyStateEval_C_mul_X_pow taps state hn 1 k

private theorem polyStateEval_X_mul {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (q : Polynomial (ZMod 2)) :
    polyStateEval taps state hn (Polynomial.X * q) =
      polyStateEval taps (sLFSRStep taps state) hn q := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, polyStateEval_add, polyStateEval_add, ihp, ihq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.X_mul_C, mul_assoc,
      ← pow_succ', polyStateEval_C_mul_X_pow, polyStateEval_C_mul_X_pow]
    simp only [sLFSRStream_eq, Function.iterate_succ_apply]

private theorem polyStateEval_X_pow_mul {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (t : ℕ) (q : Polynomial (ZMod 2)) :
    polyStateEval taps state hn (Polynomial.X ^ t * q) =
      polyStateEval taps ((sLFSRStep taps)^[t] state) hn q := by
  induction t generalizing state with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, polyStateEval_X_mul, ih, Function.iterate_succ_apply]

private theorem polyStateEval_charPoly_mul_monomial {n : ℕ} (taps state : BitString n)
    (hn : 0 < n) (c : ZMod 2) (t : ℕ) :
    polyStateEval taps state hn (charPoly taps * (Polynomial.C c * Polynomial.X ^ t)) = 0 := by
  have h1 : charPoly taps * (Polynomial.C c * Polynomial.X ^ t) =
      Polynomial.C c * (Polynomial.X ^ t * charPoly taps) := by ring
  rw [h1]
  have hcmul : ∀ p : Polynomial (ZMod 2),
      polyStateEval taps state hn (Polynomial.C c * p) = c * polyStateEval taps state hn p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [mul_add, polyStateEval_add, polyStateEval_add, ihp, ihq, mul_add]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul,
        polyStateEval_C_mul_X_pow, polyStateEval_C_mul_X_pow, mul_assoc]
  rw [hcmul, polyStateEval_X_pow_mul]
  set s' := (sLFSRStep taps)^[t] state
  rw [charPoly_eq, polyStateEval_add, polyStateEval_X_pow]
  have hsum :
      polyStateEval taps s' hn
          (∑ k : Fin n, Polynomial.C (boolToZMod2 (taps k)) * Polynomial.X ^ (k : ℕ)) =
        ∑ k : Fin n, boolToZMod2 (taps k) * boolToZMod2 (s' k) := by
    have hlin : ∀ (S : Finset (Fin n)),
        polyStateEval taps s' hn
            (∑ k ∈ S, Polynomial.C (boolToZMod2 (taps k)) * Polynomial.X ^ (k : ℕ)) =
          ∑ k ∈ S, boolToZMod2 (taps k) * boolToZMod2 (s' k) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp [polyStateEval]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, polyStateEval_add,
          polyStateEval_C_mul_X_pow, ih]
        have hw := sLFSRStream_window taps s' hn 0 a
        simp only [zero_add, Function.iterate_zero, id_eq] at hw
        rw [hw]
    exact hlin Finset.univ
  rw [hsum]
  have hrec := sLFSRStream_recurrence taps s' hn 0
  simp only [zero_add, Function.iterate_zero, id_eq] at hrec
  rw [hrec, boolToZMod2_dotProduct, CharTwo.add_self_eq_zero, mul_zero]

private theorem polyStateEval_charPoly_mul {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (q : Polynomial (ZMod 2)) :
    polyStateEval taps state hn (charPoly taps * q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, polyStateEval_add, ihp, ihq, add_zero]
  | monomial t c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact polyStateEval_charPoly_mul_monomial taps state hn c t

private noncomputable def adjoinStateEval {n : ℕ} (taps state : BitString n) (hn : 0 < n) :
    AdjoinRoot (charPoly taps) →+ ZMod 2 :=
  QuotientAddGroup.lift (Ideal.span {charPoly taps}).toAddSubgroup
    { toFun := polyStateEval taps state hn
      map_zero' := by simp [polyStateEval]
      map_add' := polyStateEval_add taps state hn }
    (by
      intro p hp
      change p ∈ Ideal.span {charPoly taps} at hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      exact polyStateEval_charPoly_mul taps state hn q)

private theorem adjoinStateEval_mk {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (q : Polynomial (ZMod 2)) :
    adjoinStateEval taps state hn (AdjoinRoot.mk (charPoly taps) q) =
      polyStateEval taps state hn q :=
  rfl

private theorem adjoinStateEval_root_pow_mul {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (t : ℕ) (r : AdjoinRoot (charPoly taps)) :
    adjoinStateEval taps state hn (AdjoinRoot.root (charPoly taps) ^ t * r) =
      adjoinStateEval taps ((sLFSRStep taps)^[t] state) hn r := by
  induction r using AdjoinRoot.induction_on with
  | ih q =>
    have hroot : AdjoinRoot.root (charPoly taps) ^ t * AdjoinRoot.mk (charPoly taps) q =
        AdjoinRoot.mk (charPoly taps) (Polynomial.X ^ t * q) := by
      rw [map_mul, map_pow, AdjoinRoot.mk_X]
    rw [hroot, adjoinStateEval_mk, adjoinStateEval_mk, polyStateEval_X_pow_mul]

private theorem adjoinStateEval_root_pow {n : ℕ} (taps state : BitString n) (hn : 0 < n)
    (k : Fin n) :
    adjoinStateEval taps state hn (AdjoinRoot.root (charPoly taps) ^ k.val) =
      boolToZMod2 (state k) := by
  have hroot : AdjoinRoot.root (charPoly taps) ^ k.val =
      AdjoinRoot.mk (charPoly taps) (Polynomial.X ^ k.val) := by
    rw [map_pow, AdjoinRoot.mk_X]
  rw [hroot, adjoinStateEval_mk, polyStateEval_X_pow]
  have hw := sLFSRStream_window taps state hn 0 k
  exact congrArg boolToZMod2 (by simpa using hw)

/-- Every algebraically primitive tap mask (`IsPrimitiveTaps`) produces a maximal-length `n`-bit
standard Fibonacci LFSR (`IsMaximalLFSR`, period `2 ^ n - 1` on every nonzero state). -/
theorem IsPrimitiveTaps.isMaximalLFSR {n : ℕ} {taps : BitString n} (h : IsPrimitiveTaps taps) :
    IsMaximalLFSR taps := by
  rw [isPrimitiveTaps_iff] at h
  rcases h with ⟨hn, hord⟩
  rw [isMaximalLFSR_iff]
  refine ⟨hn, ?_⟩
  set P := charPoly taps
  set R := AdjoinRoot P
  set x : R := AdjoinRoot.root P
  have hpos : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')
  have hpow : x ^ (2 ^ n - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one x
  have hunit_x : IsUnit x := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
    refine isUnit_iff_exists_inv.mpr ⟨x ^ m, ?_⟩
    rw [← pow_succ', ← hm, hpow]
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ n - 1, hpos, hpow⟩
  have hinj_pow : Function.Injective (fun t : Fin (2 ^ n - 1) ↦ x ^ t.val) := by
    intro a b hab
    have hmod := hfin.pow_inj_mod.mp hab
    rw [hord, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
    exact Fin.ext hmod
  -- Every nonzero element of `AdjoinRoot P` is a power of `x`, hence a unit.
  have hPm : P.Monic := charPoly_monic taps
  have hPdeg : P.natDegree = n := charPoly_natDegree taps
  let pb := AdjoinRoot.powerBasis' hPm
  have hpb_dim : pb.dim = n := (AdjoinRoot.powerBasis'_dim hPm).trans hPdeg
  let eR : R ≃ (Fin n → ZMod 2) :=
    pb.basis.equivFun.toEquiv.trans (Equiv.arrowCongr (finCongr hpb_dim) (Equiv.refl _))
  have heR_zero : eR 0 = 0 := by
    funext i
    simp [eR]
  have hx_pow_ne_zero : ∀ t : Fin (2 ^ n - 1), x ^ t.val ≠ 0 := by
    intro t ht
    have h1 : (1 : R) = 0 := by
      have hmul : x ^ t.val * x ^ (2 ^ n - 1 - t.val) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le t.isLt.le, hpow]
      rw [ht, zero_mul] at hmul
      exact hmul.symm
    have hne : (1 : R) ≠ 0 := by
      intro h01
      have : pb.basis ⟨0, by rw [hpb_dim]; exact hn⟩ = 0 := by
        rw [pb.basis_eq_pow, pow_zero, h01]
      exact pb.basis.ne_zero _ this
    exact hne h1
  let fPow : Fin (2 ^ n - 1) → {v : Fin n → ZMod 2 // v ≠ 0} :=
    fun t ↦ ⟨eR (x ^ t.val), fun h0 ↦ hx_pow_ne_zero t (eR.injective (h0.trans heR_zero.symm))⟩
  have hfPow_inj : Function.Injective fPow := by
    intro a b hab
    exact hinj_pow (eR.injective (congrArg Subtype.val hab))
  have hcard : Fintype.card (Fin (2 ^ n - 1)) = Fintype.card {v : Fin n → ZMod 2 // v ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hfPow_surj : Function.Surjective fPow :=
    (Fintype.bijective_iff_injective_and_card fPow).mpr ⟨hfPow_inj, hcard⟩ |>.2
  have hunit_of_ne_zero : ∀ r : R, r ≠ 0 → IsUnit r := by
    intro r hr
    have hne : eR r ≠ 0 := fun h0 ↦ hr (eR.injective (h0.trans heR_zero.symm))
    obtain ⟨t, ht⟩ := hfPow_surj ⟨eR r, hne⟩
    have hr_eq : r = x ^ t.val := eR.injective (congrArg Subtype.val ht).symm
    rw [hr_eq]
    exact hunit_x.pow t.val
  -- Now prove period `2^n - 1` and injectivity on `Iio (2^n - 1)` for every nonzero `s`.
  intro s hs
  refine ⟨?_, ?_⟩
  · funext k
    apply boolToZMod2_injective
    rw [← adjoinStateEval_root_pow taps ((sLFSRStep taps)^[2 ^ n - 1] s) hn k,
      ← adjoinStateEval_root_pow_mul taps s hn (2 ^ n - 1), hpow, one_mul,
      adjoinStateEval_root_pow taps s hn k]
  · intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only at hEq
    by_contra hne
    have hx_ne : x ^ t₁ ≠ x ^ t₂ := fun hx ↦
      hne (congrArg Fin.val (hinj_pow (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) hx))
    have hdiff_ne : x ^ t₁ - x ^ t₂ ≠ 0 := sub_ne_zero.mpr hx_ne
    obtain ⟨u, hu⟩ := (hunit_of_ne_zero _ hdiff_ne).exists_right_inv
    have hsk : ∃ k : Fin n, s k = true := by
      by_contra hall
      push Not at hall
      apply hs
      funext k
      exact Bool.eq_false_iff.mpr (hall k)
    rcases hsk with ⟨k, hk⟩
    have hzero : adjoinStateEval taps s hn (x ^ k.val) = 0 := by
      have hmul : x ^ k.val = (x ^ t₁ - x ^ t₂) * (u * x ^ k.val) := by
        rw [← mul_assoc, hu, one_mul]
      rw [hmul, sub_mul, map_sub, adjoinStateEval_root_pow_mul, adjoinStateEval_root_pow_mul,
        hEq, sub_self]
    rw [adjoinStateEval_root_pow, hk, boolToZMod2_true] at hzero
    exact one_ne_zero hzero

end PrimitiveToMaximal

/-! ### Dynamical properties & `k`-tuple distribution of maximal-length `sLFSR` -/

/-- The orbit of a nonzero state under a maximal-length `sLFSR` never reaches `0`. -/
theorem IsMaximalLFSR.iterate_ne_zero {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps)
    {s : BitString n} (hs : s ≠ 0) (t : ℕ) :
    (sLFSRStep taps)^[t] s ≠ 0 := by
  rw [isMaximalLFSR_iff] at hmax
  rcases hmax with ⟨hn, horb⟩
  have hper := (horb s hs).1
  have hpos : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')
  intro h0
  have hmod : (sLFSRStep taps)^[t % (2 ^ n - 1)] s = 0 := by
    have hdiv : t = (2 ^ n - 1) * (t / (2 ^ n - 1)) + t % (2 ^ n - 1) :=
      (Nat.div_add_mod t (2 ^ n - 1)).symm
    have hstep : ∀ q, (sLFSRStep taps)^[(2 ^ n - 1) * q] s = s := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    rw [hdiv, add_comm, Function.iterate_add_apply, hstep] at h0
    exact h0
  have h0' : (sLFSRStep taps)^[2 ^ n - 1] s = 0 := by
    have hle : t % (2 ^ n - 1) ≤ 2 ^ n - 1 := (Nat.mod_lt t hpos).le
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hmod]
    induction (2 ^ n - 1 - t % (2 ^ n - 1)) with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, sLFSRStep_zero, ih]
  rw [hper] at h0'
  exact hs h0'

/-- Any maximal-length `sLFSR` has `sLFSRStep` bijective on `BitString n`, and its output tap
`taps 0` (flip-flop `r_n`) is necessarily `true`. -/
theorem IsMaximalLFSR.taps_zero_eq_true {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps) :
    taps ⟨0, (isMaximalLFSR_iff.mp hmax).1⟩ = true := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have hne : lastFlipFlopState (n := n) ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, hn⟩
    simp at h
  have hstep_ne : sLFSRStep taps lastFlipFlopState ≠ 0 := by
    simpa using hmax.iterate_ne_zero hne 1
  by_contra hfalse
  have htf : taps ⟨0, hn⟩ = false := Bool.eq_false_iff.mpr hfalse
  apply hstep_ne
  funext i
  have hilt := i.isLt
  by_cases hi : i.val + 1 < n
  · rw [sLFSRStep_apply_lt taps lastFlipFlopState i hi,
      lastFlipFlopState_of_ne_zero (by dsimp only; omega)]
    rfl
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hi_eq, sLFSRStep_apply_last taps lastFlipFlopState hn]
    have hdot : taps ⬝ᵥ lastFlipFlopState = false := by
      apply boolToZMod2_injective
      rw [boolToZMod2_dotProduct, boolToZMod2_false, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [htf]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [lastFlipFlopState_of_ne_zero hj0]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact hdot

/-- Over one period `Fin (2 ^ n - 1)`, a maximal-length `sLFSR` started at any nonzero state visits
every nonzero `n`-bit state exactly once. -/
noncomputable def IsMaximalLFSR.orbitEquiv {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) :
    Fin (2 ^ n - 1) ≃ {v : BitString n // v ≠ 0} :=
  Equiv.ofBijective
    (fun t : Fin (2 ^ n - 1) ↦ ⟨(sLFSRStep taps)^[t.val] s, hmax.iterate_ne_zero hs t.val⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab ↦
          Fin.ext
            (((isMaximalLFSR_iff.mp hmax).2 s hs).2 a.isLt b.isLt (congrArg Subtype.val hab)),
        by
          rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
            Cslib.BitString.card]⟩)

/-- Value of `IsMaximalLFSR.orbitEquiv` at step `t`. -/
theorem IsMaximalLFSR.orbitEquiv_apply {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (t : Fin (2 ^ n - 1)) :
    (hmax.orbitEquiv hs t).1 = (sLFSRStep taps)^[t.val] s := by
  rfl

/-- The primary bit stream of a maximal-length `sLFSR` is `(2 ^ n - 1)`-periodic. -/
theorem IsMaximalLFSR.stream_periodic {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps)
    {s : BitString n} (hs : s ≠ 0) :
    Function.Periodic (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n - 1) := by
  intro t
  simp only [sLFSRStream_eq]
  rw [Function.iterate_add_apply, ((isMaximalLFSR_iff.mp hmax).2 s hs).1]

private theorem card_bitString_prefix_eq {n k : ℕ} (hk : k ≤ n) (w : BitString k) :
    (Finset.univ.filter fun v : BitString n ↦
        (fun j : Fin k ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = w).card = 2 ^ (n - k) := by
  let e : BitString (n - k) ≃
      {v : BitString n // (fun j : Fin k ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = w} :=
    { toFun := fun u ↦
        ⟨fun i ↦ if h : i.val < k then w ⟨i.val, h⟩ else u ⟨i.val - k, by have := i.isLt; omega⟩,
          by
            funext j
            simp [j.isLt]⟩
      invFun := fun v j ↦ v.1 ⟨k + j.val, by have := j.isLt; omega⟩
      left_inv := fun u ↦ by
        funext j
        have hnot : ¬ k + j.val < k := by omega
        simp [hnot]
      right_inv := fun v ↦ by
        ext i
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          exact (congrFun v.2 ⟨i.val, hi⟩).symm
        · simp only [hi, ↓reduceDIte]
          have hsub : k + (i.val - k) = i.val := by omega
          exact congrArg v.1 (Fin.ext hsub) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Cslib.BitString.card]

/-- Fundamental `k`-tuple distribution of a maximal-length `sLFSR`: for every `k ≤ n` and every
nonzero `k`-bit pattern `w ≠ 0`, `w` occurs at `(a_t, …, a_{t+k-1})` for exactly `2 ^ (n - k)`
positions `t ∈ Fin (2 ^ n - 1)` in one period. -/
theorem IsMaximalLFSR.count_kTuple_ne_zero {n k : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hk : k ≤ n)
    {w : BitString k} (hw : w ≠ 0) :
    (Finset.univ.filter fun t : Fin (2 ^ n - 1) ↦
        (fun j : Fin k ↦
          sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1 (t.val + j.val)) = w).card =
      2 ^ (n - k) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  let e := hmax.orbitEquiv hs
  have hpred : ∀ t : Fin (2 ^ n - 1),
      ((fun j : Fin k ↦ sLFSRStream taps s hn (t.val + j.val)) = w) ↔
        ((fun j : Fin k ↦ (e t).1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = w) := by
    intro t
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · funext j
      rw [← h]
      exact (sLFSRStream_window taps s hn t.val ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm
    · funext j
      rw [← h]
      exact sLFSRStream_window taps s hn t.val ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  calc
    (Finset.univ.filter fun t : Fin (2 ^ n - 1) ↦
        (fun j : Fin k ↦ sLFSRStream taps s hn (t.val + j.val)) = w).card
      = (Finset.univ.filter fun v : {v : BitString n // v ≠ 0} ↦
          (fun j : Fin k ↦ v.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = w).card := by
        refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact (hpred t).mp ht
        · intro a _ b _ hab
          exact e.injective hab
        · intro v hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [hpred, e.apply_symm_apply]
          exact hv
    _ = (Finset.univ.filter fun v : BitString n ↦
          (fun j : Fin k ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = w).card := by
        refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
        · intro v hv
          simpa using hv
        · intro a _ b _ hab
          exact Subtype.ext hab
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hv0 : v ≠ 0 := by
            intro h0
            apply hw
            rw [← hv, h0]
            rfl
          exact ⟨⟨v, hv0⟩, by simpa using hv, rfl⟩
    _ = 2 ^ (n - k) := card_bitString_prefix_eq hk w

/-- Over one period of a maximal-length `sLFSR`, the all-zero `k`-bit pattern (`k ≤ n`) occurs
exactly `2 ^ (n - k) - 1` times. -/
theorem IsMaximalLFSR.count_kTuple_zero {n k : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hk : k ≤ n) :
    (Finset.univ.filter fun t : Fin (2 ^ n - 1) ↦
        (fun j : Fin k ↦
          sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1 (t.val + j.val)) = 0).card =
      2 ^ (n - k) - 1 := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  let e := hmax.orbitEquiv hs
  have h1 :
      (Finset.univ.filter fun t : Fin (2 ^ n - 1) ↦
          (fun j : Fin k ↦ sLFSRStream taps s hn (t.val + j.val)) = 0).card =
        (Finset.univ.filter fun v : {v : BitString n // v ≠ 0} ↦
          (fun j : Fin k ↦ v.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = 0).card := by
    refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      funext j
      rw [← congrFun ht j]
      exact (sLFSRStream_window taps s hn t.val ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm
    · intro a _ b _ hab
      exact e.injective hab
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      funext j
      rw [sLFSRStream_window taps s hn (e.symm v).val ⟨j.val, lt_of_lt_of_le j.isLt hk⟩]
      have hev : (sLFSRStep taps)^[(e.symm v).val] s = v.1 :=
        congrArg Subtype.val (e.apply_symm_apply v)
      rw [hev]
      exact congrFun hv j
  rw [h1]
  set S : Finset (BitString n) :=
    Finset.univ.filter fun v : BitString n ↦
      (fun j : Fin k ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = 0
  have h0mem : (0 : BitString n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have h2 :
      (Finset.univ.filter fun v : {v : BitString n // v ≠ 0} ↦
          (fun j : Fin k ↦ v.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = 0).card =
        (S.erase 0).card := by
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_erase.mpr ⟨v.2, by simpa [S] using hv⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hv0, hvS⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
      exact ⟨⟨v, hv0⟩, by simpa using hvS, rfl⟩
  rw [h2, Finset.card_erase_of_mem h0mem, card_bitString_prefix_eq hk 0]

/-! ### Section 4: Extended LFSR (`eLFSR`) splice theorem and de Bruijn property -/

/-- `prefixNor state = true` iff `state` is either `0` or `lastFlipFlopState`. -/
theorem prefixNor_eq_true_iff {n : ℕ} (state : BitString n) :
    prefixNor state = true ↔ state = 0 ∨ state = lastFlipFlopState := by
  simp only [prefixNor_eq, decide_eq_true_eq]
  constructor
  · intro h
    by_cases hn : 0 < n
    · cases h0 : state ⟨0, hn⟩
      · left
        funext i
        by_cases hi : 0 < i.val
        · exact h i hi
        · have hi0 : i = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
          rw [hi0, h0]; rfl
      · right
        funext i
        by_cases hi : 0 < i.val
        · rw [lastFlipFlopState_of_ne_zero hi.ne', h i hi]
        · have hi0 : i = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
          rw [hi0, h0, lastFlipFlopState_zero]
    · left
      funext i
      exact absurd i.isLt (by omega)
  · rintro (rfl | rfl) i hi
    · rfl
    · exact lastFlipFlopState_of_ne_zero hi.ne'

/-- Outside `{0, lastFlipFlopState}`, `eLFSRStep` agrees identically with `sLFSRStep`. -/
theorem eLFSRStep_eq_sLFSRStep_of_ne {n : ℕ} (taps state : BitString n)
    (h0 : state ≠ 0) (hl : state ≠ lastFlipFlopState) :
    eLFSRStep taps state = sLFSRStep taps state := by
  have hnor : prefixNor state = false := by
    rw [Bool.eq_false_iff]
    intro ht
    rcases (prefixNor_eq_true_iff state).mp ht with rfl | rfl
    · exact h0 rfl
    · exact hl rfl
  funext i
  have hi_lt := i.isLt
  by_cases hi : i.val + 1 < n
  · rw [eLFSRStep_apply_lt taps state i hi, sLFSRStep_apply_lt taps state i hi]
  · have hn : 0 < n := by omega
    have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hi_eq, eLFSRStep_apply_last taps state hn, sLFSRStep_apply_last taps state hn, hnor]
    simp

/-- When `taps 0 = true`, `sLFSRStep` maps `lastFlipFlopState` (`r_n = 1`) directly to
`firstFlipFlopState` (`r_1 = 1`). -/
theorem sLFSRStep_lastFlipFlopState {n : ℕ} {taps : BitString n} (hn : 0 < n)
    (ht0 : taps ⟨0, hn⟩ = true) :
    sLFSRStep taps lastFlipFlopState = firstFlipFlopState := by
  have hdot : taps ⬝ᵥ lastFlipFlopState = true := by
    apply boolToZMod2_injective
    rw [boolToZMod2_dotProduct, boolToZMod2_true, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [ht0]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [lastFlipFlopState_of_ne_zero hj0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  funext i
  have hilt := i.isLt
  by_cases hi : i.val + 1 < n
  · rw [sLFSRStep_apply_lt taps lastFlipFlopState i hi,
      lastFlipFlopState_of_ne_zero (by dsimp only; omega),
      firstFlipFlopState_of_ne_last (by omega)]
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hi_eq, sLFSRStep_apply_last taps lastFlipFlopState hn, hdot, firstFlipFlopState_last hn]

/-- When `taps 0 = true`, `eLFSRStep` maps `lastFlipFlopState` to the all-zero state `0`
(`main.tex:335–337`). -/
theorem eLFSRStep_lastFlipFlopState {n : ℕ} {taps : BitString n} (hn : 0 < n)
    (ht0 : taps ⟨0, hn⟩ = true) :
    eLFSRStep taps lastFlipFlopState = 0 := by
  have hdot : taps ⬝ᵥ lastFlipFlopState = true := by
    apply boolToZMod2_injective
    rw [boolToZMod2_dotProduct, boolToZMod2_true, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [ht0]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [lastFlipFlopState_of_ne_zero hj0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hnor : prefixNor (lastFlipFlopState (n := n)) = true :=
    (prefixNor_eq_true_iff _).mpr (Or.inr rfl)
  funext i
  have hilt := i.isLt
  by_cases hi : i.val + 1 < n
  · rw [eLFSRStep_apply_lt taps lastFlipFlopState i hi,
      lastFlipFlopState_of_ne_zero (by dsimp only; omega)]
    rfl
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hi_eq, eLFSRStep_apply_last taps lastFlipFlopState hn, hdot, hnor]
    rfl

/-- `eLFSRStep` maps the all-zero state `0` to `firstFlipFlopState` (`r_1 = 1`,
`main.tex:335–337`). -/
theorem eLFSRStep_zero {n : ℕ} (taps : BitString n) (hn : 0 < n) :
    eLFSRStep taps 0 = firstFlipFlopState := by
  have hnor : prefixNor (0 : BitString n) = true :=
    (prefixNor_eq_true_iff _).mpr (Or.inl rfl)
  funext i
  have hilt := i.isLt
  by_cases hi : i.val + 1 < n
  · rw [eLFSRStep_apply_lt taps 0 i hi, firstFlipFlopState_of_ne_last (by omega)]
    rfl
  · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hi_eq, eLFSRStep_apply_last taps 0 hn, hnor, firstFlipFlopState_last hn, dotProduct_zero]
    rfl

/-- Exact splice orbit of `eLFSRStep` started at `lastFlipFlopState`: step `1` visits `0`, and
every step `t ∈ [2, 2 ^ n]` equals `(sLFSRStep taps)^[t - 1] lastFlipFlopState`
(`main.tex:335–337`). -/
theorem IsMaximalLFSR.eLFSR_iterate_lastFlipFlop {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) :
    ∀ t ≤ 2 ^ n,
      (eLFSRStep taps)^[t] lastFlipFlopState =
        if t = 0 then lastFlipFlopState
        else if t = 1 then 0
        else (sLFSRStep taps)^[t - 1] lastFlipFlopState := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have ht0 : taps ⟨0, hn⟩ = true := hmax.taps_zero_eq_true
  have hl_ne : lastFlipFlopState (n := n) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
    by_cases ht0' : t = 0
    · subst ht0'
      simp [eLFSRStep_lastFlipFlopState hn ht0]
    · by_cases ht1' : t = 1
      · subst ht1'
        simp [eLFSRStep_zero taps hn, sLFSRStep_lastFlipFlopState hn ht0]
      · simp only [ht0', ht1', ↓reduceIte, Nat.succ_ne_zero,
          show t + 1 ≠ 1 by omega, Nat.add_sub_cancel]
        have hu_ne0 : (sLFSRStep taps)^[t - 1] lastFlipFlopState ≠ 0 :=
          hmax.iterate_ne_zero hl_ne (t - 1)
        have hu_nel : (sLFSRStep taps)^[t - 1] lastFlipFlopState ≠ lastFlipFlopState := by
          intro heq
          have hinj := ((isMaximalLFSR_iff.mp hmax).2 lastFlipFlopState hl_ne).2
          have hpos : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')
          have hlt : t - 1 < 2 ^ n - 1 := by omega
          have h0 : t - 1 = 0 := hinj hlt hpos heq
          omega
        rw [eLFSRStep_eq_sLFSRStep_of_ne taps _ hu_ne0 hu_nel,
          ← Function.iterate_succ_apply' (sLFSRStep taps) (t - 1) lastFlipFlopState,
          show (t - 1).succ = t by omega]

/-- Every `n`-bit extended LFSR built from a maximal-length `sLFSR` has a single cycle of exact
period `2 ^ n` visiting every state in `BitString n` once (`sec:eLFSR`, `main.tex:339–340`). -/
theorem IsMaximalLFSR.eLFSR_full_cycle {n : ℕ} {taps : BitString n} (hmax : IsMaximalLFSR taps)
    (s : BitString n) :
    (eLFSRStep taps)^[2 ^ n] s = s ∧
      Function.Bijective (fun t : Fin (2 ^ n) ↦ (eLFSRStep taps)^[t.val] s) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have hl_ne : lastFlipFlopState (n := n) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  have h2n : 2 ≤ 2 ^ n := by
    simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn
  have hper_l : (eLFSRStep taps)^[2 ^ n] lastFlipFlopState = lastFlipFlopState := by
    rw [hmax.eLFSR_iterate_lastFlipFlop (2 ^ n) le_rfl]
    simp only [show 2 ^ n ≠ 0 by omega, show 2 ^ n ≠ 1 by omega, ↓reduceIte]
    exact ((isMaximalLFSR_iff.mp hmax).2 lastFlipFlopState hl_ne).1
  have hinj_l :
      Function.Injective (fun t : Fin (2 ^ n) ↦ (eLFSRStep taps)^[t.val] lastFlipFlopState) := by
    intro a b hab
    dsimp only at hab
    rw [hmax.eLFSR_iterate_lastFlipFlop a.val a.isLt.le,
      hmax.eLFSR_iterate_lastFlipFlop b.val b.isLt.le] at hab
    have hinj := ((isMaximalLFSR_iff.mp hmax).2 lastFlipFlopState hl_ne).2
    have hpos : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · simp only [ha0, hb0, ↓reduceIte] at hab
      by_cases hb1 : b.val = 1
      · simp only [hb1, ↓reduceIte] at hab
        exact absurd hab hl_ne
      · simp only [hb1, ↓reduceIte] at hab
        have hlt : b.val - 1 < 2 ^ n - 1 := by omega
        have := hinj hpos hlt hab
        omega
    · simp only [ha0, hb0, ↓reduceIte] at hab
      by_cases ha1 : a.val = 1
      · simp only [ha1, ↓reduceIte] at hab
        exact absurd hab.symm hl_ne
      · simp only [ha1, ↓reduceIte] at hab
        have hlt : a.val - 1 < 2 ^ n - 1 := by omega
        have := hinj hlt hpos hab
        omega
    · simp only [ha0, hb0, ↓reduceIte] at hab
      by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1
      · exact Fin.ext (ha1.trans hb1.symm)
      · simp only [ha1, hb1, ↓reduceIte] at hab
        exact absurd hab.symm (hmax.iterate_ne_zero hl_ne (b.val - 1))
      · simp only [ha1, hb1, ↓reduceIte] at hab
        exact absurd hab (hmax.iterate_ne_zero hl_ne (a.val - 1))
      · simp only [ha1, hb1, ↓reduceIte] at hab
        have hltA : a.val - 1 < 2 ^ n - 1 := by omega
        have hltB : b.val - 1 < 2 ^ n - 1 := by omega
        have heq := hinj hltA hltB hab
        exact Fin.ext (by omega)
  have hbij_l :
      Function.Bijective (fun t : Fin (2 ^ n) ↦ (eLFSRStep taps)^[t.val] lastFlipFlopState) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj_l, by rw [Fintype.card_fin, Cslib.BitString.card]⟩
  obtain ⟨k0, rfl⟩ := hbij_l.2 s
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper_l]
  · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
      rw [Fintype.card_fin, Cslib.BitString.card]⟩
    intro a b hab
    dsimp only at hab
    have hper_mod : ∀ m, (eLFSRStep taps)^[m] lastFlipFlopState =
        (eLFSRStep taps)^[m % 2 ^ n] lastFlipFlopState := by
      intro m
      have hdiv : m = 2 ^ n * (m / 2 ^ n) + m % 2 ^ n := (Nat.div_add_mod m (2 ^ n)).symm
      have hmul : ∀ q, (eLFSRStep taps)^[2 ^ n * q] lastFlipFlopState = lastFlipFlopState := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper_l, ih]
      conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, hper_mod,
      hper_mod (b.val + k0.val)] at hab
    have hmod_eq : (a.val + k0.val) % 2 ^ n = (b.val + k0.val) % 2 ^ n :=
      congrArg Fin.val (hinj_l (a₁ := ⟨_, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨_, Nat.mod_lt _ (by omega)⟩) hab)
    have hmeq : a.val ≡ b.val [MOD 2 ^ n] := Nat.ModEq.add_right_cancel' k0.val hmod_eq
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmeq
    exact Fin.ext hmeq

/-- At clock step `t`, coordinate `k` of `eLFSRStep` equals stream bit `t + k`. -/
theorem eLFSRStream_window {n : ℕ} (taps state : BitString n) (hn : 0 < n) (t : ℕ) (k : Fin n) :
    eLFSRStream taps state hn (t + k.val) = ((eLFSRStep taps)^[t] state) k := by
  rcases k with ⟨k, hk⟩
  induction k generalizing t with
  | zero => simp [eLFSRStream_eq]
  | succ k ih =>
    have h1 : t + (k + 1) = (t + 1) + k := by omega
    rw [h1, ih (t + 1) (Nat.lt_of_succ_lt hk), Function.iterate_succ_apply']
    exact eLFSRStep_apply_lt taps ((eLFSRStep taps)^[t] state) ⟨k, Nat.lt_of_succ_lt hk⟩ hk

/-- The primary bit stream of an extended maximal-length LFSR is `2 ^ n`-periodic. -/
theorem IsMaximalLFSR.eLFSR_stream_periodic {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) (s : BitString n) :
    Function.Periodic (eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1) (2 ^ n) := by
  intro t
  simp only [eLFSRStream_eq]
  rw [Function.iterate_add_apply, (hmax.eLFSR_full_cycle s).1]

/-- De Bruijn `k`-tuple uniformity of `eLFSR`: over one period `Fin (2 ^ n)`, every `k`-bit
pattern `w` (`k ≤ n`, including `0^k`) occurs at `(a_t, …, a_{t+k-1})` exactly `2 ^ (n - k)`
times. -/
theorem IsMaximalLFSR.eLFSR_count_kTuple {n k : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) (s : BitString n) (hk : k ≤ n) (w : BitString k) :
    (Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (fun j : Fin k ↦
          eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1 (t.val + j.val)) = w).card =
      2 ^ (n - k) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  let e : Fin (2 ^ n) ≃ BitString n := Equiv.ofBijective _ (hmax.eLFSR_full_cycle s).2
  calc
    (Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (fun j : Fin k ↦ eLFSRStream taps s hn (t.val + j.val)) = w).card
      = (Finset.univ.filter fun v : BitString n ↦
          (fun j : Fin k ↦ v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = w).card := by
        refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          funext j
          rw [← congrFun ht j]
          exact (eLFSRStream_window taps s hn t.val ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).symm
        · intro a _ b _ hab
          exact e.injective hab
        · intro v hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          funext j
          rw [eLFSRStream_window taps s hn (e.symm v).val ⟨j.val, lt_of_lt_of_le j.isLt hk⟩]
          have hev : (eLFSRStep taps)^[(e.symm v).val] s = v := e.apply_symm_apply v
          rw [hev]
          exact congrFun hv j
    _ = 2 ^ (n - k) := card_bitString_prefix_eq hk w

/-! ### Period-vs-chunk coprimality laws (`main.tex:217–219`, `327–340`, `762–763`) -/

/-- `2 ^ n - 1` is odd and hence always coprime with `2` (`main.tex:217–219`, `328–329`). -/
theorem coprime_two_pow_sub_one_two {n : ℕ} (hn : 0 < n) : Nat.Coprime (2 ^ n - 1) 2 := by
  have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  obtain ⟨k, hk⟩ := heven
  have hpos : 0 < k := by
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  rw [hk, show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
  simp [Nat.Coprime]

/-- `2 ^ n - 1` is coprime with `3` iff `n` is odd; in particular, even `n` (such as `n = 16`)
violate coprimality with the 3-bit extractor (`main.tex:331`). -/
theorem coprime_two_pow_sub_one_three_iff {n : ℕ} :
    Nat.Coprime (2 ^ n - 1) 3 ↔ Odd n := by
  have hmod : ∀ m : ℕ, 2 ^ m % 3 = if Even m then 1 else 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hm : Even m
      · have hnot : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
        simp [hm, hnot]
      · have hev : Even (m + 1) := by simpa [Nat.even_add_one] using hm
        simp [hm, hev]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.coprime_comm, (by decide : Nat.Prime 3).coprime_iff_not_dvd]
  have hdvd : 3 ∣ 2 ^ n - 1 ↔ Even n := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hm := hmod n
    by_cases he : Even n
    · simp only [he, ↓reduceIte] at hm
      simp only [he, iff_true]
      omega
    · simp only [he, ↓reduceIte] at hm
      simp only [he, iff_false]
      omega
  rw [hdvd, Nat.not_even_iff_odd]

/-- `2 ^ n` is always coprime with `3` (`main.tex:339–340`). -/
theorem coprime_two_pow_three (n : ℕ) : Nat.Coprime (2 ^ n) 3 :=
  Nat.Coprime.pow_left n (by decide : Nat.Coprime 2 3)

/-- `2 ^ n - 1` is always coprime with `4`, supporting the 4-bit extractor on `sLFSR`
(`main.tex:762–763`). -/
theorem coprime_two_pow_sub_one_four {n : ℕ} (hn : 0 < n) : Nat.Coprime (2 ^ n - 1) 4 := by
  have h := coprime_two_pow_sub_one_two hn
  simpa using h.pow_right 2

/-! ### Formalization note: literal `NAND` vs. Fig. 3's `NOR` gate (`main.tex:245`, `333–337`) -/

/-- For every `n ≥ 3`, a literal `(n - 1)`-input `NAND` gate outputs `true` on `firstFlipFlopState`
(where `r_1 = 1` and `r_2 = … = r_n = 0`), inverting the feedback outside the all-zero prefix,
whereas `prefixNor` (Fig. 3's `nor gate`) outputs `false` as required by `main.tex:334–335`. -/
theorem prefixNand_firstFlipFlopState_eq_true {n : ℕ} (hn : 3 ≤ n) :
    prefixNand (firstFlipFlopState (n := n)) = true ∧
      prefixNor (firstFlipFlopState (n := n)) = false := by
  constructor
  · simp only [prefixNand_eq, decide_eq_true_eq]
    intro hall
    have h1 := hall ⟨1, by omega⟩ Nat.one_pos
    rw [firstFlipFlopState_of_ne_last (by dsimp only; omega)] at h1
    exact Bool.noConfusion h1
  · simp only [prefixNor_eq, decide_eq_false_iff_not]
    intro hall
    have htop := hall ⟨n - 1, by omega⟩ (by dsimp only; omega)
    rw [firstFlipFlopState_last (by omega)] at htop
    exact Bool.noConfusion htop

/-- Remarkably, when `taps` has even Hamming weight (as holds for every primitive polynomial of
degree `n ≥ 2`, including `sLFSR16Taps`), `eLFSRNandStep taps` is bit-complement conjugate to
`eLFSRStep taps`. -/
theorem eLFSRNandStep_conj_eLFSRStep {n : ℕ} {taps : BitString n}
    (heven : Even (Finset.univ.filter fun i : Fin n ↦ taps i = true).card) (state : BitString n) :
    eLFSRNandStep taps (fun i ↦ !state i) = fun i ↦ !(eLFSRStep taps state i) := by
  have hdot : taps ⬝ᵥ (fun i ↦ !state i) = taps ⬝ᵥ state := by
    apply boolToZMod2_injective
    rw [boolToZMod2_dotProduct, boolToZMod2_dotProduct]
    have hsplit :
        ∑ i : Fin n, boolToZMod2 (taps i) * boolToZMod2 (!state i) =
          (∑ i : Fin n, boolToZMod2 (taps i) * boolToZMod2 (state i)) +
            ∑ i : Fin n, boolToZMod2 (taps i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [boolToZMod2_not, mul_add, mul_one]
    rw [hsplit]
    have hsum_taps : ∑ i : Fin n, boolToZMod2 (taps i) = 0 := by
      have hcard :
          ∑ i : Fin n, boolToZMod2 (taps i) =
            ((Finset.univ.filter fun i : Fin n ↦ taps i = true).card : ZMod 2) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases taps i <;> simp
      rw [hcard]
      rcases heven with ⟨k, hk⟩
      rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    rw [hsum_taps, add_zero]
  have hgate : prefixNand (fun i ↦ !state i) = !(prefixNor state) := by
    simp only [prefixNand_eq, prefixNor_eq]
    by_cases h : ∀ i : Fin n, 0 < i.val → state i = false
    · have h1 : decide (∀ i : Fin n, 0 < i.val → state i = false) = true := decide_eq_true h
      have h2 : ¬ ¬ ∀ i : Fin n, 0 < i.val → (!state i) = true :=
        not_not.mpr fun i hi ↦ by simp [h i hi]
      rw [h1, decide_eq_false h2]
      rfl
    · have h1 : decide (∀ i : Fin n, 0 < i.val → state i = false) = false := decide_eq_false h
      have h2 : ¬ ∀ i : Fin n, 0 < i.val → (!state i) = true := fun hall ↦
        h fun i hi ↦ by simpa using hall i hi
      rw [h1, decide_eq_true h2]
      rfl
  funext i
  have hi_lt := i.isLt
  by_cases hi : i.val + 1 < n
  · rw [eLFSRNandStep_apply_lt taps (fun i ↦ !state i) i hi, eLFSRStep_apply_lt taps state i hi]
  · have hn : 0 < n := by omega
    have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hi_eq, eLFSRNandStep_apply_last taps (fun i ↦ !state i) hn,
      eLFSRStep_apply_last taps state hn, hdot, hgate]
    cases taps ⬝ᵥ state <;> cases prefixNor state <;> decide

/-- Because of bit-complement conjugacy, `eLFSRNandStep taps` also has exact cycle length `2 ^ n`
whenever `taps` is maximal-length and has even Hamming weight. -/
theorem IsMaximalLFSR.eLFSRNand_full_cycle {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps)
    (heven : Even (Finset.univ.filter fun i : Fin n ↦ taps i = true).card) (s : BitString n) :
    (eLFSRNandStep taps)^[2 ^ n] s = s ∧
      Function.Bijective (fun t : Fin (2 ^ n) ↦ (eLFSRNandStep taps)^[t.val] s) := by
  let comp : BitString n ≃ BitString n :=
    { toFun := fun v i ↦ !v i
      invFun := fun v i ↦ !v i
      left_inv := fun v ↦ by funext i; simp
      right_inv := fun v ↦ by funext i; simp }
  have hiter : ∀ (t : ℕ) (v : BitString n),
      (eLFSRNandStep taps)^[t] (comp v) = comp ((eLFSRStep taps)^[t] v) := by
    intro t
    induction t with
    | zero => intro v; rfl
    | succ t ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact eLFSRNandStep_conj_eLFSRStep heven ((eLFSRStep taps)^[t] v)
  have hcyc := hmax.eLFSR_full_cycle (comp s)
  have hcs : comp (comp s) = s := comp.left_inv s
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hcs]
    rw [hiter, hcyc.1, hcs]
  · have hfn : (fun t : Fin (2 ^ n) ↦ (eLFSRNandStep taps)^[t.val] s) =
        comp ∘ (fun t : Fin (2 ^ n) ↦ (eLFSRStep taps)^[t.val] (comp s)) := by
      funext t
      conv_lhs => rw [← hcs]
      exact hiter t.val (comp s)
    rw [hfn]
    exact comp.bijective.comp hcyc.2

end Papers.arxiv_2404_12011
