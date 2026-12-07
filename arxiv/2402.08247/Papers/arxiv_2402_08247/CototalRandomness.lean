module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Reduce
public import PaperLib.Computability.TuringDegree.Enumeration.HyperEnumeration
public import Papers.arxiv_2402_08247.Defs
public import Papers.arxiv_2402_08247.RandomnessHierarchy
public import TauCeti.Computability.Hierarchy.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real
import PaperLib.Computability.TuringDegree.DeltaTwo
import Papers.arxiv_2402_08247.ArithmeticalHierarchy
import Papers.arxiv_2402_08247.ArithmeticalRandomness
import Papers.arxiv_2402_08247.AutoreducibilityMeasure
import Papers.arxiv_2402_08247.DegreeRelations
import Papers.arxiv_2402_08247.LeftmostRandomness
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE

/-!
# Randomness Bounds for Cototal Sets and Cototal Enumeration Degrees

Formalization of Section 3 (Theorems 3.1–3.4) of Ang Li, *Introenumerability, Autoreducibility,
and Randomness* (`arXiv:2402.08247v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Theorem 3.1**: Every fixed cototal witness class
  `{X | seqToSet X = ceEnumOp e (seqToSet X)ᶜ}` is lightface $\Pi^0_2$ and null, so no weakly
  $2$-random set is cototal (`not_isCototal_of_isWeaklyNRandom_two`).
- **Theorem 3.2**: Every left-c.e. sequence defines a cototal set
  (`isCototal_of_isLeftCESeq`), yielding a $1$-random cototal set via Chaitin's $\Omega$
  (`exists_isMartinLofRandom_and_isCototal`, `exists_isNRandom_one_and_isCototal`).
- **Theorem 3.3**: Using the positive enumeration jump `enumJump A = {x | x ∈ ceEnumOp x A}`,
  every set of cototal enumeration degree satisfies `A ≤_e (enumJump A)ᶜ`, each class
  `{X | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ}` is lightface $\Pi^0_3$ and
  $\Psi_e$-autoreducible (hence null), so no weakly $3$-random set has cototal enumeration degree
  (`not_hasCototalEDegree_of_isWeaklyNRandom_three`).
- **Theorem 3.4**: Every $\Sigma^0_2$ set has cototal enumeration degree
  (`sigma_two_hasCototalEDegree`), and Chaitin's relativized $\Omega^{\emptyset'}$ yields a
  $2$-random set of cototal (hence uniformly introenumerable and introenumerable) enumeration
  degree (`exists_isNRandom_two_and_hasCototalEDegree`,
  `exists_isNRandom_two_and_hasUniformlyIntroenumerableEDegree`,
  `exists_isNRandom_two_and_hasIntroenumerableEDegree`).

## Main declarations

- `Papers.arxiv_2402_08247.isLightfacePi0_two_setOf_seqToSet_eq_ceEnumOp_compl`,
  `Papers.arxiv_2402_08247.fairCoinMeasure_setOf_seqToSet_eq_ceEnumOp_compl`,
  `Papers.arxiv_2402_08247.not_isCototal_of_isWeaklyNRandom_two`,
  `Papers.arxiv_2402_08247.not_isCototal_setToSeq_of_isWeaklyNRandom_two`,
  `Papers.arxiv_2402_08247.not_isCototal_of_isNRandom_two`: Theorem 3.1.
- `Papers.arxiv_2402_08247.isCototal_of_isLeftCESeq`,
  `Papers.arxiv_2402_08247.exists_isMartinLofRandom_and_isCototal`,
  `Papers.arxiv_2402_08247.exists_isNRandom_one_and_isCototal`: Theorem 3.2.
- `Papers.arxiv_2402_08247.enumJump`, `Papers.arxiv_2402_08247.enumerationReducible_enumJump`,
  `Papers.arxiv_2402_08247.enumerationReducible_compl_enumJump_of_hasCototalEDegree`,
  `Papers.arxiv_2402_08247.isLightfacePi0_three_setOf_seqToSet_eq_ceEnumOp_compl_enumJump`,
  `Papers.arxiv_2402_08247.fairCoinMeasure_setOf_seqToSet_eq_ceEnumOp_compl_enumJump`,
  `Papers.arxiv_2402_08247.not_hasCototalEDegree_of_isWeaklyNRandom_three`,
  `Papers.arxiv_2402_08247.not_hasCototalEDegree_setToSeq_of_isWeaklyNRandom_three`,
  `Papers.arxiv_2402_08247.not_hasCototalEDegree_of_isNRandom_three`,
  `Papers.arxiv_2402_08247.line256_implication_counterexample`,
  `Papers.arxiv_2402_08247.setOf_seqToSet_eq_ceEnumOp_compl_enumJump_eq`: Theorem 3.3 and
  line-256 display discrepancy counterexample and repair.
- `Papers.arxiv_2402_08247.sigma_two_hasCototalEDegree`,
  `Papers.arxiv_2402_08247.exists_isNRandom_two_and_hasCototalEDegree`,
  `Papers.arxiv_2402_08247.exists_isNRandom_two_and_hasUniformlyIntroenumerableEDegree`,
  `Papers.arxiv_2402_08247.exists_isNRandom_two_and_hasIntroenumerableEDegree`: Theorem 3.4.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`), Section 3
(lines 220–269):
- Theorem 3.1 (lines 224–235)
- Theorem 3.2 (lines 239–245)
- Theorem 3.3 (lines 249–259)
- Theorem 3.4 (lines 263–269)

## Formalization Notes

In `main.tex` (`arXiv:2402.08247v1`), line 256, the display defining
the class `{A : A = Γ_e^{\overline{K_A}}}` writes `(∃ y) (⟨n, y⟩ ∈ Γ_e → D_y ∩ K_A = ∅)` with
an implication `→` rather than a conjunction `∧`. For an empty operator `Γ_e = ∅`, the right-hand
formula holds for every `A` (measure `1`), whereas `A = Γ_e^{\overline{K_A}}` holds only for
`A = ∅` (measure `0`). Formalized in `line256_implication_counterexample` and repaired in
`setOf_seqToSet_eq_ceEnumOp_compl_enumJump_eq`.
-/

public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable Nat.Partrec
open TauCeti.ArithmeticalHierarchy TauCeti.Enumeration
open PaperLib PaperLib.Computability PaperLib.Enumeration

/-! ### Shared bitwise and computability helpers -/

section Helpers

private lemma lt_of_mem_bitIndices {k y : ℕ} (hk : k ∈ y.bitIndices) : k < y := by
  have hbit : y.testBit k = true := Nat.mem_bitIndices.mp hk
  exact k.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hbit)

private lemma mem_equivBitIndices_iff_mem_bitIndices {k y : ℕ} :
    k ∈ (Finset.equivBitIndices y : Set ℕ) ↔ k ∈ y.bitIndices := by
  simp [Finset.equivBitIndices_apply]

private lemma prefixWord_getElem?_eq_some_iff {X : ℕ → Bool} {m k : ℕ} {b : Bool} :
    (k < (prefixWord X m).length ∧ (prefixWord X m)[k]? = some b) ↔ k < m ∧ X k = b := by
  rw [length_prefixWord]
  constructor
  · rintro ⟨hk, hget⟩
    rw [List.getElem?_eq_getElem (by simpa using hk), getElem_prefixWord, Option.some.injEq]
      at hget
    exact ⟨hk, hget⟩
  · rintro ⟨hk, hXk⟩
    refine ⟨hk, ?_⟩
    rw [List.getElem?_eq_getElem (by simpa using hk), getElem_prefixWord, hXk]

private lemma summable_cantorTerms (X : ℕ → Bool) :
    Summable (fun i : ℕ ↦ if X i then (1 / 2 : ℝ) ^ (i + 1) else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> norm_num)
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1))

private lemma summable_half_pow_shift (m : ℕ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) := by
  have h := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left ((1 / 2 : ℝ) ^ (m + 2))
  refine h.congr fun j ↦ ?_
  rw [← pow_add]
  congr 1
  omega

private lemma tsum_half_pow_shift (m : ℕ) :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) = (1 / 2 : ℝ) ^ (m + 1) := by
  have hgeom : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have heq : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) =
      fun j : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ j := by
    ext j
    rw [← pow_add]
    congr 1
    omega
  rw [heq, tsum_mul_left, hgeom, show m + 2 = (m + 1) + 1 by omega, pow_succ]
  ring

private lemma cantorRealVal_eq_sum_add_tail (X : ℕ → Bool) (m : ℕ) :
    cantorRealVal X =
      (∑ i ∈ Finset.range m, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0) +
        (∑' j : ℕ, if X (j + m) then (1 / 2 : ℝ) ^ (j + m + 1) else 0) := by
  rw [cantorRealVal_def]
  exact ((summable_cantorTerms X).sum_add_tsum_nat_add m).symm

private lemma cantorRealVal_tail_lt {X : ℕ → Bool} {m : ℕ}
    (hfalse : ∃ j ≥ m + 1, X j = false) :
    (∑' j : ℕ, if X (j + (m + 1)) then (1 / 2 : ℝ) ^ (j + (m + 1) + 1) else 0) <
      (1 / 2 : ℝ) ^ (m + 1) := by
  obtain ⟨j₀, hj₀, hj₀f⟩ := hfalse
  let f : ℕ → ℝ := fun j ↦ if X (j + (m + 1)) then (1 / 2 : ℝ) ^ (j + (m + 1) + 1) else 0
  let g : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + (m + 1) + 1)
  have hf : Summable f := (summable_cantorTerms X).comp_injective (add_left_injective (m + 1))
  have hg : Summable g := summable_half_pow_shift m
  have hle : ∀ j : ℕ, f j ≤ g j := fun j ↦ by
    dsimp only [f, g]
    split_ifs
    · exact le_rfl
    · positivity
  have hlt : f (j₀ - (m + 1)) < g (j₀ - (m + 1)) := by
    dsimp only [f, g]
    rw [Nat.sub_add_cancel hj₀, hj₀f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    positivity
  exact (hf.tsum_lt_tsum hle hlt hg).trans_eq (tsum_half_pow_shift m)

private lemma cantorRealVal_tail_pos {X : ℕ → Bool} {m : ℕ}
    (htrue : ∃ j ≥ m + 1, X j = true) :
    0 < (∑' j : ℕ, if X (j + (m + 1)) then (1 / 2 : ℝ) ^ (j + (m + 1) + 1) else 0) := by
  obtain ⟨j₀, hj₀, hj₀t⟩ := htrue
  let f : ℕ → ℝ := fun j ↦ if X (j + (m + 1)) then (1 / 2 : ℝ) ^ (j + (m + 1) + 1) else 0
  have hf : Summable f := (summable_cantorTerms X).comp_injective (add_left_injective (m + 1))
  have hpos : 0 < f (j₀ - (m + 1)) := by
    dsimp only [f]
    rw [Nat.sub_add_cancel hj₀, hj₀t]
    simp only [↓reduceIte]
    positivity
  exact hpos.trans_le (hf.le_tsum (j₀ - (m + 1)) fun j _ ↦ by
    dsimp only [f]; split_ifs <;> positivity)

end Helpers

/-! ### Theorem 3.1: Weakly 2-random sets are not cototal -/

section Theorem3_1

private def cototalFwdPred (e : ℕ) (p : ℕ × List Bool) : Prop :=
  (p.1 < p.2.length ∧ p.2[p.1]? = some false) ∨
    ∃ y : ℕ, Nat.pair p.1 y ∈ ceSet e ∧
      ∀ k ∈ y.bitIndices, k < p.2.length ∧ p.2[k]? = some false

private lemma rePred_cototalFwdPred (e : ℕ) : REPred (cototalFwdPred e) := by
  have hleft : REPred (fun p : ℕ × List Bool ↦ p.1 < p.2.length ∧ p.2[p.1]? = some false) :=
    ((Primrec.nat_lt.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)).and
      (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd Primrec.fst)
        (Primrec.const (some false)))).computablePred.to_re
  have hmem : REPred (fun q : (ℕ × List Bool) × ℕ ↦ Nat.pair q.1.1 q.2 ∈ ceSet e) :=
    REPred.preimage
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
      (rePred_mem_ceSet e)
  have hbitRel : PrimrecRel
      (fun (k : ℕ) (q : (ℕ × List Bool) × ℕ) ↦ k < q.1.2.length ∧ q.1.2[k]? = some false) :=
    (Primrec.nat_lt.comp Primrec.fst
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).and
      (Primrec.eq.comp
        (Primrec.list_getElem?.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
        (Primrec.const (some false)))
  have hbits : REPred (fun q : (ℕ × List Bool) × ℕ ↦
      ∀ k ∈ q.2.bitIndices, k < q.1.2.length ∧ q.1.2[k]? = some false) :=
    (((PrimrecRel.forall_mem_list hbitRel).comp
      (Primrec.nat_bitIndices.comp Primrec.snd) Primrec.id).computablePred.to_re).of_eq
      fun _ ↦ Iff.rfl
  exact hleft.or (REPred.exists_primcodable (hmem.and hbits))

private def cototalBwdPred (e : ℕ) (p : ℕ × List Bool) : Prop :=
  let n := p.1.unpair.1
  let y := p.1.unpair.2.unpair.1
  let s := p.1.unpair.2.unpair.2
  n < p.2.length ∧ (∀ k ∈ y.bitIndices, k < p.2.length) ∧
    (Nat.pair n y ∈ (ofNat Code e).domStage s →
      p.2[n]? = some true ∨ ∃ k ∈ y.bitIndices, p.2[k]? = some true)

private lemma primrecPred_cototalBwdPred (e : ℕ) : PrimrecPred (cototalBwdPred e) := by
  have hn : Primrec (fun p : ℕ × List Bool ↦ p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hy : Primrec (fun p : ℕ × List Bool ↦ p.1.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hs : Primrec (fun p : ℕ × List Bool ↦ p.1.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hlen : Primrec (fun p : ℕ × List Bool ↦ p.2.length) := Primrec.list_length.comp Primrec.snd
  have hnlt : PrimrecPred (fun p : ℕ × List Bool ↦ p.1.unpair.1 < p.2.length) :=
    Primrec.nat_lt.comp hn hlen
  have hltRel : PrimrecRel (fun (k : ℕ) (p : ℕ × List Bool) ↦ k < p.2.length) :=
    Primrec.nat_lt.comp Primrec.fst (hlen.comp Primrec.snd)
  have hbitslt : PrimrecPred (fun p : ℕ × List Bool ↦
      ∀ k ∈ p.1.unpair.2.unpair.1.bitIndices, k < p.2.length) :=
    ((PrimrecRel.forall_mem_list hltRel).comp
      (Primrec.nat_bitIndices.comp hy) Primrec.id).of_eq fun _ ↦ Iff.rfl
  have hdom : PrimrecPred (fun p : ℕ × List Bool ↦
      Nat.pair p.1.unpair.1 p.1.unpair.2.unpair.1 ∈ (ofNat Code e).domStage
        p.1.unpair.2.unpair.2) :=
    Code.primrecRel_mem_domStage.comp ((Primrec.const (ofNat Code e)).pair hs)
      (Primrec₂.natPair.comp hn hy)
  have hnt : PrimrecPred (fun p : ℕ × List Bool ↦ p.2[p.1.unpair.1]? = some true) :=
    Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd hn) (Primrec.const (some true))
  have htrueRel : PrimrecRel (fun (k : ℕ) (p : ℕ × List Bool) ↦ p.2[k]? = some true) :=
    Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (Primrec.const (some true))
  have hkex : PrimrecPred (fun p : ℕ × List Bool ↦
      ∃ k ∈ p.1.unpair.2.unpair.1.bitIndices, p.2[k]? = some true) :=
    ((PrimrecRel.exists_mem_list htrueRel).comp
      (Primrec.nat_bitIndices.comp hy) Primrec.id).of_eq fun _ ↦ Iff.rfl
  have himp : PrimrecPred (fun p : ℕ × List Bool ↦
      Nat.pair p.1.unpair.1 p.1.unpair.2.unpair.1 ∈ (ofNat Code e).domStage
          p.1.unpair.2.unpair.2 →
        p.2[p.1.unpair.1]? = some true ∨
          ∃ k ∈ p.1.unpair.2.unpair.1.bitIndices, p.2[k]? = some true) :=
    (hdom.not.or (hnt.or hkex)).of_eq fun _ ↦ imp_iff_not_or.symm
  exact (hnlt.and (hbitslt.and himp)).of_eq fun _ ↦ Iff.rfl

/-- **Theorem 3.1 (complexity step)**: For every enumeration index `e : ℕ`,
the class `{X : ℕ → Bool | seqToSet X = ceEnumOp e (seqToSet X)ᶜ}` is lightface $\Pi^0_2$. -/
theorem isLightfacePi0_two_setOf_seqToSet_eq_ceEnumOp_compl (e : ℕ) :
    IsLightfacePi0 2 {X : ℕ → Bool | seqToSet X = ceEnumOp e (seqToSet X)ᶜ} := by
  let S₁ : Set (ℕ → Bool) := {X | ∀ n : ℕ, ∃ m : ℕ, cototalFwdPred e (n, prefixWord X m)}
  let S₂ : Set (ℕ → Bool) := {X | ∀ a : ℕ, ∃ m : ℕ, cototalBwdPred e (a, prefixWord X m)}
  have hS₁ : IsLightfacePi0 2 S₁ := isLightfacePi0_two_of_rePred (rePred_cototalFwdPred e)
  have hS₂ : IsLightfacePi0 2 S₂ :=
    isLightfacePi0_two_of_rePred (primrecPred_cototalBwdPred e).computablePred.to_re
  have hEq : {X : ℕ → Bool | seqToSet X = ceEnumOp e (seqToSet X)ᶜ} = S₁ ∩ S₂ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.ext_iff, mem_seqToSet, mem_ceEnumOp, Set.mem_inter_iff,
      S₁, S₂]
    constructor
    · intro hX
      refine ⟨fun n ↦ ?_, fun a ↦ ?_⟩
      · cases hXn : X n
        · refine ⟨n + 1, Or.inl ?_⟩
          exact prefixWord_getElem?_eq_some_iff.mpr ⟨Nat.lt_succ_self n, hXn⟩
        · obtain ⟨y, hy, hsub⟩ := (hX n).mp hXn
          refine ⟨y, Or.inr ⟨y, hy, fun k hk ↦ prefixWord_getElem?_eq_some_iff.mpr ?_⟩⟩
          refine ⟨lt_of_mem_bitIndices hk, ?_⟩
          exact notMem_seqToSet.mp (hsub (mem_equivBitIndices_iff_mem_bitIndices.mpr hk))
      · let n := a.unpair.1
        let y := a.unpair.2.unpair.1
        let s := a.unpair.2.unpair.2
        refine ⟨max (n + 1) y, ?_, ?_, fun hdom ↦ ?_⟩
        · rw [length_prefixWord]
          exact lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
        · intro k hk
          rw [length_prefixWord]
          exact lt_of_lt_of_le (lt_of_mem_bitIndices hk) (le_max_right _ _)
        · cases hXn : X n
          · have hce : Nat.pair n y ∈ ceSet e :=
              mem_ceSet.mpr ((ofNat Code e).exists_mem_domStage_iff.mp ⟨s, hdom⟩)
            have hnotSub : ¬ ((Finset.equivBitIndices y : Set ℕ) ⊆ (seqToSet X)ᶜ) := by
              intro hsub
              have hXt := (hX n).mpr ⟨y, hce, hsub⟩
              rw [hXn] at hXt
              exact Bool.false_ne_true hXt
            obtain ⟨k, hk, hkX⟩ := Set.not_subset.mp hnotSub
            have hk_mem : k ∈ seqToSet X := by simpa using hkX
            have hk_bits : k ∈ y.bitIndices := mem_equivBitIndices_iff_mem_bitIndices.mp hk
            refine Or.inr ⟨k, hk_bits, ?_⟩
            exact (prefixWord_getElem?_eq_some_iff.mpr
              ⟨lt_of_lt_of_le (lt_of_mem_bitIndices hk_bits) (le_max_right _ _),
                mem_seqToSet.mp hk_mem⟩).2
          · refine Or.inl (prefixWord_getElem?_eq_some_iff.mpr
              ⟨lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), hXn⟩).2
    · rintro ⟨h1, h2⟩ n
      constructor
      · intro hXn
        obtain ⟨m, hm⟩ := h1 n
        rcases hm with hfalse | ⟨y, hy, hbits⟩
        · have hXf := (prefixWord_getElem?_eq_some_iff.mp hfalse).2
          rw [hXn] at hXf
          exact absurd hXf (by decide)
        · refine ⟨y, hy, fun k hk ↦ ?_⟩
          have hk' := hbits k (mem_equivBitIndices_iff_mem_bitIndices.mp hk)
          exact notMem_seqToSet.mpr (prefixWord_getElem?_eq_some_iff.mp hk').2
      · rintro ⟨y, hy, hsub⟩
        obtain ⟨s, hs⟩ := (ofNat Code e).exists_mem_domStage_iff.mpr (mem_ceSet.mp hy)
        obtain ⟨m, hm1, hm2, himp⟩ := h2 (Nat.pair n (Nat.pair y s))
        simp only [Nat.unpair_pair] at hm1 hm2 himp
        rcases himp hs with hnt | ⟨k, hk, hkt⟩
        · exact (prefixWord_getElem?_eq_some_iff.mp ⟨hm1, hnt⟩).2
        · have hXk := (prefixWord_getElem?_eq_some_iff.mp ⟨hm2 k hk, hkt⟩).2
          exact absurd (mem_seqToSet.mpr hXk)
            (hsub (mem_equivBitIndices_iff_mem_bitIndices.mpr hk))
  rw [hEq]
  exact hS₁.inter hS₂

/-- Each fixed cototal witness class `{X | seqToSet X = ceEnumOp e (seqToSet X)ᶜ}` has
fair-coin measure `0`. -/
theorem fairCoinMeasure_setOf_seqToSet_eq_ceEnumOp_compl (e : ℕ) :
    fairCoinMeasure {X : ℕ → Bool | seqToSet X = ceEnumOp e (seqToSet X)ᶜ} = 0 := by
  refine MeasureTheory.measure_mono_null (fun X hX ↦ ?_) fairCoinMeasure_hyperCototal_eq_zero
  exact isCototal_to_isHyperCototal
    (isCototal_iff.mpr (enumerationReducible_iff_exists_ceEnumOp.mpr ⟨e, hX.symm⟩))

/-- **Theorem 3.1**: No weakly $2$-random sequence in Cantor space represents
a cototal set. -/
theorem not_isCototal_of_isWeaklyNRandom_two {X : ℕ → Bool} (hX : IsWeaklyNRandom 2 X) :
    ¬ IsCototal (seqToSet X) := by
  intro hcot
  obtain ⟨e, he⟩ := enumerationReducible_iff_exists_ceEnumOp.mp (isCototal_iff.mp hcot)
  exact hX {Y | seqToSet Y = ceEnumOp e (seqToSet Y)ᶜ}
    (isLightfacePi0_two_setOf_seqToSet_eq_ceEnumOp_compl e)
    (fairCoinMeasure_setOf_seqToSet_eq_ceEnumOp_compl e) he.symm

/-- **Theorem 3.1 (set form)**: If `setToSeq A` is weakly $2$-random, then
`A` is not cototal. -/
theorem not_isCototal_setToSeq_of_isWeaklyNRandom_two {A : Set ℕ}
    (hA : IsWeaklyNRandom 2 (setToSeq A)) : ¬ IsCototal A := by
  simpa using not_isCototal_of_isWeaklyNRandom_two hA

/-- Corollary of Theorem 3.1: no $2$-random sequence represents a cototal set. -/
theorem not_isCototal_of_isNRandom_two {X : ℕ → Bool} (hX : IsNRandom 2 X) :
    ¬ IsCototal (seqToSet X) :=
  not_isCototal_of_isWeaklyNRandom_two hX.two_isWeaklyNRandom_two

end Theorem3_1

/-! ### Theorem 3.2: Existence of a 1-random cototal set -/

section Theorem3_2

private def dyadicNatApprox (b : ℕ → ℕ → Bool) (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, if b s i then 2 ^ (s - (i + 1)) else 0

private lemma dyadicRatApprox_eq_dyadicNatApprox (b : ℕ → ℕ → Bool) (s : ℕ) :
    dyadicRatApprox b s = (dyadicNatApprox b s : ℚ) / (2 : ℚ) ^ s := by
  rw [dyadicRatApprox_def, dyadicNatApprox, eq_div_iff (pow_ne_zero s (by norm_num))]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i + 1 ≤ s := Finset.mem_range.mp hi
  cases b s i
  · simp
  · simp only [↓reduceIte, one_div, inv_pow]
    have hpow : (2 : ℚ) ^ s = (2 : ℚ) ^ (s - (i + 1)) * (2 : ℚ) ^ (i + 1) := by
      rw [← pow_add, Nat.sub_add_cancel his]
    rw [hpow]
    field_simp

private lemma computableIn_dyadicNatApprox {O : Set (ℕ →. ℕ)} {b : ℕ → ℕ → Bool}
    (hb : ComputableIn₂ O b) : ComputableIn O (dyadicNatApprox b) := by
  let step : ℕ → ℕ × ℕ → ℕ := fun s p ↦ p.2 + cond (b s p.1) (2 ^ (s - (p.1 + 1))) 0
  have hcond : ComputableIn O (fun q : Bool × (ℕ × ℕ) ↦ cond q.1 q.2.1 q.2.2) :=
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn
  have hb' : ComputableIn O (fun q : ℕ × (ℕ × ℕ) ↦ b q.1 q.2.1) :=
    hb.comp (ComputableIn.fst.pair (ComputableIn.fst.comp ComputableIn.snd))
  have hpow : ComputableIn O (fun q : ℕ × (ℕ × ℕ) ↦ 2 ^ (q.1 - (q.2.1 + 1))) :=
    (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))).computableIn
  have hstep : ComputableIn₂ O step :=
    (Primrec.nat_add.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hcond.comp (hb'.pair (hpow.pair (ComputableIn.const 0)))))).of_eq
      fun _ ↦ rfl
  have hrec := ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hstep
  refine hrec.of_eq fun s ↦ congrArg Part.some ?_
  have haux : ∀ k : ℕ, Nat.rec 0 (fun n acc ↦ step s (n, acc)) k =
      ∑ i ∈ Finset.range k, if b s i then 2 ^ (s - (i + 1)) else 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, ih, step]
      cases b s k <;> simp
  exact haux s

private def threshNat (m u : ℕ) : ℕ :=
  (∑ i ∈ Finset.range m, if u.testBit i then 0 else 2 ^ (m - i)) + 1

private lemma primrec₂_threshNat : Primrec₂ threshNat := by
  let step : ℕ × ℕ → ℕ × ℕ → ℕ :=
    fun p q ↦ q.2 + cond (p.2.testBit q.1) 0 (2 ^ (p.1 - q.1))
  have hstep : Primrec₂ step :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.cond
        (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const 0)
        (Primrec.nat_pow.comp (Primrec.const 2)
          (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))
  have hrec := Primrec.nat_rec' Primrec.fst (Primrec.const 0) hstep
  refine (Primrec.succ.comp hrec).to₂.of_eq fun m u ↦ ?_
  have haux : ∀ k : ℕ, Nat.rec 0 (fun n acc ↦ step (m, u) (n, acc)) k =
      ∑ i ∈ Finset.range k, if u.testBit i then 0 else 2 ^ (m - i) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, ih, step]
      cases u.testBit k <;> simp
  simp [threshNat, haux m]

private lemma threshNat_div_eq (m u : ℕ) :
    (threshNat m u : ℚ) / (2 : ℚ) ^ (m + 1) =
      (∑ i ∈ Finset.range m, if u.testBit i then 0 else (1 / 2 : ℚ) ^ (i + 1)) +
        (1 / 2 : ℚ) ^ (m + 1) := by
  rw [div_eq_iff (pow_ne_zero (m + 1) (by norm_num))]
  simp only [threshNat, Nat.cast_add, Nat.cast_sum, Nat.cast_one, add_mul, Finset.sum_mul,
    one_div, inv_pow]
  rw [inv_mul_cancel₀ (pow_ne_zero (m + 1) (by norm_num))]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  cases u.testBit i
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℚ) ^ (m + 1) = (2 : ℚ) ^ (m - i) * (2 : ℚ) ^ (i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    field_simp
  · simp

private lemma threshNat_le_dyadicNatApprox_iff {b : ℕ → ℕ → Bool} {m u s : ℕ} :
    threshNat m u * 2 ^ s ≤ dyadicNatApprox b s * 2 ^ (m + 1) ↔
      ((threshNat m u : ℚ) / (2 : ℚ) ^ (m + 1) : ℝ) ≤ (dyadicRatApprox b s : ℝ) := by
  rw [dyadicRatApprox_eq_dyadicNatApprox]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

/-- **Theorem 3.2 (left-c.e. criterion)**: For every left-c.e. binary sequence `X : ℕ → Bool`,
the corresponding set `seqToSet X` is cototal (`seqToSet X ≤_e (seqToSet X)ᶜ`). -/
theorem isCototal_of_isLeftCESeq {X : ℕ → Bool} (hX : IsLeftCESeq X) : IsCototal (seqToSet X) := by
  have hth_real : ∀ m u : ℕ, ((threshNat m u : ℚ) / (2 : ℚ) ^ (m + 1) : ℝ) =
      (∑ i ∈ Finset.range m, if u.testBit i then 0 else (1 / 2 : ℝ) ^ (i + 1)) +
        (1 / 2 : ℝ) ^ (m + 1) := fun m u ↦ by
    have h := congrArg (Rat.cast (K := ℝ)) (threshNat_div_eq m u)
    push_cast at h
    simpa [apply_ite] using h
  by_cases hfin : (seqToSet X).Finite
  · let W : Set ℕ := {z : ℕ | z.unpair.1 ∈ seqToSet X ∧ z.unpair.2 = 0}
    have hWfin : W.Finite := by
      refine (hfin.image (fun n ↦ Nat.pair n 0)).subset fun z hz ↦ ?_
      exact ⟨z.unpair.1, hz.1, by dsimp only; rw [← hz.2, Nat.pair_unpair]⟩
    rw [isCototal_iff, enumerationReducible_def]
    refine ⟨W, REPred.finite hWfin, Set.ext fun x ↦ ?_⟩
    rw [mem_enumOp]
    simp only [W, Set.mem_ofPred_eq, Nat.unpair_pair]
    exact ⟨fun ⟨u, huW, _⟩ ↦ huW.1, fun hx ↦ ⟨0, ⟨hx, rfl⟩, by simp⟩⟩
  · have hinf : (seqToSet X).Infinite := hfin
    obtain ⟨hnot_all1, b, hbcomp, _, hble, hbtend⟩ := isLeftCEIn_iff.mp (isLeftCESeq_iff.mp hX)
    have hdcomp : Computable (dyadicNatApprox b) := by
      have hd : ComputableIn {(∅ : Set ℕ).oracle} (dyadicNatApprox b) :=
        computableIn_dyadicNatApprox hbcomp
      rw [Set.oracle_empty] at hd
      exact hd.partrec_of_const
    let W : Set ℕ := {z : ℕ |
      (∀ i ∈ z.unpair.2.bitIndices, i < z.unpair.1) ∧
      ∃ s : ℕ, threshNat z.unpair.1 z.unpair.2 * 2 ^ s ≤
        dyadicNatApprox b s * 2 ^ (z.unpair.1 + 1)}
    have hltRel : PrimrecRel (fun (i z : ℕ) ↦ i < z.unpair.1) :=
      Primrec.nat_lt.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have hW1 : REPred (fun z : ℕ ↦ ∀ i ∈ z.unpair.2.bitIndices, i < z.unpair.1) :=
      (((PrimrecRel.forall_mem_list hltRel).comp
        (Primrec.nat_bitIndices.comp (Primrec.snd.comp Primrec.unpair))
        Primrec.id).computablePred.to_re).of_eq fun _ ↦ Iff.rfl
    have hW2_pred : ComputablePred (fun p : ℕ × ℕ ↦
        threshNat p.1.unpair.1 p.1.unpair.2 * 2 ^ p.2 ≤
          dyadicNatApprox b p.2 * 2 ^ (p.1.unpair.1 + 1)) := by
      have hm : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.1) :=
        (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst
      have hu : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.2) :=
        (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst
      have hl := Primrec.nat_mul.to_comp.comp (primrec₂_threshNat.to_comp.comp hm hu)
        (Primrec.nat_pow.to_comp.comp (Computable.const 2) Computable.snd)
      have hr := Primrec.nat_mul.to_comp.comp (hdcomp.comp Computable.snd)
        (Primrec.nat_pow.to_comp.comp (Computable.const 2) (Computable.succ.comp hm))
      exact (Primrec.nat_le.decide.to_comp.comp hl hr).computablePred.of_eq fun p ↦ by simp
    have hW : REPred (· ∈ W) := hW1.and (ComputablePred.rePred_exists hW2_pred)
    rw [isCototal_iff, enumerationReducible_def]
    refine ⟨W, hW, Set.ext fun m ↦ ?_⟩
    rw [mem_enumOp]
    simp only [W, Set.mem_ofPred_eq, Nat.unpair_pair]
    constructor
    · rintro ⟨u, ⟨hbound, s, hs⟩, hsub⟩
      by_contra hm
      have hXm : X m = false := notMem_seqToSet.mp hm
      have hsum_le : (∑ i ∈ Finset.range m, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0) ≤
          ∑ i ∈ Finset.range m, if u.testBit i then 0 else (1 / 2 : ℝ) ^ (i + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        cases hbit : u.testBit i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · positivity
        · have hi_mem : i ∈ (Finset.equivBitIndices u : Set ℕ) :=
            mem_equivBitIndices_iff_mem_bitIndices.mpr (Nat.mem_bitIndices.mpr hbit)
          have hXi : X i = false := notMem_seqToSet.mp (hsub hi_mem)
          simp [hXi]
      have htail : (∑' j : ℕ, if X (j + (m + 1)) then (1 / 2 : ℝ) ^ (j + (m + 1) + 1) else 0) <
          (1 / 2 : ℝ) ^ (m + 1) :=
        cantorRealVal_tail_lt (hnot_all1 (m + 1))
      have hreal_lt : cantorRealVal X < ((threshNat m u : ℚ) / (2 : ℚ) ^ (m + 1) : ℝ) := by
        rw [cantorRealVal_eq_sum_add_tail X (m + 1), Finset.sum_range_succ, hXm, hth_real m u]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        linarith
      have hrat_le : ((threshNat m u : ℚ) / (2 : ℚ) ^ (m + 1) : ℝ) ≤ cantorRealVal X :=
        (threshNat_le_dyadicNatApprox_iff.mp hs).trans (hble s)
      exact not_lt_of_ge hrat_le hreal_lt
    · intro hm
      have hXm : X m = true := hm
      let F : Finset ℕ := (Finset.range m).filter fun i ↦ X i = false
      let u : ℕ := Finset.equivBitIndices.symm F
      have hu_coe : (Finset.equivBitIndices u : Set ℕ) = (F : Set ℕ) := by
        simp [u]
      have hsub : (Finset.equivBitIndices u : Set ℕ) ⊆ (seqToSet X)ᶜ := by
        intro i hi
        rw [hu_coe, Finset.mem_coe, Finset.mem_filter] at hi
        exact notMem_seqToSet.mpr hi.2
      have hbound : ∀ i ∈ u.bitIndices, i < m := by
        intro i hi
        have hiF : i ∈ F := by
          rw [← Finset.mem_coe, ← hu_coe]
          exact mem_equivBitIndices_iff_mem_bitIndices.mpr hi
        exact Finset.mem_range.mp (Finset.mem_filter.mp hiF).1
      have hsum_eq : (∑ i ∈ Finset.range m, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0) =
          ∑ i ∈ Finset.range m, if u.testBit i then 0 else (1 / 2 : ℝ) ^ (i + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ∈ Finset.range m := hi
        by_cases hXi : X i = true
        · have hiF : i ∉ F := by simp [F, hXi]
          have hbit : u.testBit i = false := by
            rw [Bool.eq_false_iff]
            intro hbt
            apply hiF
            rw [← Finset.mem_coe, ← hu_coe]
            exact mem_equivBitIndices_iff_mem_bitIndices.mpr (Nat.mem_bitIndices.mpr hbt)
          simp [hXi, hbit]
        · have hXif : X i = false := Bool.eq_false_iff.mpr hXi
          have hiF : i ∈ F := Finset.mem_filter.mpr ⟨him, hXif⟩
          have hbit : u.testBit i = true := by
            apply Nat.mem_bitIndices.mp
            rw [← mem_equivBitIndices_iff_mem_bitIndices, hu_coe]
            exact hiF
          simp [hXif, hbit]
      obtain ⟨j, hj_mem, hj_gt⟩ := hinf.exists_gt m
      have htail : 0 <
          (∑' j : ℕ, if X (j + (m + 1)) then (1 / 2 : ℝ) ^ (j + (m + 1) + 1) else 0) :=
        cantorRealVal_tail_pos ⟨j, hj_gt, hj_mem⟩
      have hlt_real : ((threshNat m u : ℚ) / (2 : ℚ) ^ (m + 1) : ℝ) < cantorRealVal X := by
        rw [cantorRealVal_eq_sum_add_tail X (m + 1), Finset.sum_range_succ, hXm, hsum_eq,
          hth_real m u]
        simp only [↓reduceIte]
        linarith
      obtain ⟨s, hs⟩ := (hbtend.eventually (lt_mem_nhds hlt_real)).exists
      exact ⟨u, ⟨hbound, s, threshNat_le_dyadicNatApprox_iff.mpr hs.le⟩, hsub⟩

/-- **Theorem 3.2 (Martin-Löf form)**: There exists a Martin-Löf random cototal set `A : Set ℕ`.
-/
theorem exists_isMartinLofRandom_and_isCototal :
    ∃ A : Set ℕ, IsMartinLofRandom (setToSeq A) ∧ IsCototal A := by
  obtain ⟨X, hml, hleft⟩ := exists_isMartinLofRandom_and_isLeftCESeq
  refine ⟨seqToSet X, ?_, isCototal_of_isLeftCESeq hleft⟩
  simpa using hml

/-- **Theorem 3.2 ($1$-random form)**: There exists a $1$-random cototal set `A : Set ℕ`. -/
theorem exists_isNRandom_one_and_isCototal :
    ∃ A : Set ℕ, IsNRandom 1 (setToSeq A) ∧ IsCototal A := by
  obtain ⟨A, hml, hcot⟩ := exists_isMartinLofRandom_and_isCototal
  exact ⟨A, isNRandom_one_iff_isMartinLofRandom.mpr hml, hcot⟩

end Theorem3_2

/-! ### Theorem 3.3: Weakly 3-random sets and cototal e-degrees (+ line 256 discrepancy) -/

section Theorem3_3

/-- The positive enumeration jump $K_A = \{x \mid x \in \Gamma_x(A)\}$ of a set `A : Set ℕ`. -/
@[expose] def enumJump (A : Set ℕ) : Set ℕ := {x : ℕ | x ∈ ceEnumOp x A}

/-- Definitional unfolding of `enumJump`. -/
theorem enumJump_def (A : Set ℕ) : enumJump A = {x : ℕ | x ∈ ceEnumOp x A} := rfl

/-- Membership characterization for `enumJump`. -/
@[simp, grind =]
theorem mem_enumJump {A : Set ℕ} {x : ℕ} : x ∈ enumJump A ↔ x ∈ ceEnumOp x A := Iff.rfl

/-- `enumJump` is monotone with respect to subset inclusion. -/
theorem enumJump_mono {A B : Set ℕ} (hAB : A ⊆ B) : enumJump A ⊆ enumJump B :=
  fun _ hx ↦ by
    rw [mem_enumJump, ceEnumOp_apply] at hx ⊢
    exact enumOp_mono Set.Subset.rfl hAB hx

/-- Every set enumeration reducible to `A` is one-one reducible to `enumJump A`. -/
theorem enumerationReducible_enumJump {B A : Set ℕ} (hBA : EnumerationReducible B A) :
    OneOneReducible (· ∈ B) (· ∈ enumJump A) := by
  rw [enumerationReducible_def] at hBA
  obtain ⟨W, hW, hWA⟩ := hBA
  let S : Set ℕ := {p : ℕ | Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ W}
  have hP : REPred (· ∈ S) :=
    (REPred.preimage
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp
      hW).of_eq fun _ ↦ Iff.rfl
  obtain ⟨c, hc⟩ := Code.rePred_iff_exists_domSet.mp hP
  let g : ℕ → ℕ := fun n ↦ encode (c.curry n)
  have hg : Computable g :=
    Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  have hinj : Function.Injective g :=
    encode_injective.comp (Code.curry_injective c)
  refine ⟨g, hg, hinj, fun n ↦ ?_⟩
  dsimp only
  rw [← hWA, mem_enumOp, mem_enumJump, mem_ceEnumOp]
  refine exists_congr fun u ↦ and_congr_left fun _ ↦ ?_
  rw [mem_ceSet, ofNat_encode, Code.eval_curry]
  have hdom : Nat.pair n (Nat.pair (g n) u) ∈ c.domSet (α := ℕ) ↔ Nat.pair n u ∈ W := by
    rw [hc]
    simp [S]
  simpa [Code.mem_domSet] using hdom.symm

/-- Every set of cototal enumeration degree is enumeration reducible to `(enumJump A)ᶜ`. -/
theorem enumerationReducible_compl_enumJump_of_hasCototalEDegree {A : Set ℕ}
    (hA : HasCototalEDegree A) : EnumerationReducible A (enumJump A)ᶜ := by
  obtain ⟨B, hAB, hB⟩ := hasCototalEDegree_iff.mp hA
  rw [isCototal_iff] at hB
  obtain ⟨hAB1, hBA⟩ := enumerationEquiv_iff.mp hAB
  have hBc : EnumerationReducible Bᶜ (enumJump A)ᶜ :=
    (enumerationReducible_enumJump hBA).compl.enumerationReducible
  exact hAB1.trans (hB.trans hBc)

private lemma mem_enumJump_iff_bounded {X : ℕ → Bool} {x : ℕ} :
    x ∈ enumJump (seqToSet X) ↔
      ∃ m : ℕ, ∃ u ∈ List.range (prefixWord X m).length,
        Nat.pair x u ∈ (ofNat Code x).domStage (prefixWord X m).length ∧
          ∀ k ∈ u.bitIndices, k < (prefixWord X m).length ∧ (prefixWord X m)[k]? = some true := by
  rw [mem_enumJump, mem_ceEnumOp]
  constructor
  · rintro ⟨u, huW, huX⟩
    obtain ⟨t, ht⟩ := (ofNat Code x).exists_mem_domStage_iff.mpr (mem_ceSet.mp huW)
    have hpair_lt : Nat.pair x u < t :=
      Finset.mem_range.mp ((ofNat Code x).domStage_subset_range t ht)
    have hu_lt : u < t := lt_of_le_of_lt (Nat.right_le_pair x u) hpair_lt
    refine ⟨t, u, List.mem_range.mpr (by simpa using hu_lt), by simpa using ht, fun k hk ↦ ?_⟩
    exact prefixWord_getElem?_eq_some_iff.mpr
      ⟨(lt_of_mem_bitIndices hk).trans hu_lt,
        mem_seqToSet.mp (huX (mem_equivBitIndices_iff_mem_bitIndices.mpr hk))⟩
  · rintro ⟨m, u, _, hu_dom, hbits⟩
    refine ⟨u, mem_ceSet.mpr ((ofNat Code x).exists_mem_domStage_iff.mp ⟨_, hu_dom⟩),
      fun k hk ↦ ?_⟩
    have hk' := hbits k (mem_equivBitIndices_iff_mem_bitIndices.mp hk)
    exact mem_seqToSet.mpr (prefixWord_getElem?_eq_some_iff.mp hk').2

private lemma primrecRel_jumpWitness :
    PrimrecRel (fun (x : ℕ) (σ : List Bool) ↦
      ∃ u ∈ List.range σ.length,
        Nat.pair x u ∈ (ofNat Code x).domStage σ.length ∧
          ∀ k ∈ u.bitIndices, k < σ.length ∧ σ[k]? = some true) := by
  have hdom : PrimrecRel (fun (u : ℕ) (p : ℕ × List Bool) ↦
      Nat.pair p.1 u ∈ (ofNat Code p.1).domStage p.2.length) :=
    Code.primrecRel_mem_domStage_ofNat.comp
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
  have hbitRel : PrimrecRel (fun (k : ℕ) (q : ℕ × (ℕ × List Bool)) ↦
      k < q.2.2.length ∧ q.2.2[k]? = some true) :=
    (Primrec.nat_lt.comp Primrec.fst
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).and
      (Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
        (Primrec.const (some true)))
  have hbits : PrimrecRel (fun (u : ℕ) (p : ℕ × List Bool) ↦
      ∀ k ∈ u.bitIndices, k < p.2.length ∧ p.2[k]? = some true) :=
    ((PrimrecRel.forall_mem_list hbitRel).comp
      (Primrec.nat_bitIndices.comp Primrec.fst) Primrec.id).of_eq fun _ ↦ Iff.rfl
  have hcomb : PrimrecRel (fun (u : ℕ) (p : ℕ × List Bool) ↦
      Nat.pair p.1 u ∈ (ofNat Code p.1).domStage p.2.length ∧
        ∀ k ∈ u.bitIndices, k < p.2.length ∧ p.2[k]? = some true) :=
    hdom.and hbits
  exact ((PrimrecRel.exists_mem_list hcomb).comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id).of_eq
    fun _ ↦ Iff.rfl

private def cototalDegFwdPred (e : ℕ) (q : (ℕ × ℕ) × List Bool) : Prop :=
  let n := q.1.1
  let b := q.1.2
  if b = 0 then
    n < q.2.length ∧ q.2[n]? = some true
  else
    let y := (b - 1).unpair.1
    let s := (b - 1).unpair.2
    Nat.pair n y ∉ (ofNat Code e).domStage s ∨
      ∃ x ∈ y.bitIndices, ∃ u ∈ List.range q.2.length,
        Nat.pair x u ∈ (ofNat Code x).domStage q.2.length ∧
          ∀ k ∈ u.bitIndices, k < q.2.length ∧ q.2[k]? = some true

private lemma primrecPred_cototalDegFwdPred (e : ℕ) :
    PrimrecPred (cototalDegFwdPred e) := by
  have hn : Primrec (fun q : (ℕ × ℕ) × List Bool ↦ q.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun q : (ℕ × ℕ) × List Bool ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have hy : Primrec (fun q : (ℕ × ℕ) × List Bool ↦ (q.1.2 - 1).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_sub.comp hb (Primrec.const 1)))
  have hs : Primrec (fun q : (ℕ × ℕ) × List Bool ↦ (q.1.2 - 1).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_sub.comp hb (Primrec.const 1)))
  have hthen : PrimrecPred (fun q : (ℕ × ℕ) × List Bool ↦
      q.1.1 < q.2.length ∧ q.2[q.1.1]? = some true) :=
    (Primrec.nat_lt.comp hn (Primrec.list_length.comp Primrec.snd)).and
      (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd hn) (Primrec.const (some true)))
  have hdom : PrimrecPred (fun q : (ℕ × ℕ) × List Bool ↦
      Nat.pair q.1.1 (q.1.2 - 1).unpair.1 ∈ (ofNat Code e).domStage (q.1.2 - 1).unpair.2) :=
    Code.primrecRel_mem_domStage.comp ((Primrec.const (ofNat Code e)).pair hs)
      (Primrec₂.natPair.comp hn hy)
  have hrel : PrimrecRel (fun (x : ℕ) (q : (ℕ × ℕ) × List Bool) ↦
      ∃ u ∈ List.range q.2.length,
        Nat.pair x u ∈ (ofNat Code x).domStage q.2.length ∧
          ∀ k ∈ u.bitIndices, k < q.2.length ∧ q.2[k]? = some true) :=
    primrecRel_jumpWitness.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hex : PrimrecPred (fun q : (ℕ × ℕ) × List Bool ↦
      ∃ x ∈ (q.1.2 - 1).unpair.1.bitIndices,
        ∃ u ∈ List.range q.2.length,
          Nat.pair x u ∈ (ofNat Code x).domStage q.2.length ∧
            ∀ k ∈ u.bitIndices, k < q.2.length ∧ q.2[k]? = some true) :=
    ((PrimrecRel.exists_mem_list hrel).comp
      (Primrec.nat_bitIndices.comp hy) Primrec.id).of_eq fun _ ↦ Iff.rfl
  have hzero : PrimrecPred (fun q : (ℕ × ℕ) × List Bool ↦ q.1.2 = 0) :=
    Primrec.eq.comp hb (Primrec.const 0)
  have helse := hdom.not.or hex
  exact ((hzero.and hthen).or (hzero.not.and helse)).of_eq fun q ↦ by
    dsimp only [cototalDegFwdPred]
    by_cases hb0 : q.1.2 = 0 <;> simp [hb0]

private def cototalDegBwdPred (e : ℕ) (p : ℕ × List Bool) : Prop :=
  let n := p.1.unpair.1
  let y := p.1.unpair.2.unpair.1
  let s := p.1.unpair.2.unpair.2
  Nat.pair n y ∈ (ofNat Code e).domStage s →
    (n < p.2.length ∧ p.2[n]? = some true) ∨
      ∃ x ∈ y.bitIndices, ∃ u ∈ List.range p.2.length,
        Nat.pair x u ∈ (ofNat Code x).domStage p.2.length ∧
          ∀ k ∈ u.bitIndices, k < p.2.length ∧ p.2[k]? = some true

private lemma primrecPred_cototalDegBwdPred (e : ℕ) :
    PrimrecPred (cototalDegBwdPred e) := by
  have hn : Primrec (fun p : ℕ × List Bool ↦ p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hy : Primrec (fun p : ℕ × List Bool ↦ p.1.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hs : Primrec (fun p : ℕ × List Bool ↦ p.1.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hdom : PrimrecPred (fun p : ℕ × List Bool ↦
      Nat.pair p.1.unpair.1 p.1.unpair.2.unpair.1 ∈ (ofNat Code e).domStage
        p.1.unpair.2.unpair.2) :=
    Code.primrecRel_mem_domStage.comp ((Primrec.const (ofNat Code e)).pair hs)
      (Primrec₂.natPair.comp hn hy)
  have hnt : PrimrecPred (fun p : ℕ × List Bool ↦
      p.1.unpair.1 < p.2.length ∧ p.2[p.1.unpair.1]? = some true) :=
    (Primrec.nat_lt.comp hn (Primrec.list_length.comp Primrec.snd)).and
      (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd hn) (Primrec.const (some true)))
  have hrel : PrimrecRel (fun (x : ℕ) (p : ℕ × List Bool) ↦
      ∃ u ∈ List.range p.2.length,
        Nat.pair x u ∈ (ofNat Code x).domStage p.2.length ∧
          ∀ k ∈ u.bitIndices, k < p.2.length ∧ p.2[k]? = some true) :=
    primrecRel_jumpWitness.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hex : PrimrecPred (fun p : ℕ × List Bool ↦
      ∃ x ∈ p.1.unpair.2.unpair.1.bitIndices,
        ∃ u ∈ List.range p.2.length,
          Nat.pair x u ∈ (ofNat Code x).domStage p.2.length ∧
            ∀ k ∈ u.bitIndices, k < p.2.length ∧ p.2[k]? = some true) :=
    ((PrimrecRel.exists_mem_list hrel).comp
      (Primrec.nat_bitIndices.comp hy) Primrec.id).of_eq fun _ ↦ Iff.rfl
  exact (hdom.not.or (hnt.or hex)).of_eq fun _ ↦ imp_iff_not_or.symm

/-- **Theorem 3.3 (complexity step)**: For every enumeration index `e : ℕ`, the class
`{X : ℕ → Bool | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ}` is lightface $\Pi^0_3$. -/
theorem isLightfacePi0_three_setOf_seqToSet_eq_ceEnumOp_compl_enumJump (e : ℕ) :
    IsLightfacePi0 3 {X : ℕ → Bool | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ} := by
  let S₁ : Set (ℕ → Bool) :=
    {X | ∀ n : ℕ, ∃ b : ℕ, ∀ c : ℕ, ¬ cototalDegFwdPred e ((n, b), prefixWord X c)}
  let S₂ : Set (ℕ → Bool) :=
    {X | ∀ a : ℕ, ∃ m : ℕ, cototalDegBwdPred e (a, prefixWord X m)}
  have hS₁ : IsLightfacePi0 3 S₁ :=
    isLightfacePi0_three_of_rePred (primrecPred_cototalDegFwdPred e).computablePred.to_re
  have hS₂_pi2 : IsLightfacePi0 2 S₂ :=
    isLightfacePi0_two_of_rePred (primrecPred_cototalDegBwdPred e).computablePred.to_re
  have hS₂ : IsLightfacePi0 3 S₂ := IsUniformLightfacePi0.succ hS₂_pi2
  have hEq : {X : ℕ → Bool | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ} = S₁ ∩ S₂ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.ext_iff, mem_seqToSet, mem_ceEnumOp,
      Set.subset_compl_iff_disjoint_right, Set.mem_inter_iff, S₁, S₂]
    constructor
    · intro hX
      refine ⟨fun n ↦ ?_, fun a ↦ ?_⟩
      · cases hXn : X n
        · refine ⟨0, fun c hc ↦ ?_⟩
          simp only [cototalDegFwdPred, ↓reduceIte] at hc
          rw [(prefixWord_getElem?_eq_some_iff.mp hc).2] at hXn
          exact Bool.false_ne_true hXn.symm
        · obtain ⟨y, hy, hdisj⟩ := (hX n).mp hXn
          obtain ⟨s, hs⟩ := (ofNat Code e).exists_mem_domStage_iff.mpr (mem_ceSet.mp hy)
          refine ⟨Nat.pair y s + 1, fun c hc ↦ ?_⟩
          simp only [cototalDegFwdPred, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.unpair_pair] at hc
          rcases hc with hnot | ⟨x, hx, u, hu, hdom, hbits⟩
          · exact hnot hs
          · have hxJ : x ∈ enumJump (seqToSet X) :=
              mem_enumJump_iff_bounded.mpr ⟨c, u, hu, hdom, hbits⟩
            exact Set.disjoint_left.mp hdisj
              (mem_equivBitIndices_iff_mem_bitIndices.mpr hx) hxJ
      · let n := a.unpair.1
        let y := a.unpair.2.unpair.1
        let s := a.unpair.2.unpair.2
        by_cases hs : Nat.pair n y ∈ (ofNat Code e).domStage s
        · cases hXn : X n
          · have hce : Nat.pair n y ∈ ceSet e :=
              mem_ceSet.mpr ((ofNat Code e).exists_mem_domStage_iff.mp ⟨s, hs⟩)
            have hnotDisj : ¬ Disjoint (Finset.equivBitIndices y : Set ℕ)
                (enumJump (seqToSet X)) := by
              intro hdisj
              have hXt := (hX n).mpr ⟨y, hce, hdisj⟩
              rw [hXn] at hXt
              exact Bool.false_ne_true hXt
            obtain ⟨x, hx, hxJ⟩ := Set.not_disjoint_iff.mp hnotDisj
            obtain ⟨m, u, hu, hdom, hbits⟩ := mem_enumJump_iff_bounded.mp hxJ
            refine ⟨m, fun _ ↦ Or.inr ⟨x, mem_equivBitIndices_iff_mem_bitIndices.mp hx,
              u, hu, hdom, hbits⟩⟩
          · refine ⟨n + 1, fun _ ↦ Or.inl ?_⟩
            exact prefixWord_getElem?_eq_some_iff.mpr ⟨Nat.lt_succ_self n, hXn⟩
        · exact ⟨0, fun hs' ↦ absurd hs' hs⟩
    · rintro ⟨h1, h2⟩ n
      constructor
      · intro hXn
        obtain ⟨b, hb⟩ := h1 n
        rcases eq_or_ne b 0 with rfl | hb0
        · have hc := hb (n + 1)
          simp only [cototalDegFwdPred, ↓reduceIte] at hc
          exact False.elim (hc (prefixWord_getElem?_eq_some_iff.mpr ⟨Nat.lt_succ_self n, hXn⟩))
        · let y := (b - 1).unpair.1
          let s := (b - 1).unpair.2
          have hc0 := hb 0
          simp only [cototalDegFwdPred, hb0, ↓reduceIte, prefixWord_zero, List.length_nil,
            List.range_zero, List.not_mem_nil, false_and, and_false, exists_false, or_false,
            not_not] at hc0
          refine ⟨y, mem_ceSet.mpr ((ofNat Code e).exists_mem_domStage_iff.mp ⟨s, hc0⟩), ?_⟩
          rw [Set.disjoint_left]
          intro x hx hxJ
          obtain ⟨c, u, hu, hdom, hbits⟩ := mem_enumJump_iff_bounded.mp hxJ
          have hc := hb c
          simp only [cototalDegFwdPred, hb0, ↓reduceIte] at hc
          exact hc (Or.inr ⟨x, mem_equivBitIndices_iff_mem_bitIndices.mp hx, u, hu, hdom, hbits⟩)
      · rintro ⟨y, hy, hdisj⟩
        obtain ⟨s, hs⟩ := (ofNat Code e).exists_mem_domStage_iff.mpr (mem_ceSet.mp hy)
        obtain ⟨m, hm⟩ := h2 (Nat.pair n (Nat.pair y s))
        simp only [cototalDegBwdPred, Nat.unpair_pair] at hm
        rcases hm hs with hnt | ⟨x, hx, u, hu, hdom, hbits⟩
        · exact (prefixWord_getElem?_eq_some_iff.mp hnt).2
        · have hxJ : x ∈ enumJump (seqToSet X) :=
            mem_enumJump_iff_bounded.mpr ⟨m, u, hu, hdom, hbits⟩
          exact False.elim (Set.disjoint_left.mp hdisj
            (mem_equivBitIndices_iff_mem_bitIndices.mpr hx) hxJ)
  rw [hEq]
  exact hS₁.inter hS₂

/-- Each class `{X | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ}` has fair-coin measure `0`
via $\Psi_e$-autoreducibility (`fairCoinMeasure_eq_zero_of_measurableSet_isPsiAutoreducible`). -/
theorem fairCoinMeasure_setOf_seqToSet_eq_ceEnumOp_compl_enumJump (e : ℕ) :
    fairCoinMeasure {X : ℕ → Bool | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ} = 0 := by
  classical
  let Ψ : ℕ → (ℕ → Bool) → Bool := fun n Z ↦ decide (n ∈ ceEnumOp e (enumJump (seqToSet Z))ᶜ)
  refine fairCoinMeasure_eq_zero_of_measurableSet_isPsiAutoreducible Ψ
    (isLightfacePi0_three_setOf_seqToSet_eq_ceEnumOp_compl_enumJump e).measurableSet ?_
  intro X hX n
  have hX' : seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ := hX
  dsimp only [Ψ]
  rw [seqToSet_clearBit]
  by_cases hn : n ∈ seqToSet X
  · have hxt : X n = true := hn
    have hsub : (enumJump (seqToSet X))ᶜ ⊆ (enumJump (seqToSet X \ {n}))ᶜ :=
      Set.compl_subset_compl.mpr (enumJump_mono Set.sdiff_subset)
    have hnW0 : n ∈ enumOp (ceSet e) (enumJump (seqToSet X))ᶜ := by
      rw [← ceEnumOp_apply, ← hX']
      exact hn
    have hnW : n ∈ ceEnumOp e (enumJump (seqToSet X \ {n}))ᶜ := by
      rw [ceEnumOp_apply]
      exact enumOp_mono Set.Subset.rfl hsub hnW0
    simp [hxt, hnW]
  · have hxf : X n = false := notMem_seqToSet.mp hn
    have hdiff : seqToSet X \ {n} = seqToSet X := Set.sdiff_singleton_eq_self hn
    have hnW : n ∉ ceEnumOp e (enumJump (seqToSet X \ {n}))ᶜ := by
      rw [hdiff, ← hX']
      exact hn
    rw [hxf, eq_comm, decide_eq_false_iff_not]
    exact hnW

/-- **Theorem 3.3**: No weakly $3$-random sequence in Cantor space has cototal enumeration degree.
-/
theorem not_hasCototalEDegree_of_isWeaklyNRandom_three {X : ℕ → Bool}
    (hX : IsWeaklyNRandom 3 X) : ¬ HasCototalEDegree (seqToSet X) := by
  intro hcot
  obtain ⟨e, he⟩ := enumerationReducible_iff_exists_ceEnumOp.mp
    (enumerationReducible_compl_enumJump_of_hasCototalEDegree hcot)
  exact hX {Y | seqToSet Y = ceEnumOp e (enumJump (seqToSet Y))ᶜ}
    (isLightfacePi0_three_setOf_seqToSet_eq_ceEnumOp_compl_enumJump e)
    (fairCoinMeasure_setOf_seqToSet_eq_ceEnumOp_compl_enumJump e) he.symm

/-- **Theorem 3.3 (set form)**: If `setToSeq A` is weakly $3$-random, then `A` does not have
cototal enumeration degree. -/
theorem not_hasCototalEDegree_setToSeq_of_isWeaklyNRandom_three {A : Set ℕ}
    (hA : IsWeaklyNRandom 3 (setToSeq A)) : ¬ HasCototalEDegree A := by
  simpa using not_hasCototalEDegree_of_isWeaklyNRandom_three hA

/-- Corollary of Theorem 3.3: no $3$-random sequence in Cantor space has cototal enumeration
degree. -/
theorem not_hasCototalEDegree_of_isNRandom_three {X : ℕ → Bool} (hX : IsNRandom 3 X) :
    ¬ HasCototalEDegree (seqToSet X) :=
  not_hasCototalEDegree_of_isWeaklyNRandom_three hX.isWeaklyNRandom

/-- **Source display discrepancy counterexample (`main.tex` line 256)**: Writing
`(∃ y) (⟨n, y⟩ ∈ Γ_e → D_y ∩ K_A = ∅)` with `→` instead of `∧` yields `Set.univ` (measure `1`)
when `Γ_e = ∅`, whereas `{X | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ}` is
`{fun _ ↦ false}` (measure `0`). -/
theorem line256_implication_counterexample :
    ∃ e : ℕ,
      {X : ℕ → Bool | ∀ n : ℕ,
        (n ∈ seqToSet X →
          ∃ y : ℕ, Nat.pair n y ∈ ceSet e →
            Disjoint (Finset.equivBitIndices y : Set ℕ) (enumJump (seqToSet X))) ∧
        (n ∉ seqToSet X →
          ∀ y : ℕ, Nat.pair n y ∈ ceSet e →
            ¬ Disjoint (Finset.equivBitIndices y : Set ℕ) (enumJump (seqToSet X)))} = Set.univ ∧
      {X : ℕ → Bool | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ} = {fun _ ↦ false} := by
  obtain ⟨e, he⟩ := rePred_iff_exists_ceSet_eq.mp (REPred.empty (α := ℕ))
  refine ⟨e, ?_, ?_⟩
  · ext X
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro n
    exact ⟨fun _ ↦ ⟨0, fun h ↦ absurd (he ▸ h) (Set.notMem_empty _)⟩,
      fun _ y h ↦ absurd (he ▸ h) (Set.notMem_empty _)⟩
  · ext X
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ceEnumOp_def, he, enumOp_empty_left]
    constructor
    · intro h
      ext n
      by_contra hne
      have ht : X n = true := by cases hXn : X n <;> simp_all
      have hn : n ∈ seqToSet X := mem_seqToSet.mpr ht
      rw [h] at hn
      exact hn
    · rintro rfl
      ext n
      simp

/-- **Repaired display for `main.tex` line 256**: Replacing `→` with `∧` in the existential clause
recovers `{X | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ}` exactly. -/
theorem setOf_seqToSet_eq_ceEnumOp_compl_enumJump_eq (e : ℕ) :
    {X : ℕ → Bool | seqToSet X = ceEnumOp e (enumJump (seqToSet X))ᶜ} =
      {X : ℕ → Bool | ∀ n : ℕ,
        (n ∈ seqToSet X →
          ∃ y : ℕ, Nat.pair n y ∈ ceSet e ∧
            Disjoint (Finset.equivBitIndices y : Set ℕ) (enumJump (seqToSet X))) ∧
        (n ∉ seqToSet X →
          ∀ y : ℕ, Nat.pair n y ∈ ceSet e →
            ¬ Disjoint (Finset.equivBitIndices y : Set ℕ) (enumJump (seqToSet X)))} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.ext_iff, mem_ceEnumOp, Set.subset_compl_iff_disjoint_right]
  refine forall_congr' fun n ↦ ?_
  constructor
  · intro h
    exact ⟨fun hn ↦ h.mp hn, fun hn y hy hdisj ↦ hn (h.mpr ⟨y, hy, hdisj⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨y, hy, hdisj⟩ ↦ by_contra fun hn ↦ h2 hn y hy hdisj⟩

end Theorem3_3

/-! ### Theorem 3.4: Existence of a 2-random set of cototal enumeration degree -/

section Theorem3_4

/-- **Andrews--Cai--Diamondstone--Jockusch--Lempp / McCarthy theorem**: Every $\Sigma^0_2$ set
`L : Set ℕ` has cototal enumeration degree (`HasCototalEDegree L`). -/
theorem sigma_two_hasCototalEDegree {L : Set ℕ} (hL : IsSigma ∅ 2 (· ∈ L)) :
    HasCototalEDegree L := by
  obtain ⟨q, hq_pi, hq_iff⟩ := isSigma_succ_iff.mp hL
  obtain ⟨r, hr_sig, hr_iff⟩ := isPi_succ_iff.mp hq_pi
  obtain ⟨b, hb_comp, hb_iff⟩ := isSigma_zero_iff.mp hr_sig
  rw [Set.oracle_empty] at hb_comp
  have hb : Computable b := hb_comp.partrec_of_const
  let W₀ : Set ℕ := {p : ℕ | ∃ t : ℕ, b ((p.unpair.1, p.unpair.2), t) = false}
  have hW₀ : REPred (· ∈ W₀) := by
    refine ComputablePred.rePred_exists ?_
    have hpred : Computable (fun r : ℕ × ℕ ↦ b ((r.1.unpair.1, r.1.unpair.2), r.2)) :=
      hb.comp
        ((((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.fst).pair
          ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.fst)).pair
          Computable.snd)
    exact (Primrec.eq.decide.to_comp.comp hpred (Computable.const false)).computablePred.of_eq
      fun _ ↦ by simp
  have hL_iff : ∀ x : ℕ, x ∈ L ↔ ∃ y : ℕ, Nat.pair x y ∉ W₀ := fun x ↦ by
    rw [hq_iff x]
    refine exists_congr fun y ↦ ?_
    rw [hr_iff (x, y)]
    simp only [W₀, Set.mem_ofPred_eq, Nat.unpair_pair, not_exists]
    refine forall_congr' fun t ↦ ?_
    rw [← hb_iff ((x, y), t)]
    cases b ((x, y), t) <;> simp
  let M : Set ℕ := L.turingJoin W₀
  refine hasCototalEDegree_iff.mpr ⟨M, enumerationEquiv_iff.mpr
    ⟨enumerationReducible_turingJoin_left L W₀, ?_⟩, isCototal_iff.mpr ?_⟩
  · exact turingJoin_enumerationReducible (EnumerationReducible.refl L)
      (rePred_iff_forall_enumerationReducible.mp hW₀ L)
  · let W_L : Set ℕ := {z : ℕ | ∃ y : ℕ, z.unpair.2 = 2 ^ (2 * Nat.pair z.unpair.1 y + 1)}
    have hWL : REPred (· ∈ W_L) := by
      have hrel : PrimrecRel (fun z y : ℕ ↦ z.unpair.2 = 2 ^ (2 * Nat.pair z.unpair.1 y + 1)) :=
        Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.nat_pow.comp (Primrec.const 2)
            (Primrec.nat_double_succ.comp
              (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
                Primrec.snd)))
      exact (REPred.exists_primcodable hrel.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
    have hL_Mc : EnumerationReducible L Mᶜ := by
      rw [enumerationReducible_def]
      refine ⟨W_L, hWL, Set.ext fun x ↦ ?_⟩
      rw [mem_enumOp, hL_iff x]
      simp only [W_L, Set.mem_ofPred_eq, Nat.unpair_pair]
      constructor
      · rintro ⟨u, ⟨y, rfl⟩, hsub⟩
        refine ⟨y, fun hyW ↦ ?_⟩
        have hmem : 2 * Nat.pair x y + 1 ∈ (Finset.equivBitIndices
            (2 ^ (2 * Nat.pair x y + 1)) : Set ℕ) := by
          simp
        have hnotM : 2 * Nat.pair x y + 1 ∈ Mᶜ := hsub hmem
        exact hnotM ((Set.two_mul_add_one_mem_turingJoin (A := L) (B := W₀)).mpr hyW)
      · rintro ⟨y, hyW⟩
        refine ⟨2 ^ (2 * Nat.pair x y + 1), ⟨y, by simp⟩, fun w hw ↦ ?_⟩
        have hw_eq : w = 2 * Nat.pair x y + 1 := by simpa using hw
        subst hw_eq
        simpa [M] using hyW
    exact turingJoin_enumerationReducible hL_Mc (rePred_iff_forall_enumerationReducible.mp hW₀ Mᶜ)

private def qRatVal (e : ℕ) : ℚ := (e.unpair.1 : ℚ) * (1 / 2 : ℚ) ^ e.unpair.2

private def finsetDyadicNat (u : ℕ) : ℕ :=
  (u.bitIndices.map fun i ↦ 2 ^ (u - (i + 1))).foldr (· + ·) 0

private lemma primrec_finsetDyadicNat : Primrec finsetDyadicNat := by
  have hmap : Primrec (fun u : ℕ ↦ u.bitIndices.map fun i ↦ 2 ^ (u - (i + 1))) :=
    Primrec.list_map Primrec.nat_bitIndices
      (Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.nat_sub.comp Primrec.fst (Primrec.succ.comp Primrec.snd))).to₂
  exact (Primrec.list_foldr hmap (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ ↦ rfl

private lemma finsetDyadicNat_div_eq (u : ℕ) :
    (finsetDyadicNat u : ℚ) / (2 : ℚ) ^ u =
      ∑ i ∈ Finset.equivBitIndices u, (1 / 2 : ℚ) ^ (i + 1) := by
  have hsum : finsetDyadicNat u = ∑ i ∈ Finset.equivBitIndices u, 2 ^ (u - (i + 1)) := by
    rw [finsetDyadicNat, ← List.sum_eq_foldr, Finset.equivBitIndices_apply,
      List.sum_toFinset _ u.bitIndices_nodup]
  rw [hsum, div_eq_iff (pow_ne_zero u (by norm_num))]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiu : i + 1 ≤ u := lt_of_mem_bitIndices (mem_equivBitIndices_iff_mem_bitIndices.mp hi)
  have hpow : (2 : ℚ) ^ u = (2 : ℚ) ^ (u - (i + 1)) * (2 : ℚ) ^ (i + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hiu]
  rw [hpow, one_div, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]

private def wordNat (σ : List Bool) : ℕ :=
  ∑ i ∈ Finset.range σ.length, if σ[i]?.getD false then 2 ^ (σ.length - 1 - i) else 0

private lemma primrec_wordNat : Primrec wordNat := by
  let step : List Bool → ℕ × ℕ → ℕ :=
    fun σ p ↦ p.2 + cond (σ[p.1]?.getD false) (2 ^ (σ.length - 1 - p.1)) 0
  have hstep : Primrec₂ step :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.cond
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
          (Primrec.const false))
        (Primrec.nat_pow.comp (Primrec.const 2)
          (Primrec.nat_sub.comp
            (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1))
            (Primrec.fst.comp Primrec.snd)))
        (Primrec.const 0))
  have hrec := Primrec.nat_rec' Primrec.list_length (Primrec.const 0) hstep
  refine hrec.of_eq fun σ ↦ ?_
  have haux : ∀ k : ℕ, Nat.rec 0 (fun n acc ↦ step σ (n, acc)) k =
      ∑ i ∈ Finset.range k, if σ[i]?.getD false then 2 ^ (σ.length - 1 - i) else 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ, ih, step]
      cases σ[k]?.getD false <;> simp
  exact haux σ.length

private lemma wordNat_inj_of_length_eq {σ τ : List Bool} (hlen : σ.length = τ.length)
    (hwn : wordNat σ = wordNat τ) : σ = τ := by
  rcases Nat.eq_zero_or_pos σ.length with h0 | hpos
  · exact (List.eq_nil_of_length_eq_zero h0).trans
      (List.eq_nil_of_length_eq_zero (hlen.symm.trans h0)).symm
  · have hrew : ∀ w : List Bool, w.length = σ.length →
        wordNat w = ∑ j ∈ (Finset.range σ.length).filter (fun j ↦ w[σ.length - 1 - j]?.getD false),
          2 ^ j := fun w hw ↦ by
      rw [wordNat, hw, Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ σ.length - 1 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have h1 := Finset.mem_range.mp hi₁
          have h2 := Finset.mem_range.mp hi₂
          omega)
        (fun j hj ↦ ⟨σ.length - 1 - j, Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
        (fun i hi ↦ by
          have := Finset.mem_range.mp hi
          rw [show σ.length - 1 - (σ.length - 1 - i) = i by omega])
    rw [hrew σ rfl, hrew τ hlen.symm] at hwn
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    let j := σ.length - 1 - i
    have htest := congrArg (fun n ↦ n.testBit j) hwn
    simp only [Nat.testBit_sum_two_pow, Finset.mem_filter, Finset.mem_range,
      show j < σ.length by omega, true_and,
      show σ.length - 1 - j = i by omega, decide_eq_decide] at htest
    have hsi : σ[i]?.getD false = σ[i] := by rw [List.getElem?_eq_getElem hi₁, Option.getD_some]
    have hti : τ[i]?.getD false = τ[i] := by rw [List.getElem?_eq_getElem hi₂, Option.getD_some]
    rw [← hsi, ← hti]
    exact Bool.eq_iff_iff.mpr htest

private lemma wordNat_prefixWord_div_eq (X : ℕ → Bool) (n : ℕ) :
    (wordNat (prefixWord X n) : ℝ) / (2 : ℝ) ^ n =
      ∑ i ∈ Finset.range n, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0 := by
  rw [wordNat, length_prefixWord, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem (by simpa using hin), getElem_prefixWord, Option.getD_some]
  cases X i
  · simp
  · simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - i) * (2 : ℝ) ^ (i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    field_simp

private lemma not_eventually_false_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) (k : ℕ) : ∃ m ≥ k, X m = true := by
  by_contra hnot
  push Not at hnot
  have h0 : ∀ m ≥ k, X m = false := fun m hm ↦ Bool.eq_false_iff.mpr (hnot m hm)
  let l : List Bool := (List.range k).map X
  have hXeq : X = fun m ↦ l[m]?.getD false := by
    ext m
    by_cases hm : m < k
    · simp [l, hm]
    · rw [List.getElem?_eq_none (by simp [l]; omega), Option.getD_none, h0 m (by omega)]
  exact not_isMartinLofRandom_of_computable (hXeq ▸ (Primrec.option_getD.to_comp.comp
    (Primrec.list_getElem?.to_comp.comp (Computable.const l) Computable.id)
    (Computable.const false))) hX

private lemma enumerationReducible_compl_turingJoin_left (A B : Set ℕ) :
    EnumerationReducible Aᶜ (A.turingJoin B)ᶜ :=
  ManyOneReducible.enumerationReducible
    ⟨(2 * ·), Primrec.nat_double.to_comp, fun x ↦ by simp⟩

private lemma enumerationReducible_compl_turingJoin_right (A B : Set ℕ) :
    EnumerationReducible Bᶜ (A.turingJoin B)ᶜ :=
  ManyOneReducible.enumerationReducible
    ⟨(2 * · + 1), Primrec.nat_double_succ.to_comp, fun x ↦ by simp⟩

/-- **Theorem 3.4**: There exists a $2$-random set `A : Set ℕ` of cototal
enumeration degree (`HasCototalEDegree A`). -/
theorem exists_isNRandom_two_and_hasCototalEDegree :
    ∃ A : Set ℕ, IsNRandom 2 (setToSeq A) ∧ HasCototalEDegree A := by
  obtain ⟨X, hX2, hXleft⟩ := exists_isNRandom_two_and_isLeftCEJumpSeq
  let A : Set ℕ := seqToSet X
  let L : Set ℕ := {e : ℕ | (qRatVal e : ℝ) < cantorRealVal X}
  have hXml : IsMartinLofRandom X := hX2.two_isMartinLofRandom
  have hnot_all1 := not_eventually_true_of_isMartinLofRandom hXml
  have hnot_all0 := not_eventually_false_of_isMartinLofRandom hXml
  have hLA : EnumerationReducible L A := by
    let W_LA : Set ℕ := {z : ℕ |
      z.unpair.1.unpair.1 * 2 ^ z.unpair.2 < finsetDyadicNat z.unpair.2 * 2 ^ z.unpair.1.unpair.2}
    have hW_LA : REPred (· ∈ W_LA) :=
      (Primrec.nat_lt.comp
        (Primrec.nat_mul.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
          (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.unpair)))
        (Primrec.nat_mul.comp (primrec_finsetDyadicNat.comp (Primrec.snd.comp Primrec.unpair))
          (Primrec.nat_pow.comp (Primrec.const 2)
            (Primrec.snd.comp (Primrec.unpair.comp
              (Primrec.fst.comp Primrec.unpair)))))).computablePred.to_re
    rw [enumerationReducible_def]
    refine ⟨W_LA, hW_LA, Set.ext fun e ↦ ?_⟩
    rw [mem_enumOp]
    constructor
    · rintro ⟨u, huW, huA⟩
      simp only [W_LA, Set.mem_ofPred_eq, Nat.unpair_pair] at huW
      have hq : qRatVal e < (finsetDyadicNat u : ℚ) / (2 : ℚ) ^ u := by
        rw [qRatVal, one_div, inv_pow, ← div_eq_mul_inv,
          div_lt_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast huW
      rw [finsetDyadicNat_div_eq u, ← Rat.cast_lt (K := ℝ)] at hq
      push_cast at hq
      have hle_sum : (∑ i ∈ Finset.equivBitIndices u, (1 / 2 : ℝ) ^ (i + 1)) ≤
          ∑ i ∈ Finset.range u, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0 := by
        calc (∑ i ∈ Finset.equivBitIndices u, (1 / 2 : ℝ) ^ (i + 1))
            = ∑ i ∈ Finset.equivBitIndices u, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hXi : X i = true := mem_seqToSet.mp (huA hi)
              simp [hXi]
          _ ≤ ∑ i ∈ Finset.range u, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
                (fun _ _ _ ↦ by split_ifs <;> positivity)
              exact Finset.mem_range.mpr
                (lt_of_mem_bitIndices (mem_equivBitIndices_iff_mem_bitIndices.mp hi))
      have hsum_le_val : (∑ i ∈ Finset.range u, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0) ≤
          cantorRealVal X := by
        rw [cantorRealVal_eq_sum_add_tail X u]
        exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
      exact hq.trans_le (hle_sum.trans hsum_le_val)
    · intro heL
      have htend := (summable_cantorTerms X).tendsto_sum_tsum_nat
      rw [← cantorRealVal_def] at htend
      obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds heL)).exists
      let F : Finset ℕ := (Finset.range N).filter fun i ↦ X i = true
      let u : ℕ := Finset.equivBitIndices.symm F
      have hu_coe : (Finset.equivBitIndices u : Set ℕ) = (F : Set ℕ) := by simp [u]
      have hsub : (Finset.equivBitIndices u : Set ℕ) ⊆ A := fun i hi ↦ by
        rw [hu_coe, Finset.mem_coe, Finset.mem_filter] at hi
        exact mem_seqToSet.mpr hi.2
      have hsumF : (∑ i ∈ Finset.equivBitIndices u, (1 / 2 : ℝ) ^ (i + 1)) =
          ∑ i ∈ Finset.range N, if X i then (1 / 2 : ℝ) ^ (i + 1) else 0 := by
        rw [show Finset.equivBitIndices u = F from by simp [u], ← Finset.sum_filter]
      have hlt_rat : qRatVal e < (finsetDyadicNat u : ℚ) / (2 : ℚ) ^ u := by
        rw [finsetDyadicNat_div_eq u, ← Rat.cast_lt (K := ℝ)]
        push_cast
        rwa [hsumF]
      rw [qRatVal, one_div, inv_pow, ← div_eq_mul_inv,
        div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_rat
      have hnat : e.unpair.1 * 2 ^ u < finsetDyadicNat u * 2 ^ e.unpair.2 := by
        exact_mod_cast hlt_rat
      exact ⟨u, by simpa [W_LA] using hnat, hsub⟩
  have hAL : EnumerationReducible A (L.turingJoin Lᶜ) := by
    let codePair : ℕ → List Bool → ℕ := fun k σ ↦
      Finset.equivBitIndices.symm
        [2 * Nat.pair (wordNat σ) (k + 1), 2 * Nat.pair (wordNat σ + 1) (k + 1) + 1].toFinset
    have hcodePair : Primrec₂ codePair :=
      Primrec.equivBitIndices_symm_toFinset.comp <|
        Primrec.list_cons.comp
          (Primrec.nat_double.comp (Primrec₂.natPair.comp (primrec_wordNat.comp Primrec.snd)
            (Primrec.succ.comp Primrec.fst)))
          (Primrec.list_cons.comp
            (Primrec.nat_double_succ.comp
              (Primrec₂.natPair.comp (Primrec.succ.comp (primrec_wordNat.comp Primrec.snd))
                (Primrec.succ.comp Primrec.fst)))
            (Primrec.const []))
    let R_AL : ℕ → List Bool → Prop := fun z σ ↦
      σ.length = z.unpair.1 + 1 ∧ σ[z.unpair.1]? = some true ∧ z.unpair.2 = codePair z.unpair.1 σ
    have hR_AL : PrimrecRel R_AL :=
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))).and
        ((Primrec.eq.comp
          (Primrec.list_getElem?.comp Primrec.snd
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
          (Primrec.const (some true))).and
          (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
            (hcodePair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd)))
    let W_AL : Set ℕ := {z : ℕ | ∃ σ : List Bool, R_AL z σ}
    have hW_AL : REPred (· ∈ W_AL) :=
      (REPred.exists_primcodable hR_AL.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
    have hbounds : ∀ (k : ℕ),
        (wordNat (prefixWord X (k + 1)) : ℝ) / (2 : ℝ) ^ (k + 1) < cantorRealVal X ∧
          cantorRealVal X < ((wordNat (prefixWord X (k + 1)) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) :=
      fun k ↦ by
        rw [wordNat_prefixWord_div_eq, Nat.cast_add, Nat.cast_one, add_div,
          wordNat_prefixWord_div_eq, cantorRealVal_eq_sum_add_tail X (k + 1)]
        refine ⟨lt_add_of_pos_right _ (cantorRealVal_tail_pos (hnot_all0 (k + 1))), ?_⟩
        have htail := cantorRealVal_tail_lt (hnot_all1 (k + 1))
        simp only [one_div, inv_pow] at htail ⊢
        exact add_lt_add_right htail _
    rw [enumerationReducible_def]
    refine ⟨W_AL, hW_AL, Set.ext fun k ↦ ?_⟩
    rw [mem_enumOp]
    simp only [W_AL, Set.mem_ofPred_eq, R_AL, Nat.unpair_pair]
    constructor
    · rintro ⟨u, ⟨σ, hlen, hget, rfl⟩, hsub⟩
      let e1 := Nat.pair (wordNat σ) (k + 1)
      let e2 := Nat.pair (wordNat σ + 1) (k + 1)
      have he1 : e1 ∈ L := by
        have hmem : 2 * e1 ∈ (Finset.equivBitIndices (codePair k σ) : Set ℕ) := by
          simp [codePair, e1]
        exact (Set.two_mul_mem_turingJoin (A := L) (B := Lᶜ)).mp (hsub hmem)
      have he2 : e2 ∉ L := by
        have hmem : 2 * e2 + 1 ∈ (Finset.equivBitIndices (codePair k σ) : Set ℕ) := by
          simp [codePair, e2]
        exact (Set.two_mul_add_one_mem_turingJoin (A := L) (B := Lᶜ)).mp (hsub hmem)
      have h1 : (wordNat σ : ℝ) / (2 : ℝ) ^ (k + 1) < cantorRealVal X := by
        rw [div_eq_mul_inv]
        simpa [L, qRatVal, e1, one_div, inv_pow] using he1
      have h2 : cantorRealVal X ≤ ((wordNat σ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
        have he2' : ¬ (qRatVal e2 : ℝ) < cantorRealVal X := he2
        have hle := not_lt.mp he2'
        rw [div_eq_mul_inv]
        simpa [L, qRatVal, e2, one_div, inv_pow] using hle
      obtain ⟨ht1, ht2⟩ := hbounds k
      have hwn1 : (wordNat σ : ℝ) < (wordNat (prefixWord X (k + 1)) + 1 : ℕ) := by
        have := h1.trans ht2
        rwa [div_lt_div_iff_of_pos_right (by positivity)] at this
      have hwn2 : (wordNat (prefixWord X (k + 1)) : ℝ) < ((wordNat σ + 1 : ℕ) : ℝ) := by
        have := ht1.trans_le h2
        rwa [div_lt_div_iff_of_pos_right (by positivity)] at this
      have hwn_eq : wordNat σ = wordNat (prefixWord X (k + 1)) := by
        have h1' : wordNat σ < wordNat (prefixWord X (k + 1)) + 1 := by exact_mod_cast hwn1
        have h2' : wordNat (prefixWord X (k + 1)) < wordNat σ + 1 := by exact_mod_cast hwn2
        omega
      have hσ_eq : σ = prefixWord X (k + 1) :=
        wordNat_inj_of_length_eq (by simp [hlen]) hwn_eq
      subst hσ_eq
      rw [List.getElem?_eq_getElem (by simp), getElem_prefixWord, Option.some.injEq] at hget
      exact mem_seqToSet.mpr hget
    · intro hkA
      let σ := prefixWord X (k + 1)
      refine ⟨codePair k σ, ⟨σ, ?_, ?_, by simp⟩, fun w hw ↦ ?_⟩
      · simp [σ]
      · simp [σ, mem_seqToSet.mp hkA]
      · simp only [codePair, Finset.equivBitIndices.apply_symm_apply, Finset.mem_coe,
          List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
        obtain ⟨ht1, ht2⟩ := hbounds k
        rcases hw with rfl | rfl
        · rw [Set.two_mul_mem_turingJoin]
          simpa [L, qRatVal, one_div, inv_pow, ← div_eq_mul_inv] using ht1
        · rw [Set.two_mul_add_one_mem_turingJoin]
          simpa [L, qRatVal, one_div, inv_pow, ← div_eq_mul_inv] using ht2.le
  have hL_sigma2 : IsSigma ∅ 2 (· ∈ L) := by
    obtain ⟨_, b, hbcomp, _, hble, hbtend⟩ := isLeftCEIn_iff.mp (isLeftCEJumpSeq_iff.mp hXleft)
    have hdcomp : ComputableIn {(∅ : Set ℕ).jump.oracle} (dyadicNatApprox b) :=
      computableIn_dyadicNatApprox hbcomp
    have hL_iff : ∀ e : ℕ, e ∈ L ↔
        ∃ s : ℕ, e.unpair.1 * 2 ^ s < dyadicNatApprox b s * 2 ^ e.unpair.2 := fun e ↦ by
      have hq : ∀ s : ℕ, qRatVal e < dyadicRatApprox b s ↔
          e.unpair.1 * 2 ^ s < dyadicNatApprox b s * 2 ^ e.unpair.2 := fun s ↦ by
        rw [qRatVal, dyadicRatApprox_eq_dyadicNatApprox, one_div, inv_pow, ← div_eq_mul_inv,
          div_lt_div_iff₀ (by positivity) (by positivity)]
        norm_cast
      constructor
      · intro heL
        obtain ⟨s, hs⟩ := (hbtend.eventually (lt_mem_nhds heL)).exists
        exact ⟨s, (hq s).mp (Rat.cast_lt.mp hs)⟩
      · rintro ⟨s, hs⟩
        exact (Rat.cast_lt.mpr ((hq s).mpr hs)).trans_le (hble s)
    rw [PaperLib.ArithmeticalHierarchy.isSigma_two_iff_isSigma_one_jump, isSigma_one_iff]
    let pred : ℕ × ℕ → Bool :=
      fun p ↦ decide (p.1.unpair.1 * 2 ^ p.2 < dyadicNatApprox b p.2 * 2 ^ p.1.unpair.2)
    have hpred : ComputableIn {(∅ : Set ℕ).jump.oracle} pred := by
      have hfst : ComputableIn {(∅ : Set ℕ).jump.oracle} (fun p : ℕ × ℕ ↦ p.1.unpair.1) :=
        (Primrec.fst.comp Primrec.unpair).computableIn.comp ComputableIn.fst
      have hsnd : ComputableIn {(∅ : Set ℕ).jump.oracle} (fun p : ℕ × ℕ ↦ p.1.unpair.2) :=
        (Primrec.snd.comp Primrec.unpair).computableIn.comp ComputableIn.fst
      have hl := Primrec.nat_mul.computableIn.comp (hfst.pair
        (Primrec.nat_pow.computableIn.comp ((ComputableIn.const 2).pair ComputableIn.snd)))
      have hr := Primrec.nat_mul.computableIn.comp ((hdcomp.comp ComputableIn.snd).pair
        (Primrec.nat_pow.computableIn.comp ((ComputableIn.const 2).pair hsnd)))
      exact Primrec.nat_lt.decide.computableIn.comp (hl.pair hr)
    exact ⟨pred, hpred, fun e ↦ by simp [pred, hL_iff e]⟩
  obtain ⟨M, hLM, hMcot⟩ := hasCototalEDegree_iff.mp (sigma_two_hasCototalEDegree hL_sigma2)
  rw [isCototal_iff] at hMcot
  obtain ⟨hLM1, hML⟩ := enumerationEquiv_iff.mp hLM
  let T : Set ℕ := A.turingJoin (L.turingJoin M)
  have hAT : EnumerationEquiv A T := by
    refine enumerationEquiv_iff.mpr ⟨enumerationReducible_turingJoin_left A (L.turingJoin M), ?_⟩
    exact turingJoin_enumerationReducible (EnumerationReducible.refl A)
      (turingJoin_enumerationReducible hLA (hML.trans hLA))
  have hTc : IsCototal T := by
    rw [isCototal_iff]
    have hLc_Tc : EnumerationReducible Lᶜ Tᶜ :=
      (enumerationReducible_compl_turingJoin_left L M).trans
        (enumerationReducible_compl_turingJoin_right A (L.turingJoin M))
    have hMc_Tc : EnumerationReducible Mᶜ Tᶜ :=
      (enumerationReducible_compl_turingJoin_right L M).trans
        (enumerationReducible_compl_turingJoin_right A (L.turingJoin M))
    have hM_Tc : EnumerationReducible M Tᶜ := hMcot.trans hMc_Tc
    have hL_Tc : EnumerationReducible L Tᶜ := hLM1.trans hM_Tc
    have hA_Tc : EnumerationReducible A Tᶜ :=
      hAL.trans (turingJoin_enumerationReducible hL_Tc hLc_Tc)
    exact turingJoin_enumerationReducible hA_Tc (turingJoin_enumerationReducible hL_Tc hM_Tc)
  refine ⟨A, ?_, hasCototalEDegree_iff.mpr ⟨T, hAT, hTc⟩⟩
  simpa [A] using hX2

/-- Corollary of Theorem 3.4: There exists a $2$-random set of uniformly introenumerable
enumeration degree. -/
theorem exists_isNRandom_two_and_hasUniformlyIntroenumerableEDegree :
    ∃ A : Set ℕ, IsNRandom 2 (setToSeq A) ∧ HasUniformlyIntroenumerableEDegree A :=
  let ⟨A, h2, hcot⟩ := exists_isNRandom_two_and_hasCototalEDegree
  ⟨A, h2, hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree hcot⟩

/-- Corollary of Theorem 3.4: There exists a $2$-random set of introenumerable enumeration degree.
-/
theorem exists_isNRandom_two_and_hasIntroenumerableEDegree :
    ∃ A : Set ℕ, IsNRandom 2 (setToSeq A) ∧ HasIntroenumerableEDegree A :=
  let ⟨A, h2, huie⟩ := exists_isNRandom_two_and_hasUniformlyIntroenumerableEDegree
  ⟨A, h2, hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree huie⟩

end Theorem3_4

end Papers.arxiv_2402_08247
