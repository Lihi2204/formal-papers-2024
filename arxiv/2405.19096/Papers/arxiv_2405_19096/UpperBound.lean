module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19096.Soundness
public import Papers.arxiv_2405_19096.Completeness
public import Papers.arxiv_2405_19096.BitElimPolyTime

import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `EXP` Upper Bound for Consistency in $\mathcal{ALC}(\mathfrak{D})$

This module proves the exponential-time upper bound for ontology consistency in
$\mathcal{ALC}(\mathfrak{D})$ over any $\textsc{ExpTime}$-$\omega$-admissible concrete domain
$\mathfrak{D}$ (`arXiv:2405.19096`, Section 3.3, `main.tex:612-670`).

Using `Cslib.Complexity.setOf_mem_EXP_of_computableInPolyTime_pad`, we formulate a padded
polynomial-time executable version `typeElimPadded` of Algorithm 1 (`alg:elimination`) that:
1. simulates the `EXP` decider of `CSP D` via the universal Turing machine with unary clock `pad`,
2. enumerates all bit vectors of length `augBitLen` (guarded by `safeCount`) and filters to locally
   realizable augmented types,
3. iterates bit-mask patching elimination `validAugs.length` times to reach the greatest fixed point
   `elimResult O D (O.nO v)`, and
4. checks non-emptiness of `elimResult` and existence of a valid ABox type in `enumList aboxBitLen`.

Composing with `computableInPolyTime_normalizeOntology`, `lemma_soundness`, and `lemma_completeness`
yields `consistent_mem_EXP : Consistent D ∈ EXP (encOntology v)`.

## Main definitions

* `cspOracle`: universal-machine CSP checker with a unary clock `pad`.
* `safeCount`: polynomial-time bit-length cap ensuring `2 ^ safeCount b pad ≤ pad + 1`.
* `elimMaskStep`, `typeElimPadded`: padded polynomial-time bit-vector type elimination algorithm.

## Main results

* `computableInPolyTime_typeElimPadded`: `typeElimPadded` runs in polynomial time in `(O, pad)`.
* `typeElimPadded_eq_true_iff`: exact equivalence with `TypeElimAccepts O D (O.nO v)` once `pad`
  exceeds the required exponential threshold.
* `consistent_mem_EXP`: `Consistent D ∈ EXP (encOntology v)` for every `IsExpTimeOmegaAdmissible`
  concrete domain `D` (`main.tex:612-670`).
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### Universal-Machine CSP Oracle and Safe Enumeration Cap -/

/-- Run a universal TM description `d` on `encConstraintSystem v cs` for `pad` steps and test
whether it halts with output `[true]`. -/
def cspOracle {L : Language.{0, 0}} (v : Vocabulary L) (d : Universal.Desc)
    (pad : ℕ) (cs : FinConstraintSystem L) : Bool :=
  Universal.universal (d, (encConstraintSystem v cs).map Universal.eBit, pad) ==
    ([Universal.eBit true], true)

/-- Running `cspOracle v d` on `(pad, cs)` with unary `pad` takes polynomial time. -/
theorem computableInPolyTime_cspOracle {L : Language.{0, 0}} (v : Vocabulary L)
    (d : Universal.Desc) :
    ComputableInPolyTime (fun p : ℕ × FinConstraintSystem L => cspOracle v d p.1 p.2)
      (encPair encUnary (encConstraintSystem v)) encBool := by
  unfold cspOracle
  have hpad := fst encUnary (encConstraintSystem v)
  have hbits : ComputableInPolyTime
      (fun p : ℕ × FinConstraintSystem L => encConstraintSystem v p.2)
      (encPair encUnary (encConstraintSystem v)) encBits :=
    (of_eq (fun _ => rfl)).comp (snd encUnary (encConstraintSystem v))
  have hsyms : ComputableInPolyTime
      (fun p : ℕ × FinConstraintSystem L => (encConstraintSystem v p.2).map Universal.eBit)
      (encPair encUnary (encConstraintSystem v)) (encList encUnary) :=
    Universal.computableInPolyTime_map_eBit.comp hbits
  have hin : ComputableInPolyTime
      (fun p : ℕ × FinConstraintSystem L =>
        (d, (encConstraintSystem v p.2).map Universal.eBit, p.1))
      (encPair encUnary (encConstraintSystem v)) Universal.eInUnary :=
    (const (encOut := Universal.eDesc) d).prod (hsyms.prod hpad)
  have hrun : ComputableInPolyTime
      (fun p : ℕ × FinConstraintSystem L =>
        Universal.universal (d, (encConstraintSystem v p.2).map Universal.eBit, p.1))
      (encPair encUnary (encConstraintSystem v)) Universal.eOut :=
    Universal.computableInPolyTime_universal.comp hin
  exact ComputableInPolyTime.beq hrun
    (const (encOut := Universal.eOut) ([Universal.eBit true], true))

/-- Cap bit length `b` to `0` unless `2 ^ b ≤ pad`, guaranteeing `2 ^ safeCount b pad ≤ pad + 1`. -/
def safeCount (b pad : ℕ) : ℕ :=
  if decide (pad < 2 ^ b) then 0 else b

theorem two_pow_safeCount_le (b pad : ℕ) : 2 ^ safeCount b pad ≤ pad + 1 := by
  unfold safeCount
  by_cases h : pad < 2 ^ b
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

theorem safeCount_eq_of_le {b pad : ℕ} (h : 2 ^ b ≤ pad) : safeCount b pad = b := by
  unfold safeCount
  have hnot : ¬(pad < 2 ^ b) := by omega
  simp [hnot]

/-- `safeCount` is polynomial-time in unary. -/
theorem computableInPolyTime_safeCount :
    ComputableInPolyTime (fun p : ℕ × ℕ => safeCount p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold safeCount
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2 ^ p.1))
      (encPair encUnary encUnary) encBool :=
    binary_lt' (unary_to_binary.comp (snd encUnary encUnary))
      (binary_two_pow.comp (fst encUnary encUnary))
  exact ite' hcond (const 0) (fst encUnary encUnary)

/-! ### Padded Polynomial-Time Bit-Vector Type Elimination Algorithm -/

/-- One round of bit-mask type elimination on `validAugs` using CSP checker `oracle`. -/
def elimMaskStep {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (T : OntTable) (pad : ℕ) (validAugs : List (List Bool)) (alive : List Bool) : List Bool :=
  (validAugs.zip alive).map fun p =>
    p.2 && checkSetPatchedBits v T validAugs alive (oracle pad) p.1

private def validAugsOfTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool) (p : OntTable × ℕ) : List (List Bool) :=
  (Cslib.BitString.enumList (safeCount (augBitLen v p.1) p.2)).filter
    (checkAugLocalBits v p.1 (oracle p.2))

private def finalAliveOfTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool) (p : OntTable × ℕ) : List Bool :=
  let validAugs := validAugsOfTable v oracle p
  (elimMaskStep v oracle p.1 p.2 validAugs)^[validAugs.length]
    (List.replicate validAugs.length true)

private def survivorsOfTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool) (p : OntTable × ℕ) : List (List Bool) :=
  (((validAugsOfTable v oracle p).zip (finalAliveOfTable v oracle p)).filter Prod.snd).map Prod.fst

private def typeElimOnTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool) (p : OntTable × ℕ) : Bool :=
  let allABox := Cslib.BitString.enumList (safeCount (aboxBitLen v p.1) p.2)
  (finalAliveOfTable v oracle p).any id &&
    allABox.any (checkABoxBits v p.1 (survivorsOfTable v oracle p) (oracle p.2))

/-- Padded bit-vector type elimination algorithm (`alg:elimination`, `main.tex:494-507`), taking an
ontology `O` and a unary padding budget `pad`. -/
def typeElimPadded {L : Language.{0, 0}} (v : Vocabulary L) (d : Universal.Desc)
    (p : Ontology L × ℕ) : Bool :=
  typeElimOnTable v (cspOracle v d) (mkOntTable v p.1, p.2)

private theorem computableInPolyTime_elimMaskStep {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (horacle : ComputableInPolyTime (fun p : ℕ × FinConstraintSystem L => oracle p.1 p.2)
      (encPair encUnary (encConstraintSystem v)) encBool) :
    ComputableInPolyTime
      (fun q : (OntTable × ℕ × List (List Bool)) × List Bool =>
        elimMaskStep v oracle q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encOntTable (encPair encUnary (encList encBits))) encBits) encBits := by
  unfold elimMaskStep
  let encPar := encPair encOntTable (encPair encUnary (encList encBits))
  let encIn := encPair encPar encBits
  let encElem := encPair encBits encBool
  let encCtx := encPair encIn encElem
  have hpar := fst encPar encBits
  have halive := snd encPar encBits
  have hT := (fst encOntTable (encPair encUnary (encList encBits))).comp hpar
  have hpad := (fst encUnary (encList encBits)).comp
    ((snd encOntTable (encPair encUnary (encList encBits))).comp hpar)
  have hvalid := (snd encUnary (encList encBits)).comp
    ((snd encOntTable (encPair encUnary (encList encBits))).comp hpar)
  have hzip : ComputableInPolyTime
      (fun q : (OntTable × ℕ × List (List Bool)) × List Bool => q.1.2.2.zip q.2)
      encIn (encList encElem) :=
    (ComputableInPolyTime.zip encBits encBool).comp (hvalid.prod (bitsToList.comp halive))
  refine mapToBitsWithInput hzip ?_
  have hq := fst encIn encElem
  have hp := snd encIn encElem
  have hpadCtx : ComputableInPolyTime
      (fun x : ((OntTable × ℕ × List (List Bool)) × List Bool) × List Bool × Bool => x.1.1.2.1)
      encCtx encUnary :=
    hpad.comp hq
  have hcsp : ComputableInPolyTime
      (fun r : (((OntTable × ℕ × List (List Bool)) × List Bool) × List Bool × Bool) ×
          FinConstraintSystem L =>
        oracle r.1.1.1.2.1 r.2)
      (encPair encCtx (encConstraintSystem v)) encBool :=
    horacle.comp
      ((hpadCtx.comp (fst encCtx (encConstraintSystem v))).prod
        (snd encCtx (encConstraintSystem v)))
  have hchk := computableInPolyTime_checkSetPatchedBits v
    (cspCheck := fun (x : ((OntTable × ℕ × List (List Bool)) × List Bool) × List Bool × Bool) cs =>
      oracle x.1.1.2.1 cs)
    (hT := hT.comp hq) (hvalid := hvalid.comp hq) (halive := halive.comp hq)
    (hcsp := hcsp) (hbs := (fst encBits encBool).comp hp)
  exact bool_and' ((snd encBits encBool).comp hp) hchk

private theorem computableInPolyTime_validAugsOfTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (horacle : ComputableInPolyTime (fun p : ℕ × FinConstraintSystem L => oracle p.1 p.2)
      (encPair encUnary (encConstraintSystem v)) encBool) :
    ComputableInPolyTime (validAugsOfTable v oracle)
      (encPair encOntTable encUnary) (encList encBits) := by
  unfold validAugsOfTable
  let encIn := encPair encOntTable encUnary
  have hT := fst encOntTable encUnary
  have hpad := snd encOntTable encUnary
  have hpadLe : ∀ p : OntTable × ℕ, p.2 ≤ (encIn p).length := by
    intro p
    simpa only [encUnary_apply, List.length_replicate] using
      length_le_encPair_right encOntTable encUnary p
  have hAugCnt : ComputableInPolyTime
      (fun p : OntTable × ℕ => safeCount (augBitLen v p.1) p.2) encIn encUnary :=
    computableInPolyTime_safeCount.comp (((computableInPolyTime_augBitLen v).comp hT).prod hpad)
  have hallAugs : ComputableInPolyTime
      (fun p : OntTable × ℕ => Cslib.BitString.enumList (safeCount (augBitLen v p.1) p.2))
      encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hAugCnt (PolyBounded.of_forall_le 1 1 fun p => by
      have h1 := two_pow_safeCount_le (augBitLen v p.1) p.2
      have h2 := hpadLe p
      simp only [pow_one, one_mul]
      omega)
  refine filterWithInput hallAugs ?_
  let encCtx := encPair encIn encBits
  have hp := fst encIn encBits
  have hbs := snd encIn encBits
  have hpadCtx : ComputableInPolyTime (fun x : (OntTable × ℕ) × List Bool => x.1.2)
      encCtx encUnary := hpad.comp hp
  have hcsp : ComputableInPolyTime
      (fun q : ((OntTable × ℕ) × List Bool) × FinConstraintSystem L => oracle q.1.1.2 q.2)
      (encPair encCtx (encConstraintSystem v)) encBool :=
    horacle.comp
      ((hpadCtx.comp (fst encCtx (encConstraintSystem v))).prod
        (snd encCtx (encConstraintSystem v)))
  exact computableInPolyTime_checkAugLocalBits v
    (cspCheck := fun (x : (OntTable × ℕ) × List Bool) cs => oracle x.1.2 cs)
    (hT := hT.comp hp) (hcsp := hcsp) (hbs := hbs)

private theorem computableInPolyTime_finalAliveAux {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (horacle : ComputableInPolyTime (fun p : ℕ × FinConstraintSystem L => oracle p.1 p.2)
      (encPair encUnary (encConstraintSystem v)) encBool) :
    ComputableInPolyTime
      (fun p : OntTable × ℕ × List (List Bool) =>
        (elimMaskStep v oracle p.1 p.2.1 p.2.2)^[p.2.2.length] (List.replicate p.2.2.length true))
      (encPair encOntTable (encPair encUnary (encList encBits))) encBits := by
  let encPar := encPair encOntTable (encPair encUnary (encList encBits))
  have hvalid : ComputableInPolyTime (fun p : OntTable × ℕ × List (List Bool) => p.2.2)
      encPar (encList encBits) :=
    (snd encUnary (encList encBits)).comp (snd encOntTable (encPair encUnary (encList encBits)))
  have hlen : ComputableInPolyTime (fun p : OntTable × ℕ × List (List Bool) => p.2.2.length)
      encPar encUnary :=
    (length_list encBits).comp hvalid
  have hinit : ComputableInPolyTime
      (fun p : OntTable × ℕ × List (List Bool) => List.replicate p.2.2.length true)
      encPar encBits :=
    (bitsReplicate true).comp hlen
  refine iterateWith_of_bounded_growth (encPar := encPar) (encState := encBits)
    (par := id) (count := fun p => p.2.2.length)
    (init := fun p => List.replicate p.2.2.length true)
    (step := fun par alive => elimMaskStep v oracle par.1 par.2.1 par.2.2 alive)
    id' hlen hinit (computableInPolyTime_elimMaskStep v oracle horacle)
    (growth := fun _ => 0) (.const 0) fun _ state => by
      simp only [elimMaskStep, encBits_apply, List.length_map, List.length_zip, Nat.add_zero]
      exact Nat.min_le_right _ _

private theorem computableInPolyTime_finalAliveOfTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (horacle : ComputableInPolyTime (fun p : ℕ × FinConstraintSystem L => oracle p.1 p.2)
      (encPair encUnary (encConstraintSystem v)) encBool) :
    ComputableInPolyTime (finalAliveOfTable v oracle)
      (encPair encOntTable encUnary) encBits := by
  unfold finalAliveOfTable
  exact (computableInPolyTime_finalAliveAux v oracle horacle).comp
    ((fst encOntTable encUnary).prod
      ((snd encOntTable encUnary).prod (computableInPolyTime_validAugsOfTable v oracle horacle)))

private theorem computableInPolyTime_survivorsOfTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (horacle : ComputableInPolyTime (fun p : ℕ × FinConstraintSystem L => oracle p.1 p.2)
      (encPair encUnary (encConstraintSystem v)) encBool) :
    ComputableInPolyTime (survivorsOfTable v oracle)
      (encPair encOntTable encUnary) (encList encBits) := by
  unfold survivorsOfTable
  have hzip := (ComputableInPolyTime.zip encBits encBool).comp
    ((computableInPolyTime_validAugsOfTable v oracle horacle).prod
      (bitsToList.comp (computableInPolyTime_finalAliveOfTable v oracle horacle)))
  exact (map (fst encBits encBool)).comp ((filter (snd encBits encBool)).comp hzip)

private theorem computableInPolyTime_typeElimOnTable {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (horacle : ComputableInPolyTime (fun p : ℕ × FinConstraintSystem L => oracle p.1 p.2)
      (encPair encUnary (encConstraintSystem v)) encBool) :
    ComputableInPolyTime (typeElimOnTable v oracle)
      (encPair encOntTable encUnary) encBool := by
  unfold typeElimOnTable
  let encIn := encPair encOntTable encUnary
  have hT := fst encOntTable encUnary
  have hpad := snd encOntTable encUnary
  have hpadLe : ∀ p : OntTable × ℕ, p.2 ≤ (encIn p).length := by
    intro p
    simpa only [encUnary_apply, List.length_replicate] using
      length_le_encPair_right encOntTable encUnary p
  have hne : ComputableInPolyTime
      (fun p : OntTable × ℕ => (finalAliveOfTable v oracle p).any id) encIn encBool :=
    bitsAnyWithInput (computableInPolyTime_finalAliveOfTable v oracle horacle) (snd encIn encBool)
  have hABoxCnt : ComputableInPolyTime
      (fun p : OntTable × ℕ => safeCount (aboxBitLen v p.1) p.2) encIn encUnary :=
    computableInPolyTime_safeCount.comp (((computableInPolyTime_aboxBitLen v).comp hT).prod hpad)
  have hallABox : ComputableInPolyTime
      (fun p : OntTable × ℕ => Cslib.BitString.enumList (safeCount (aboxBitLen v p.1) p.2))
      encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hABoxCnt (PolyBounded.of_forall_le 1 1 fun p => by
      have h1 := two_pow_safeCount_le (aboxBitLen v p.1) p.2
      have h2 := hpadLe p
      simp only [pow_one, one_mul]
      omega)
  have haboxAny : ComputableInPolyTime
      (fun p : OntTable × ℕ =>
        (Cslib.BitString.enumList (safeCount (aboxBitLen v p.1) p.2)).any
          (checkABoxBits v p.1 (survivorsOfTable v oracle p) (oracle p.2)))
      encIn encBool := by
    refine anyWithInput hallABox ?_
    let encCtx := encPair encIn encBits
    have hp := fst encIn encBits
    have hab := snd encIn encBits
    have hpadCtx : ComputableInPolyTime (fun x : (OntTable × ℕ) × List Bool => x.1.2)
        encCtx encUnary := hpad.comp hp
    have hcsp : ComputableInPolyTime
        (fun q : ((OntTable × ℕ) × List Bool) × FinConstraintSystem L => oracle q.1.1.2 q.2)
        (encPair encCtx (encConstraintSystem v)) encBool :=
      horacle.comp
        ((hpadCtx.comp (fst encCtx (encConstraintSystem v))).prod
          (snd encCtx (encConstraintSystem v)))
    exact computableInPolyTime_checkABoxBits v
      (cspCheck := fun (x : (OntTable × ℕ) × List Bool) cs => oracle x.1.2 cs)
      (hT := hT.comp hp) (hsurv := (computableInPolyTime_survivorsOfTable v oracle horacle).comp hp)
      (hcsp := hcsp) (hab := hab)
  exact bool_and' hne haboxAny

/-- `typeElimPadded v d` is computable in polynomial time in `(O, pad)` (with `pad` in unary). -/
theorem computableInPolyTime_typeElimPadded {L : Language.{0, 0}} (v : Vocabulary L)
    (d : Universal.Desc) :
    ComputableInPolyTime (typeElimPadded v d)
      (encPair (encOntology v) encUnary) encBool := by
  unfold typeElimPadded
  exact (computableInPolyTime_typeElimOnTable v (cspOracle v d)
    (computableInPolyTime_cspOracle v d)).comp
    (((computableInPolyTime_mkOntTable v).comp (fst (encOntology v) encUnary)).prod
      (snd (encOntology v) encUnary))

/-! ### Fixed-Point Correctness of Bit-Mask Elimination -/

private theorem length_elimMaskStep {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (T : OntTable) (pad : ℕ) (validAugs : List (List Bool)) {alive : List Bool}
    (hlen : alive.length = validAugs.length) :
    (elimMaskStep v oracle T pad validAugs alive).length = validAugs.length := by
  simp [elimMaskStep, hlen]

private theorem length_iterate_elimMaskStep {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (T : OntTable) (pad : ℕ) (validAugs : List (List Bool)) (k : ℕ) :
    ((elimMaskStep v oracle T pad validAugs)^[k] (List.replicate validAugs.length true)).length =
      validAugs.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact length_elimMaskStep v oracle T pad validAugs ih

private theorem getElem_elimMaskStep {L : Language.{0, 0}} (v : Vocabulary L)
    (oracle : ℕ → FinConstraintSystem L → Bool)
    (T : OntTable) (pad : ℕ) (validAugs : List (List Bool)) {alive : List Bool}
    (hlen : alive.length = validAugs.length) {j : ℕ} (hj : j < validAugs.length) :
    (elimMaskStep v oracle T pad validAugs alive)[j]'(by
        rw [length_elimMaskStep v oracle T pad validAugs hlen]; exact hj) =
      (alive[j]'(by omega) &&
        checkSetPatchedBits v T validAugs alive (oracle pad) validAugs[j]) := by
  simp [elimMaskStep]

private theorem countP_lt_of_mono_ne {m₁ m₂ : List Bool} (hlen : m₁.length = m₂.length)
    (hmono : ∀ j (h1 : j < m₁.length), m₂[j]'(by omega) = true → m₁[j] = true)
    (hne : m₂ ≠ m₁) :
    m₂.countP id < m₁.countP id := by
  induction m₁ generalizing m₂ with
  | nil =>
    cases m₂ with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases m₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 : b = true → a = true := by
        simpa using hmono 0 (Nat.zero_lt_succ _)
      have htail : ∀ j (h1 : j < l₁.length), l₂[j]'(by omega) = true → l₁[j] = true := fun j hj =>
        hmono (j + 1) (Nat.succ_lt_succ hj)
      have hle_tail : l₂.countP id ≤ l₁.countP id := by
        by_cases heq : l₂ = l₁
        · rw [heq]
        · exact (ih hlen htail heq).le
      simp only [List.countP_cons, id_eq]
      cases ha : a <;> cases hb : b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hlne : l₂ ≠ l₁ := fun h => hne (by rw [ha, hb, h])
        exact ih hlen htail hlne
      · exact False.elim (Bool.false_ne_true (ha ▸ h0 hb))
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [↓reduceIte]
        have hlne : l₂ ≠ l₁ := fun h => hne (by rw [ha, hb, h])
        have hlt := ih hlen htail hlne
        omega

private theorem exists_fixed_of_decreasing {f : List Bool → List Bool} (n : ℕ)
    (init : List Bool) (hinit : init.length = n)
    (hlen : ∀ m, m.length = n → (f m).length = n)
    (hmono : ∀ m (hm : m.length = n), ∀ j (hj : j < n),
      (f m)[j]'(by rw [hlen m hm]; exact hj) = true → m[j]'(by rw [hm]; exact hj) = true) :
    f (f^[n] init) = f^[n] init := by
  have hlen_k : ∀ k, (f^[k] init).length = n := by
    intro k
    induction k with
    | zero => exact hinit
    | succ k ih => rw [Function.iterate_succ_apply']; exact hlen _ ih
  have hex : ∃ k ≤ n, f (f^[k] init) = f^[k] init := by
    by_contra hno
    push Not at hno
    have hdrop : ∀ k ≤ n + 1, (f^[k] init).countP id + k ≤ n := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [hinit] using List.countP_le_length (l := init) (p := id)
      | succ k ih =>
        intro hk
        have hlt : (f^[k + 1] init).countP id < (f^[k] init).countP id := by
          rw [Function.iterate_succ_apply']
          apply countP_lt_of_mono_ne
            (hlen_k k |>.trans (hlen _ (hlen_k k)).symm)
          · intro j hj
            have hjn : j < n := by rw [← hlen_k k]; exact hj
            exact hmono (f^[k] init) (hlen_k k) j hjn
          · exact hno k (by omega)
        have ihk := ih (by omega)
        omega
    have := hdrop (n + 1) le_rfl
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hstab : ∀ d, f^[k + d] init = f^[k] init := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hEq : f^[n] init = f^[k] init := by
    rw [show n = k + (n - k) by omega, hstab]
  rw [hEq, hfix]

private theorem isABoxType_of_agree {L : Language.{0, 0}} {O : Ontology L} {D : Type*}
    [L.Structure D] {n : ℕ} {tA tA' : ABoxType L n}
    (h : IsABoxType O D n tA)
    (haug : ∀ a ∈ O.aboxInds, tA'.aug a = tA.aug a)
    (hroles : tA'.roleAssertions = tA.roleAssertions)
    (hcs : tA'.cs = tA.cs) :
    IsABoxType O D n tA' :=
  { aug_valid := fun a ha => haug a ha ▸ h.aug_valid a ha
    roleAssertions_sig := fun r a b hr => h.roleAssertions_sig r a b (hroles ▸ hr)
    cs_complete := hcs ▸ h.cs_complete
    cs_sat := hcs ▸ h.cs_sat
    concept_assertions := fun C a hα =>
      haug a (O.mem_aboxInds_of_concept hα) ▸ h.concept_assertions C a hα
    role_assertions := fun r a b hα => hroles ▸ h.role_assertions r a b hα
    neg_existsRole := fun a ha r C b hneg hr => by
      have hb : b ∈ O.aboxInds := (h.roleAssertions_sig r a b (hroles ▸ hr)).2.2
      rw [haug a ha] at hneg
      rw [haug b hb]
      exact h.neg_existsRole a ha r C b hneg (hroles ▸ hr)
    embed_local := fun a ha k P vs hc => by
      rw [hcs]
      rw [haug a ha] at hc
      exact h.embed_local a ha k P vs hc
    neg_existsCD := fun a ha k P ps hneg vs hmatch => by
      rw [hcs]
      rw [haug a ha] at hneg
      refine h.neg_existsCD a ha k P ps hneg vs fun m => ?_
      have hm := hmatch m
      cases hpm : ps m with
      | feat f => simpa [hpm] using hm
      | roleFeat r f =>
        rw [hpm] at hm
        simpa [hpm, hroles, haug a ha] using hm
    vars_inds := hcs ▸ h.vars_inds
    vars_agree := fun a ha f j => by
      rw [hcs, haug a ha]
      exact h.vars_agree a ha f j }

/-- Exact equivalence between `typeElimPadded` and `TypeElimAccepts` whenever `pad` exceeds both
bit-vector enumeration thresholds and the CSP oracle agrees with `Satisfiable D` on every query. -/
theorem typeElimPadded_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {D : Type*} [L.Structure D] [Nonempty D] (O : Ontology L)
    (hno : IsEmpty (L.Relations 0)) (d : Universal.Desc) (pad : ℕ)
    (hpadAug : 2 ^ augBitLen v (mkOntTable v O) ≤ pad)
    (hpadABox : 2 ^ aboxBitLen v (mkOntTable v O) ≤ pad)
    (hLoc : ∀ bs : List Bool, bs.length = augBitLen v (mkOntTable v O) →
      (cspOracle v d pad (csListOfBits v (localVarCount (mkOntTable v O))
          (augCSBits (mkOntTable v O) bs)) = true ↔
        (csListOfBits v (localVarCount (mkOntTable v O))
          (augCSBits (mkOntTable v O) bs)).toSet.Satisfiable D))
    (hMerge : ∀ i : Fin (O.nO v), ∀ bs₁ bs₂ : List Bool,
      bs₁.length = augBitLen v (mkOntTable v O) →
      bs₂.length = augBitLen v (mkOntTable v O) →
      (cspOracle v d pad (mergeCSList v (mkOntTable v O) i.val
          (augCSBits (mkOntTable v O) bs₁) (augCSBits (mkOntTable v O) bs₂)) = true ↔
        (mergeCSList v (mkOntTable v O) i.val
          (augCSBits (mkOntTable v O) bs₁) (augCSBits (mkOntTable v O) bs₂)).toSet.Satisfiable D))
    (hABox : ∀ ab : List Bool, ab.length = aboxBitLen v (mkOntTable v O) →
      (cspOracle v d pad (csListOfBits v (aboxVarCount (mkOntTable v O))
          (aboxCSBits v (mkOntTable v O) ab)) = true ↔
        (csListOfBits v (aboxVarCount (mkOntTable v O))
          (aboxCSBits v (mkOntTable v O) ab)).toSet.Satisfiable D)) :
    typeElimPadded v d (O, pad) = true ↔ TypeElimAccepts O D (O.nO v) := by
  let T := mkOntTable v O
  let oracle := cspOracle v d
  let allAugs := Cslib.BitString.enumList (augBitLen v T)
  let validAugs := allAugs.filter (checkAugLocalBits v T (oracle pad))
  let step := elimMaskStep v oracle T pad validAugs
  let initAlive := List.replicate validAugs.length true
  let finalAlive := step^[validAugs.length] initAlive
  let survivors := ((validAugs.zip finalAlive).filter Prod.snd).map Prod.fst
  have hvalid_mem : ∀ bs, bs ∈ validAugs ↔
      bs.length = augBitLen v T ∧
      IsAugmentedType O (O.nO v) (decodeAug v O bs) ∧
      IsLocallyRealizable O D (decodeAug v O bs) := by
    intro bs
    simp only [validAugs, allAugs, List.mem_filter, Cslib.BitString.mem_enumList]
    constructor
    · rintro ⟨hlen, hchk⟩
      refine ⟨hlen, (checkAugLocalBits_eq_true_iff v O hno (oracle pad) bs ?_).mp hchk⟩
      intro cs hcs
      subst hcs
      exact hLoc bs hlen
    · rintro ⟨hlen, haug, hloc⟩
      refine ⟨hlen, (checkAugLocalBits_eq_true_iff v O hno (oracle pad) bs ?_).mpr
        ⟨haug, hloc⟩⟩
      intro cs hcs
      subst hcs
      exact hLoc bs hlen
  have hvalid_len : ∀ bs ∈ validAugs, bs.length = augBitLen v T :=
    fun bs h => (hvalid_mem bs).mp h |>.1
  have hfinal_len : finalAlive.length = validAugs.length :=
    length_iterate_elimMaskStep v oracle T pad validAugs validAugs.length
  have hfix : step finalAlive = finalAlive :=
    exists_fixed_of_decreasing validAugs.length initAlive (by simp [initAlive])
      (fun m hm => length_elimMaskStep v oracle T pad validAugs hm)
      (fun m hm j hj htrue => by
        rw [getElem_elimMaskStep v oracle T pad validAugs hm hj, Bool.and_eq_true] at htrue
        exact htrue.1)
  let Sfinal : Set (AugmentedType L (O.nO v)) :=
    {t | ∃ bs, (bs, true) ∈ validAugs.zip finalAlive ∧ decodeAug v O bs = t}
  have hSfinal_sub : Sfinal ⊆ elimResult O D (O.nO v) := by
    apply subset_elimResult
    · rintro t ⟨bs, hmemZ, rfl⟩
      exact ((hvalid_mem bs).mp (List.of_mem_zip hmemZ).1).2.1
    · rintro t ⟨bs, hmemZ, rfl⟩
      have hbsV : bs ∈ validAugs := (List.of_mem_zip hmemZ).1
      refine ⟨((hvalid_mem bs).mp hbsV).2.2, ?_⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmemZ
      have hjV : j < validAugs.length := by
        simp only [List.length_zip, hfinal_len, min_self] at hj
        exact hj
      have hbsEq : validAugs[j]'hjV = bs := by
        simpa [List.getElem_zip] using congrArg Prod.fst hget
      have hbitTrue : finalAlive[j]'(by omega) = true := by
        simpa [List.getElem_zip] using congrArg Prod.snd hget
      have hstepTrue : (step finalAlive)[j]'(by
          rw [length_elimMaskStep v oracle T pad validAugs hfinal_len]; exact hjV) = true := by
        simpa only [hfix] using hbitTrue
      rw [getElem_elimMaskStep v oracle T pad validAugs hfinal_len hjV, Bool.and_eq_true, hbsEq]
        at hstepTrue
      exact (checkSetPatchedBits_eq_true_iff v O validAugs finalAlive (oracle pad) bs
        (fun i bs' hbs' => hMerge i bs bs' (hvalid_len bs hbsV) (hvalid_len bs' hbs'))).mp
        hstepTrue.2
  have hElim_inv : ∀ k j (hj : j < validAugs.length),
      decodeAug v O validAugs[j] ∈ elimResult O D (O.nO v) →
      (step^[k] initAlive)[j]'(by
        rw [length_iterate_elimMaskStep]; exact hj) = true := by
    intro k
    induction k with
    | zero => intro j hj _; simp [initAlive]
    | succ k ih =>
      intro j hj hmem
      have hlenk := length_iterate_elimMaskStep v oracle T pad validAugs k
      simp only [Function.iterate_succ_apply']
      rw [getElem_elimMaskStep v oracle T pad validAugs hlenk hj, Bool.and_eq_true]
      refine ⟨ih j hj hmem, ?_⟩
      rw [checkSetPatchedBits_eq_true_iff v O validAugs (step^[k] initAlive) (oracle pad)
        validAugs[j] (fun i bs' hbs' =>
          hMerge i validAugs[j] bs' (hvalid_len _ (List.getElem_mem hj)) (hvalid_len bs' hbs'))]
      have hpatch := elimResult_patched hmem
      rw [setPatches_iff] at hpatch ⊢
      intro r hr i hi
      obtain ⟨t', ht'E, hp⟩ := hpatch r hr i hi
      have hval' := elimResult_subset_valid ht'E
      have hloc' := elimResult_locallyRealizable ht'E
      have hbs'V : encodeAug v O t' ∈ validAugs := by
        rw [hvalid_mem]
        refine ⟨length_encodeAug v O t', ?_, ?_⟩
        · rwa [decodeAug_encodeAug v O hval']
        · rwa [decodeAug_encodeAug v O hval']
      obtain ⟨j', hj', hget'⟩ := List.getElem_of_mem hbs'V
      have ht'Dec : decodeAug v O validAugs[j'] ∈ elimResult O D (O.nO v) := by
        rw [hget', decodeAug_encodeAug v O hval']
        exact ht'E
      have hbit' : (step^[k] initAlive)[j']'(by rw [hlenk]; exact hj') = true := ih j' hj' ht'Dec
      have hmemZ' : (encodeAug v O t', true) ∈ validAugs.zip (step^[k] initAlive) := by
        have hlenk' : (step^[k] initAlive).length = validAugs.length := hlenk
        rw [List.mem_iff_getElem]
        refine ⟨j', by simp [hlenk', hj'], ?_⟩
        simp [List.getElem_zip, hget', hbit']
      exact ⟨t', ⟨encodeAug v O t', hmemZ', decodeAug_encodeAug v O hval'⟩, hp⟩
  have hSfinal_eq : Sfinal = elimResult O D (O.nO v) := by
    apply Set.Subset.antisymm hSfinal_sub
    intro t ht
    have hval := elimResult_subset_valid ht
    have hloc := elimResult_locallyRealizable ht
    have hbsV : encodeAug v O t ∈ validAugs := by
      rw [hvalid_mem]
      refine ⟨length_encodeAug v O t, ?_, ?_⟩
      · rwa [decodeAug_encodeAug v O hval]
      · rwa [decodeAug_encodeAug v O hval]
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hbsV
    have hbit := hElim_inv validAugs.length j hj (by
      rw [hget, decodeAug_encodeAug v O hval]; exact ht)
    refine ⟨encodeAug v O t, ?_, decodeAug_encodeAug v O hval⟩
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp [hfinal_len, hj], ?_⟩
    simp only [List.getElem_zip, hget]
    exact Prod.ext rfl hbit
  have hsurv_mem : ∀ bs, bs ∈ survivors ↔ (bs, true) ∈ validAugs.zip finalAlive := by
    intro bs
    simp only [survivors, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨bs', b⟩, ⟨hm, hb⟩, rfl⟩
      subst hb
      exact hm
    · intro hm
      exact ⟨(bs, true), ⟨hm, rfl⟩, rfl⟩
  have hsurv_img : decodeAug v O '' {bs | bs ∈ survivors} = elimResult O D (O.nO v) := by
    rw [← hSfinal_eq]
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sfinal, hsurv_mem]
  have hsurv_len : ∀ bs ∈ survivors, bs.length = augBitLen v T := fun bs h =>
    hvalid_len bs (List.of_mem_zip ((hsurv_mem bs).mp h)).1
  have hsurv_valid : ∀ bs ∈ survivors, IsAugmentedType O (O.nO v) (decodeAug v O bs) := fun bs h =>
    ((hvalid_mem bs).mp (List.of_mem_zip ((hsurv_mem bs).mp h)).1).2.1
  have hne_iff : finalAlive.any id = true ↔ (elimResult O D (O.nO v)).Nonempty := by
    rw [← hSfinal_eq, List.any_eq_true]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hb
      have hjV : j < validAugs.length := by omega
      have hmemZ : (validAugs[j]'hjV, true) ∈ validAugs.zip finalAlive := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hfinal_len, hjV], by simp [List.getElem_zip, hget]⟩
      exact ⟨decodeAug v O validAugs[j], validAugs[j], hmemZ, rfl⟩
    · rintro ⟨t, bs, hmemZ, rfl⟩
      exact ⟨true, (List.of_mem_zip hmemZ).2, rfl⟩
  unfold typeElimPadded typeElimOnTable survivorsOfTable finalAliveOfTable validAugsOfTable
  simp only [safeCount_eq_of_le hpadAug, safeCount_eq_of_le hpadABox, Bool.and_eq_true,
    typeElimAccepts_iff]
  change (finalAlive.any id = true ∧
      (Cslib.BitString.enumList (aboxBitLen v T)).any
        (checkABoxBits v T survivors (oracle pad)) = true) ↔ _
  rw [hne_iff, List.any_eq_true]
  apply and_congr_right
  intro _
  simp only [Cslib.BitString.mem_enumList]
  constructor
  · rintro ⟨ab, habLen, hchk⟩
    rw [checkABoxBits_eq_true_iff v O hno survivors hsurv_len hsurv_valid (oracle pad)
      ab habLen (hABox ab habLen), hsurv_img] at hchk
    exact ⟨decodeABox v O ab, hchk.1, hchk.2⟩
  · rintro ⟨tA, htA, haugMem⟩
    refine ⟨encodeABox v O tA, length_encodeABox v O tA, ?_⟩
    rw [checkABoxBits_eq_true_iff v O hno survivors hsurv_len hsurv_valid (oracle pad)
      (encodeABox v O tA) (length_encodeABox v O tA)
      (hABox (encodeABox v O tA) (length_encodeABox v O tA)), hsurv_img]
    have hagree := decodeABox_encodeABox_agree v O htA
    refine ⟨?_, fun a ha => ?_⟩
    · exact isABoxType_of_agree htA hagree.1 hagree.2.1 hagree.2.2
    · rw [hagree.1 a ha]
      exact haugMem a ha

/-! ### Polynomial Encoding-Length Bound on CSP Queries and `consistent_mem_EXP` -/

private def maxArity {L : Language.{0, 0}} (v : Vocabulary L) : ℕ :=
  (List.finRange v.count).foldl (fun acc p => max acc (v.arity p)) 0

private theorem arity_le_maxArity_aux {L : Language.{0, 0}} (v : Vocabulary L)
    (l : List (Fin v.count)) (a : ℕ) :
    a ≤ l.foldl (fun acc p => max acc (v.arity p)) a ∧
    ∀ p ∈ l, v.arity p ≤ l.foldl (fun acc p => max acc (v.arity p)) a := by
  induction l generalizing a with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max a (v.arity q))
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    rintro p (rfl | hp)
    · exact (le_max_right _ _).trans h1
    · exact h2 p hp

private theorem arity_le_maxArity {L : Language.{0, 0}} (v : Vocabulary L) (p : Fin v.count) :
    v.arity p ≤ maxArity v :=
  (arity_le_maxArity_aux v (List.finRange v.count) 0).2 p (List.mem_finRange p)

private theorem length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  have h1 := Nat.size_eq_bits_len (n := n)
  have h2 := Nat.size_le_self n
  rw [encNat_apply]
  omega

private theorem length_encConstraint_le {L : Language.{0, 0}} (v : Vocabulary L)
    (c : Constraint L ℕ) {M : ℕ} (hM : ∀ j, c.args j ≤ M) :
    (encConstraint v c).length ≤ 2 * v.count + 1 + maxArity v * (2 * M + 1) := by
  rw [encConstraint_apply, length_encPair]
  dsimp only
  have h1 : (encNat (v.index ⟨c.arity, c.pred⟩)).length ≤ v.count :=
    (length_encNat_le_self _).trans (v.symbol.symm ⟨c.arity, c.pred⟩).isLt.le
  have h2 : (encList encNat (List.ofFn c.args)).length ≤ c.arity * (2 * M + 1) := by
    have hle := length_encList_le encNat (List.ofFn c.args) (b := M) fun x hx => by
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨j, rfl⟩
      exact (length_encNat_le_self _).trans (hM j)
    simpa only [List.length_ofFn] using hle
  have har : c.arity ≤ maxArity v := by
    let p := v.symbol.symm ⟨c.arity, c.pred⟩
    have hsym := v.symbol.apply_symm_apply ⟨c.arity, c.pred⟩
    have hEq : v.arity p = c.arity := congrArg Sigma.fst hsym
    rw [← hEq]
    exact arity_le_maxArity v p
  have h3 : c.arity * (2 * M + 1) ≤ maxArity v * (2 * M + 1) :=
    Nat.mul_le_mul_right _ har
  omega

private theorem length_encCS_le_of_bound {L : Language.{0, 0}} (v : Vocabulary L)
    (cs : FinConstraintSystem L) {Lmax M : ℕ}
    (hlen : cs.length ≤ Lmax) (hvar : ∀ c ∈ cs, ∀ j, c.args j ≤ M) :
    (encConstraintSystem v cs).length ≤
      Lmax * (2 * (2 * v.count + 1 + maxArity v * (2 * M + 1)) + 1) := by
  rw [encConstraintSystem_apply]
  have h1 := length_encList_le (encConstraint v) cs
    (b := 2 * v.count + 1 + maxArity v * (2 * M + 1))
    fun c hc => length_encConstraint_le v c (hvar c hc)
  exact h1.trans (Nat.mul_le_mul_right _ hlen)

/-- Polynomial-time computable unary upper bound on the bit length of any CSP query issued by
`typeElimPadded` on `T`. -/
private def csEncBound {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) : ℕ :=
  let Vmax := 2 * localVarCount T + aboxVarCount T + T.n + 1
  let Lmax := 2 * csBitLen v (localVarCount T) + csBitLen v (aboxVarCount T)
  Lmax * (2 * (2 * v.count + 1 + maxArity v * (2 * Vmax + 1)) + 1)

private theorem computableInPolyTime_csEncBound {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (csEncBound v) encOntTable encUnary := by
  unfold csEncBound
  have hV := computableInPolyTime_localVarCount
  have hVa := computableInPolyTime_aboxVarCount
  have hVmax : ComputableInPolyTime
      (fun T => 2 * localVarCount T + aboxVarCount T + T.n + 1) encOntTable encUnary :=
    unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hV) hVa)
      computableInPolyTime_ontTable_n) (const 1)
  have hLmax : ComputableInPolyTime
      (fun T => 2 * csBitLen v (localVarCount T) + csBitLen v (aboxVarCount T))
      encOntTable encUnary :=
    unary_add' (unary_mul' (const 2) ((computableInPolyTime_csBitLen v).comp hV))
      ((computableInPolyTime_csBitLen v).comp hVa)
  exact unary_mul' hLmax
    (unary_add' (unary_mul' (const 2)
      (unary_add' (const (2 * v.count + 1))
        (unary_mul' (const (maxArity v))
          (unary_add' (unary_mul' (const 2) hVmax) (const 1))))) (const 1))

private def padExp {L : Language.{0, 0}} (v : Vocabulary L) (c₁ c₂ k_csp : ℕ)
    (O : Ontology L) : ℕ :=
  let T := mkOntTable v O
  augBitLen v T + aboxBitLen v T + c₁ + c₂ + (csEncBound v T) ^ k_csp + 1

private theorem computableInPolyTime_padExp {L : Language.{0, 0}} (v : Vocabulary L)
    (c₁ c₂ k_csp : ℕ) :
    ComputableInPolyTime (padExp v c₁ c₂ k_csp) (encOntology v) encUnary := by
  unfold padExp
  have hT := computableInPolyTime_mkOntTable v
  exact unary_add'
    (unary_add'
      (unary_add'
        (unary_add'
          (unary_add' ((computableInPolyTime_augBitLen v).comp hT)
            ((computableInPolyTime_aboxBitLen v).comp hT))
          (const c₁))
        (const c₂))
      ((unary_pow k_csp).comp ((computableInPolyTime_csEncBound v).comp hT)))
    (const 1)

private theorem cs_time_le_two_pow_padExp {L : Language.{0, 0}} (v : Vocabulary L)
    (c₁ c₂ k_csp : ℕ) (O : Ontology L) {cs : FinConstraintSystem L}
    (hlen : (encConstraintSystem v cs).length ≤ csEncBound v (mkOntTable v O)) :
    c₁ * 2 ^ (encConstraintSystem v cs).length ^ k_csp + c₂ ≤
      2 ^ padExp v c₁ c₂ k_csp O := by
  let B := csEncBound v (mkOntTable v O)
  let M := c₁ + c₂ + B ^ k_csp
  have h1 : c₁ ≤ 2 ^ c₁ := Nat.lt_two_pow_self.le
  have h2 : c₂ ≤ 2 ^ c₂ := Nat.lt_two_pow_self.le
  have hpow : (encConstraintSystem v cs).length ^ k_csp ≤ B ^ k_csp :=
    Nat.pow_le_pow_left hlen k_csp
  have hA : c₁ * 2 ^ (encConstraintSystem v cs).length ^ k_csp ≤ 2 ^ M := by
    calc c₁ * 2 ^ (encConstraintSystem v cs).length ^ k_csp
        ≤ 2 ^ c₁ * 2 ^ B ^ k_csp :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) hpow)
      _ = 2 ^ (c₁ + B ^ k_csp) := (Nat.pow_add 2 c₁ _).symm
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : c₂ ≤ 2 ^ M :=
    h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hM : M + 1 ≤ padExp v c₁ c₂ k_csp O := by
    dsimp only [M, B, padExp]
    omega
  calc c₁ * 2 ^ (encConstraintSystem v cs).length ^ k_csp + c₂
      ≤ 2 ^ M + 2 ^ M := Nat.add_le_add hA hB
    _ = 2 ^ (M + 1) := by rw [← two_mul, pow_succ']
    _ ≤ 2 ^ padExp v c₁ c₂ k_csp O := Nat.pow_le_pow_right (by norm_num) hM

/-- **EXPTIME Upper Bound (`thm:consistency-exptime`, upper bound, `main.tex:612-670`)**:
ontology consistency in $\mathcal{ALC}(\mathfrak{D})$ belongs to `EXP` for every
$\textsc{ExpTime}$-$\omega$-admissible concrete domain $\mathfrak{D}$. -/
theorem consistent_mem_EXP {L : Language.{0, 0}} (v : Vocabulary L)
    (D : Type*) [L.Structure D] (hdom : IsExpTimeOmegaAdmissible v D) :
    Consistent D ∈ EXP (encOntology v) := by
  have : Nonempty D := hdom.sig.nonemptyDomain
  obtain ⟨k_csp, c₁, c₂, s, k, State, hFin, tm, htm⟩ := mem_EXP_iff.mp hdom.cspMemEXP
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Universal.Desc := Universal.desc eS Universal.eBit tm
  have horacle : ∀ (cs : FinConstraintSystem L) (pad : ℕ),
      c₁ * 2 ^ (encConstraintSystem v cs).length ^ k_csp + c₂ ≤ pad →
      (cspOracle v d pad cs = true ↔ cs.toSet.Satisfiable D) := by
    intro cs pad hpad
    have hcomp := htm cs
    obtain ⟨p, hhead, hhalt, hout, hplen, _⟩ :=
      (MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath (tm := tm)).mp hcomp
    have hrunP : tm.runFrom (tm.initCfg (encConstraintSystem v cs)) p.length = p.last := by
      rw [← hhead, MultiTapeTM.runPath_last_eq_runFrom]
    have hhaltP : (tm.runFrom (tm.initCfg (encConstraintSystem v cs)) p.length).Halted :=
      hrunP ▸ hhalt
    have hrunPad : tm.runFrom (tm.initCfg (encConstraintSystem v cs)) pad = p.last := by
      rw [MultiTapeTM.runFrom_eq_of_halt tm _ (hplen.trans hpad) hhaltP, hrunP]
    have huniv : Universal.universal (d, (encConstraintSystem v cs).map Universal.eBit, pad) =
        ([Universal.eBit (MultiTapeTM.indicator (CSP D) cs)], true) := by
      rw [Universal.universal_desc eS Universal.eBit tm (encConstraintSystem v cs) pad, hrunPad,
        hout]
      simp only [Cfg.Halted] at hhalt ⊢
      simp [hhalt]
    unfold cspOracle
    rw [huniv]
    simp only [beq_iff_eq, Prod.mk.injEq, List.cons.injEq, and_true,
      Universal.eBit.injective.eq_iff]
    classical
    simp only [MultiTapeTM.indicator, mem_CSP_iff]
    by_cases hs : cs.toSet.Satisfiable D <;> simp [hs]
  let A_pad : Set (Ontology L) :=
    {O | typeElimPadded v d (O, 2 ^ padExp v c₁ c₂ k_csp O) = true}
  have hApad_mem : A_pad ∈ EXP (encOntology v) :=
    setOf_mem_EXP_of_computableInPolyTime_pad
      (computableInPolyTime_typeElimPadded v d) (computableInPolyTime_padExp v c₁ c₂ k_csp)
  have hApad_iff : ∀ O : Ontology L, O ∈ A_pad ↔ TypeElimAccepts O D (O.nO v) := by
    intro O
    let T := mkOntTable v O
    let pad := 2 ^ padExp v c₁ c₂ k_csp O
    change typeElimPadded v d (O, pad) = true ↔ TypeElimAccepts O D (O.nO v)
    have hpadAug : 2 ^ augBitLen v T ≤ pad :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp only [T, padExp]; omega)
    have hpadABox : 2 ^ aboxBitLen v T ≤ pad :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp only [T, padExp]; omega)
    apply typeElimPadded_eq_true_iff v O hdom.sig.noNullary d pad hpadAug hpadABox
    · intro bs _
      apply horacle
      apply cs_time_le_two_pow_padExp
      apply length_encCS_le_of_bound v _
        (Lmax := 2 * csBitLen v (localVarCount T) + csBitLen v (aboxVarCount T))
        (M := 2 * localVarCount T + aboxVarCount T + T.n + 1)
      · exact (length_csListOfBits_le v _ _).trans (by dsimp only [T]; omega)
      · intro c hc j
        have hv := var_lt_of_mem_csListOfBits v (localVarCount T) (augCSBits T bs)
          (ConstraintSystem.mem_vars_iff.mpr ⟨c, FinConstraintSystem.mem_toSet.mpr hc, j, rfl⟩)
        omega
    · intro i bs₁ bs₂ _ _
      apply horacle
      apply cs_time_le_two_pow_padExp
      apply length_encCS_le_of_bound v _
        (Lmax := 2 * csBitLen v (localVarCount T) + csBitLen v (aboxVarCount T))
        (M := 2 * localVarCount T + aboxVarCount T + T.n + 1)
      · have h1 := length_mergeCSList_le v T i.val (augCSBits T bs₁) (augCSBits T bs₂)
        dsimp only [T] at h1 ⊢
        omega
      · intro c hc j
        have hi : i.val < T.n := by simp [T, mkOntTable_n]
        have hv := var_le_of_mem_mergeCSList v T hi (augCSBits T bs₁) (augCSBits T bs₂) hc j
        dsimp only [T] at hv ⊢
        omega
    · intro ab _
      apply horacle
      apply cs_time_le_two_pow_padExp
      apply length_encCS_le_of_bound v _
        (Lmax := 2 * csBitLen v (localVarCount T) + csBitLen v (aboxVarCount T))
        (M := 2 * localVarCount T + aboxVarCount T + T.n + 1)
      · exact (length_csListOfBits_le v _ _).trans (by dsimp only [T]; omega)
      · intro c hc j
        have hv := var_lt_of_mem_csListOfBits v (aboxVarCount T) (aboxCSBits v T ab)
          (ConstraintSystem.mem_vars_iff.mpr ⟨c, FinConstraintSystem.mem_toSet.mpr hc, j, rfl⟩)
        omega
  have hred : PolyTimeReducible (encOntology v) (encOntology v) (Consistent D) A_pad := by
    refine ⟨normalizeOntology v, computableInPolyTime_normalizeOntology v, fun O => ?_⟩
    rw [hApad_iff]
    have hcons_norm : normalizeOntology v O ∈ Consistent D ↔ O ∈ Consistent D := by
      simp only [mem_consistent_iff]
      exact exists_congr fun I =>
        modelsOntology_normalizeOntology_iff v hdom.sig hdom.patchwork.jepd I O
    constructor
    · intro hcons
      exact lemma_completeness v (normalizeOntology v O) hdom.sig hdom.patchwork.jepd
        (hcons_norm.mpr hcons)
    · intro hacc
      exact hcons_norm.mp
        (lemma_soundness (isNormalized_normalizeOntology v O) hdom.toIsOmegaAdmissible hacc)
  exact hred.mem_EXP hApad_mem

end Papers.arxiv_2405_19096
