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

public import Papers.arxiv_2411_00946.CircuitCombinators
public import Papers.arxiv_2411_00946.ComplexityClasses
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Randomized and Quantum Reductions, Schöning's `BP`-Operator, and the `BQ`-Operator

Formalization of Section 3 of Buhrman–Le Gall–Weggemans (`arXiv:2411.00946`):

* Randomized reductions (`def:randred`, `RandReducible`), majority reducibility
  (`MajorityReducible`, `ClosedUnderMajority`), and Schöning's `BP`-operator (`def:BP` /
  `def:BP_alt`, `BPOp`, `BPOpComplete`, `prop:prop_BP`).
* Quantum reductions (`QuantumReducible`, `QuantumReducibleWithOracle`) and the `BQ`-operator
  (`def:BQ` / `def:BQ_alt`, `BQOp`, `BQOpWithOracle`, `BQOpComplete`); amplification and
  structural properties of `BQ` are established in `BQOperator` and `BQOracleContainment`.

## Main definitions

* `Papers.arxiv_2411_00946.RandReducible`, `MajorityReducible`, `ClosedUnderMajority`
* `Papers.arxiv_2411_00946.BPOp`, `BPOpComplete`, `BPPWithPromiseOracle`
* `Papers.arxiv_2411_00946.QuantumReducible`, `QuantumReducibleWithOracle`
* `Papers.arxiv_2411_00946.BQOp`, `BQOpWithOracle`, `BQOpComplete`

## Main results

* `Papers.arxiv_2411_00946.closedUnderMajority_PromiseP`, `.closedUnderMajority_PromiseNP`
* `Papers.arxiv_2411_00946.BPOp_PromiseP`, `.BPOp_mono`, `.BPOp_BPOp`,
  `.BPOp_subset_BPPWithPromiseOracle` (`prop:prop_BP`)
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Randomized Reductions, Majority Reducibility, and the `BP`-Operator -/

private theorem eval_poly_mono (p : Polynomial ℕ) : Monotone (fun n => p.eval n) := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.eval_add]
    dsimp only at hp₁ hp₂ ⊢
    omega
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

/-- **Randomized reduction** `A ≤_r B` (`def:randred`, `main.tex:289-297`): a polynomial-time
randomized map `M(x, z)` (with `z ∈ {0, 1}^{p(|x|)}` uniform) maps `A.yes` into `B.yes` and
`A.no` into `B.no`, each with probability at least `2 / 3`. -/
@[expose] def RandReducible (A B : PromiseProblem (List Bool)) : Prop :=
  let _ := Classical.decPred (· ∈ B.yes)
  let _ := Classical.decPred (· ∈ B.no)
  ∃ (p : Polynomial ℕ) (M : List Bool × List Bool → List Bool),
    ComputableInPolyTime M (encPair encBits encBits) encBits ∧
    (∀ x ∈ A.yes, 2 * 2 ^ p.eval x.length ≤
      3 * (Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
        M (x, List.ofFn z) ∈ B.yes).card) ∧
    (∀ x ∈ A.no, 2 * 2 ^ p.eval x.length ≤
      3 * (Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
        M (x, List.ofFn z) ∈ B.no).card)

/-- **Majority reducibility** `A ≤_maj^p B` (`main.tex:324-328`): a polynomial-time function
`f : x ↦ [y₁, …, y_k]` maps yes-instances (resp. no-instances) of `A` to lists in which strictly
more than `k / 2` entries belong to `B.yes` (resp. `B.no`). -/
@[expose] def MajorityReducible (A B : PromiseProblem (List Bool)) : Prop :=
  let _ := Classical.decPred (· ∈ B.yes)
  let _ := Classical.decPred (· ∈ B.no)
  ∃ f : List Bool → List (List Bool),
    ComputableInPolyTime f encBits (encList encBits) ∧
    (∀ x ∈ A.yes, (f x).length <
      2 * (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.yes).card) ∧
    (∀ x ∈ A.no, (f x).length <
      2 * (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.no).card)

/-- A class `C` of promise problems is **closed under majority reducibility** (`main.tex:330`). -/
@[expose] def ClosedUnderMajority (C : Set (PromiseProblem (List Bool))) : Prop :=
  ∀ A B, MajorityReducible A B → B ∈ C → A ∈ C

/-- Every deterministic polynomial-time reduction is a 1-element majority reduction. -/
theorem MajorityReducible.of_polyTimeReducible {A B : PromiseProblem (List Bool)}
    (h : PromiseProblem.PolyTimeReducible encBits encBits A B) :
    MajorityReducible A B := by
  classical
  obtain ⟨g, hg, hyes, hno⟩ := h
  refine ⟨fun x => [g x],
    (ComputableInPolyTime.cons encBits).comp (hg.prod (.const [])), ?_, ?_⟩
  · intro x hx
    simp [hyes hx]
  · intro x hx
    simp [hno hx]

/-- Closure under majority reducibility implies closure under deterministic polynomial-time
reductions. -/
theorem ClosedUnderMajority.mem_of_polyTimeReducible {C : Set (PromiseProblem (List Bool))}
    (hC : ClosedUnderMajority C) {A B : PromiseProblem (List Bool)}
    (hred : PromiseProblem.PolyTimeReducible encBits encBits A B) (hB : B ∈ C) : A ∈ C :=
  hC A B (MajorityReducible.of_polyTimeReducible hred) hB

/-- `PromiseP encBits` is closed under majority reducibility. -/
theorem closedUnderMajority_PromiseP : ClosedUnderMajority (PromiseP encBits) := by
  classical
  rintro A B ⟨f, hf, hyes, hno⟩ hB
  obtain ⟨g, hg, hgyes, hgno⟩ := mem_PromiseP_iff.mp hB
  let dec (x : List Bool) : Bool :=
    decide ((f x).length < 2 * ((f x).filter g).length)
  have hdec : ComputableInPolyTime dec encBits encBool := by
    have hlen : ComputableInPolyTime (fun x => (f x).length) encBits encUnary :=
      (ComputableInPolyTime.length encBits).comp hf
    have hfilt : ComputableInPolyTime (fun x => ((f x).filter g).length) encBits encUnary :=
      (ComputableInPolyTime.length encBits).comp ((ComputableInPolyTime.filter hg).comp hf)
    have h2 : ComputableInPolyTime (fun x => 2 * ((f x).filter g).length) encBits encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) hfilt
    exact ComputableInPolyTime.unary_lt' hlen h2
  have hcount_eq (l : List (List Bool)) :
      (l.filter g).length = (Finset.univ.filter fun i : Fin l.length => g l[i] = true).card := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.filter_cons]
      have hcard : (Finset.univ.filter fun i : Fin (a :: l).length => g (a :: l)[i] = true).card =
          (if g a = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin l.length => g l[i] = true).card := by
        rw [Finset.card_filter, Finset.card_filter]
        simp only [List.length_cons, Fin.sum_univ_succ]
        congr 1
      rw [hcard, ← ih]
      cases g a <;> simp [add_comm]
  refine mem_PromiseP_iff.mpr ⟨dec, hdec, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [dec, decide_eq_true_eq, hcount_eq]
    have hsub : (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.yes) ⊆
        Finset.univ.filter fun i : Fin (f x).length => g (f x)[i] = true := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, hgyes _ (mem_filter.mp hi).2⟩
    exact (hyes x hx).trans_le (Nat.mul_le_mul_left 2 (card_le_card hsub))
  · simp only [dec, decide_eq_false_iff_not, not_lt, hcount_eq]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (f x).length => g (f x)[i] = true)
        (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.no) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (mem_filter.mp hi1).2
      have h2 := hgno _ (mem_filter.mp hi2).2
      rw [h2] at h1; exact Bool.false_ne_true h1
    have hsum : (Finset.univ.filter fun i : Fin (f x).length => g (f x)[i] = true).card +
        (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.no).card ≤ (f x).length := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hmaj := hno x hx
    omega

/-- `PromiseNP encBits` is closed under majority reducibility. -/
theorem closedUnderMajority_PromiseNP : ClosedUnderMajority (PromiseNP encBits) := by
  classical
  rintro A B ⟨f, hf, hyes, hno⟩ hB
  obtain ⟨pB, VB, hVB, hB_yes, hB_no⟩ := mem_PromiseNP_iff.mp hB
  obtain ⟨cK, dK, hK⟩ :=
    ((ComputableInPolyTime.length encBits).comp hf).polyBounded_length.exists_le
  obtain ⟨cL, dL, hL⟩ := hf.polyBounded_length.exists_le
  let K (n : ℕ) : ℕ := cK * (n + 1) ^ dK
  let L (n : ℕ) : ℕ := cL * (n + 1) ^ dL
  let pA : Polynomial ℕ :=
    (Polynomial.C cK * (Polynomial.X + 1) ^ dK) *
      pB.comp (Polynomial.C cL * (Polynomial.X + 1) ^ dL)
  have hpB_mono : Monotone (fun m => pB.eval m) := eval_poly_mono pB
  have hK_ge (x : List Bool) : (f x).length ≤ K x.length := by
    have := hK x
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate, encBits_apply]
      using this
  have hL_ge (x : List Bool) {y : List Bool} (hy : y ∈ f x) : y.length ≤ L x.length := by
    have h1 := hL x
    simp only [encBits_apply] at h1
    have h2 : y.length ≤ (encList encBits (f x)).length := by
      have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := fun z => (frame z).length) hy)
      have hlen_eq : (encList encBits (f x)).length =
          ((f x).map fun z => (frame z).length).sum := by
        induction f x with
        | nil => rfl
        | cons a tl ih => simp [encList_cons, ih]
      rw [hlen_eq]
      have hfr : y.length ≤ (frame y).length := by rw [length_frame]; omega
      exact hfr.trans hmem
    exact h2.trans h1
  let blockLen (n : ℕ) : ℕ := pB.eval (L n)
  let V (p : List Bool × List Bool) : Bool :=
    let bl := blockLen p.1.length
    let cnt := ((f p.1).zipIdx.filter fun q =>
      let y := q.1
      let i := q.2
      let w := (p.2.drop (i * bl)).take (pB.eval y.length)
      VB (y, w)).length
    decide ((f p.1).length < 2 * cnt)
  have hV_pt : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    have hx_len : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.length encBool).comp
        (ComputableInPolyTime.bitsToList.comp (.fst _ _))
    have hL_pt : ComputableInPolyTime (fun n => L n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (.const cL)
        ((ComputableInPolyTime.unary_pow dL).comp
          (ComputableInPolyTime.unary_add' .id' (.const 1)))
    have hbl_pt : ComputableInPolyTime (fun p : List Bool × List Bool => blockLen p.1.length)
        (encPair encBits encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval pB).comp hL_pt).comp hx_len
    have hfx : ComputableInPolyTime (fun p : List Bool × List Bool => f p.1)
        (encPair encBits encBits) (encList encBits) := hf.comp (.fst _ _)
    have hzip : ComputableInPolyTime (fun p : List Bool × List Bool => (f p.1).zipIdx)
        (encPair encBits encBits) (encList (encPair encBits encUnary)) :=
      (ComputableInPolyTime.zipIdx encBits).comp hfx
    have htest : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × (List Bool × ℕ) =>
          VB (q.2.1, (q.1.2.drop (q.2.2 * blockLen q.1.1.length)).take (pB.eval q.2.1.length)))
        (encPair (encPair encBits encBits) (encPair encBits encUnary)) encBool := by
      have hw_drop : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × (List Bool × ℕ) =>
            q.1.2.drop (q.2.2 * blockLen q.1.1.length))
          (encPair (encPair encBits encBits) (encPair encBits encUnary)) encBits :=
        ComputableInPolyTime.bitsDropWithInput
          ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
          (ComputableInPolyTime.unary_mul'
            ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
            (hbl_pt.comp (.fst _ _)))
      have hy : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × (List Bool × ℕ) => q.2.1)
          (encPair (encPair encBits encBits) (encPair encBits encUnary)) encBits :=
        (ComputableInPolyTime.fst _ _).comp (.snd _ _)
      have hy_len : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × (List Bool × ℕ) => pB.eval q.2.1.length)
          (encPair (encPair encBits encBits) (encPair encBits encUnary)) encUnary :=
        (ComputableInPolyTime.unary_eval pB).comp
          ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hy))
      have hw : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × (List Bool × ℕ) =>
            (q.1.2.drop (q.2.2 * blockLen q.1.1.length)).take (pB.eval q.2.1.length))
          (encPair (encPair encBits encBits) (encPair encBits encUnary)) encBits :=
        ComputableInPolyTime.bitsTakeWithInput hw_drop hy_len
      exact hVB.comp (hy.prod hw)
    have hcnt : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          ((f p.1).zipIdx.filter fun q =>
            VB (q.1, (p.2.drop (q.2 * blockLen p.1.length)).take (pB.eval q.1.length))).length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.length (encPair encBits encUnary)).comp
        (ComputableInPolyTime.filterWithInput hzip htest)
    exact ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.length encBits).comp hfx)
      (ComputableInPolyTime.unary_mul' (.const 2) hcnt)
  have hcnt_card (x w : List Bool) :
      ((f x).zipIdx.filter fun q =>
        VB (q.1, (w.drop (q.2 * blockLen x.length)).take (pB.eval q.1.length))).length =
      (Finset.univ.filter fun i : Fin (f x).length =>
        VB ((f x)[i], (w.drop (i.1 * blockLen x.length)).take (pB.eval (f x)[i].length)) =
          true).card := by
    have haux : ∀ (l : List (List Bool)) (base : ℕ) (P : List Bool → ℕ → Bool),
        ((l.zipIdx base).filter fun q => P q.1 q.2).length =
        (Finset.univ.filter fun i : Fin l.length => P l[i] (base + i.1) = true).card := by
      intro l
      induction l with
      | nil => intro base P; simp
      | cons a l ih =>
        intro base P
        rw [List.zipIdx_cons, List.filter_cons]
        have hcard : (Finset.univ.filter fun i : Fin (a :: l).length =>
            P (a :: l)[i] (base + i.1) = true).card =
            (if P a base = true then 1 else 0) +
              (Finset.univ.filter fun i : Fin l.length =>
                P l[i] ((base + 1) + i.1) = true).card := by
          rw [Finset.card_filter, Finset.card_filter]
          simp only [List.length_cons, Fin.sum_univ_succ]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          have h1 : (a :: l)[i.succ] = l[i] := rfl
          have h2 : base + (i.succ : ℕ) = base + 1 + i.1 := by simp; omega
          rw [h1, h2]
        rw [hcard, ← ih (base + 1) P]
        cases P a base <;> simp [add_comm]
    simpa only [Nat.zero_add] using haux (f x) 0 (fun y i =>
      VB (y, (w.drop (i * blockLen x.length)).take (pB.eval y.length)))
  refine mem_PromiseNP_iff.mpr ⟨pA, V, hV_pt, fun x hx => ?_, fun x hx w hw => ?_⟩
  · let bl := blockLen x.length
    have hex_i (i : Fin (f x).length) :
        ∃ wi : List Bool, wi.length = bl ∧
          ((f x)[i] ∈ B.yes → VB ((f x)[i], wi.take (pB.eval (f x)[i].length)) = true) := by
      by_cases hy : (f x)[i] ∈ B.yes
      · obtain ⟨w₀, hw₀, hacc⟩ := hB_yes _ hy
        simp only [encBits_apply] at hw₀
        have hle : pB.eval (f x)[i].length ≤ bl := hpB_mono (hL_ge x (List.getElem_mem i.2))
        refine ⟨w₀ ++ List.replicate (bl - w₀.length) false,
          by simp only [List.length_append, List.length_replicate, hw₀]; omega, fun _ => ?_⟩
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        exact hacc
      · exact ⟨List.replicate bl false, List.length_replicate, fun h => absurd h hy⟩
    choose ws hws_len hws_acc using hex_i
    let flat := ((List.finRange (f x).length).map ws).flatten
    have hflat_len : flat.length = (f x).length * bl := by
      simp [flat, List.length_flatten, List.map_map, Function.comp_def, hws_len]
    have hflat_le : flat.length ≤ pA.eval x.length := by
      have hpA : pA.eval x.length = K x.length * bl := by
        simp [pA, K, L, bl, blockLen, Polynomial.eval_comp]
      rw [hpA, hflat_len]
      exact Nat.mul_le_mul_right bl (hK_ge x)
    let w := flat ++ List.replicate (pA.eval x.length - flat.length) false
    have hw_len : w.length = pA.eval x.length := by
      simp only [w, List.length_append, List.length_replicate]; omega
    have hslice (i : Fin (f x).length) : (w.drop (i.1 * bl)).take bl = ws i := by
      have hsplit : flat = ((List.finRange (f x).length).take i.1 |>.map ws).flatten ++ ws i ++
          ((List.finRange (f x).length).drop (i.1 + 1) |>.map ws).flatten := by
        have hfr : List.finRange (f x).length =
            (List.finRange (f x).length).take i.1 ++ i ::
              (List.finRange (f x).length).drop (i.1 + 1) := by
          conv_lhs => rw [← List.take_append_drop i.1 (List.finRange (f x).length)]
          congr 1
          rw [List.drop_eq_getElem_cons (by simp)]
          simp
        dsimp only [flat]
        conv_lhs => rw [hfr]
        simp [List.append_assoc]
      have hpre_len : (((List.finRange (f x).length).take i.1).map ws).flatten.length =
          i.1 * bl := by
        simp [List.length_flatten, List.map_map, Function.comp_def, hws_len]
      dsimp only [w]
      rw [hsplit, List.append_assoc, List.append_assoc, List.drop_append, hpre_len, Nat.sub_self,
        List.drop_zero, List.drop_eq_nil_of_le hpre_len.le, List.nil_append,
        List.take_append_of_le_length (by rw [hws_len]), List.take_of_length_le (hws_len i).le]
    refine ⟨w, hw_len, ?_⟩
    simp only [V, decide_eq_true_eq, hcnt_card]
    have hsub : (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.yes) ⊆
        Finset.univ.filter fun i : Fin (f x).length =>
          VB ((f x)[i], (w.drop (i.1 * blockLen x.length)).take
            (pB.eval (f x)[i].length)) = true := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hle : pB.eval (f x)[i].length ≤ bl := hpB_mono (hL_ge x (List.getElem_mem i.2))
      have htake : (w.drop (i.1 * bl)).take (pB.eval (f x)[i].length) =
          (ws i).take (pB.eval (f x)[i].length) := by
        rw [← hslice i, List.take_take, Nat.min_eq_left hle]
      rw [show blockLen x.length = bl from rfl, htake]
      exact hws_acc i (mem_filter.mp hi).2
    exact (hyes x hx).trans_le (Nat.mul_le_mul_left 2 (card_le_card hsub))
  · simp only [encBits_apply] at hw
    simp only [V, decide_eq_false_iff_not, not_lt, hcnt_card]
    have hpA : pA.eval x.length = K x.length * blockLen x.length := by
      simp [pA, K, L, blockLen, Polynomial.eval_comp]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (f x).length =>
          VB ((f x)[i], (w.drop (i.1 * blockLen x.length)).take (pB.eval (f x)[i].length)) = true)
        (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.no) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (mem_filter.mp hi1).2
      have hno_i := (mem_filter.mp hi2).2
      have hle : pB.eval (f x)[i].length ≤ blockLen x.length :=
        hpB_mono (hL_ge x (List.getElem_mem i.2))
      have hiK : i.1 + 1 ≤ K x.length := by have := hK_ge x; omega
      have hmul : (i.1 + 1) * blockLen x.length ≤ w.length := by
        rw [hw, hpA]; exact Nat.mul_le_mul_right _ hiK
      have hsub_len : ((w.drop (i.1 * blockLen x.length)).take (pB.eval (f x)[i].length)).length =
          pB.eval (f x)[i].length := by
        rw [List.length_take, List.length_drop, Nat.min_eq_left]
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have h2 := hB_no _ hno_i _ hsub_len
      rw [h2] at h1; exact Bool.false_ne_true h1
    have hsum : (Finset.univ.filter fun i : Fin (f x).length =>
          VB ((f x)[i], (w.drop (i.1 * blockLen x.length)).take
            (pB.eval (f x)[i].length)) = true).card +
        (Finset.univ.filter fun i : Fin (f x).length => (f x)[i] ∈ B.no).card ≤ (f x).length := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hmaj := hno x hx
    omega

/-- **Schöning's `BP`-operator** (`def:BP_alt`, `main.tex:312-320`): `A ∈ BP · C` iff there exist
`B ∈ C` and a polynomial `p` such that for uniformly random `z ∈ {0, 1}^{p(|x|)}`,
`encPair (x, z) ∈ B.yes` (resp. `B.no`) with probability `≥ 2 / 3`. -/
@[expose] def BPOp (C : Set (PromiseProblem (List Bool))) : Set (PromiseProblem (List Bool)) :=
  {A | ∃ B ∈ C, ∃ p : Polynomial ℕ,
    let _ := Classical.decPred (· ∈ B.yes)
    let _ := Classical.decPred (· ∈ B.no)
    (∀ x ∈ A.yes, 2 * 2 ^ p.eval x.length ≤
      3 * (Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
        encPair encBits encBits (x, List.ofFn z) ∈ B.yes).card) ∧
    (∀ x ∈ A.no, 2 * 2 ^ p.eval x.length ≤
      3 * (Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
        encPair encBits encBits (x, List.ofFn z) ∈ B.no).card)}

/-- Complete-problem formulation of `BP · C` (`def:BP`, `main.tex:303-309`). -/
@[expose] def BPOpComplete (B : PromiseProblem (List Bool)) : Set (PromiseProblem (List Bool)) :=
  {A | RandReducible A B}

/-- When `B ∈ C` is `≤_p`-complete for `C` and `C` is closed under `≤_p`, the two definitions
`def:BP` and `def:BP_alt` coincide (`main.tex:322`). -/
theorem BPOp_eq_BPOpComplete {C : Set (PromiseProblem (List Bool))}
    {B : PromiseProblem (List Bool)} (hB : B ∈ C)
    (hcomp : ∀ B' ∈ C, PromiseProblem.PolyTimeReducible encBits encBits B' B)
    (hclosed : ∀ A' B', PromiseProblem.PolyTimeReducible encBits encBits A' B' → B' ∈ C → A' ∈ C) :
    BPOp C = BPOpComplete B := by
  classical
  ext A
  simp only [BPOp, BPOpComplete, RandReducible, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B', hB', p, hyes, hno⟩
    obtain ⟨g, hg, hgyes, hgno⟩ := hcomp B' hB'
    refine ⟨p, fun q => g (encPair encBits encBits q),
      hg.comp (ComputableInPolyTime.of_eq fun _ => rfl), ?_, ?_⟩
    · intro x hx
      refine (hyes x hx).trans (Nat.mul_le_mul_left 3 (card_le_card fun z hz => ?_))
      exact mem_filter.mpr ⟨mem_univ _, hgyes (mem_filter.mp hz).2⟩
    · intro x hx
      refine (hno x hx).trans (Nat.mul_le_mul_left 3 (card_le_card fun z hz => ?_))
      exact mem_filter.mpr ⟨mem_univ _, hgno (mem_filter.mp hz).2⟩
  · rintro ⟨p, M, hM, hyes, hno⟩
    let B' : PromiseProblem (List Bool) := {
      yes := {w | M ((Decoder.pair Decoder.bits Decoder.bits).decode w) ∈ B.yes}
      no := {w | M ((Decoder.pair Decoder.bits Decoder.bits).decode w) ∈ B.no}
      disjoint := Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp B.disjoint h1 h2
    }
    have hB' : B' ∈ C := hclosed B' B
      ⟨fun w => M ((Decoder.pair Decoder.bits Decoder.bits).decode w),
        hM.comp (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime,
        fun _ h => h, fun _ h => h⟩ hB
    refine ⟨B', hB', p, ?_, ?_⟩
    · intro x hx
      simpa only [B', Set.mem_ofPred_eq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        using hyes x hx
    · intro x hx
      simpa only [B', Set.mem_ofPred_eq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        using hno x hx

/-- **`BP · PromiseP = PromiseBPP`** (`main.tex:322`). -/
theorem BPOp_PromiseP : BPOp (PromiseP encBits) = PromiseBPP encBits := by
  classical
  ext A
  rw [mem_PromiseBPP_iff]
  simp only [BPOp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨B, hB, p, hyes, hno⟩
    obtain ⟨f, hf, hfyes, hfno⟩ := mem_PromiseP_iff.mp hB
    refine ⟨p, fun q => f (encPair encBits encBits q),
      hf.comp (ComputableInPolyTime.of_eq fun _ => rfl), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · refine (hyes x hx).trans (Nat.mul_le_mul_left 3 (card_le_card fun z hz => ?_))
      exact mem_filter.mpr ⟨mem_univ _, hfyes _ (mem_filter.mp hz).2⟩
    · refine (hno x hx).trans (Nat.mul_le_mul_left 3 (card_le_card fun z hz => ?_))
      exact mem_filter.mpr ⟨mem_univ _, hfno _ (mem_filter.mp hz).2⟩
  · rintro ⟨p, V, hV, hA⟩
    let B : PromiseProblem (List Bool) :=
      PromiseProblem.ofSet {w | V ((Decoder.pair Decoder.bits Decoder.bits).decode w) = true}
    have hB : B ∈ PromiseP encBits :=
      mem_PromiseP_iff.mpr
        ⟨fun w => V ((Decoder.pair Decoder.bits Decoder.bits).decode w),
          hV.comp (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime,
          fun _ h => h, fun _ h => Bool.eq_false_iff.mpr h⟩
    refine ⟨B, hB, p, fun x hx => ?_, fun x hx => ?_⟩
    · have h : 2 * 2 ^ p.eval x.length ≤
          3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            V (x, List.ofFn r) = true).card := (hA x).1 hx
      refine h.trans_eq (congrArg (3 * ·) ?_)
      congr 1; ext z
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, B, PromiseProblem.ofSet, Set.mem_ofPred_eq,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · have h : 2 * 2 ^ p.eval x.length ≤
          3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            V (x, List.ofFn r) = false).card := (hA x).2 hx
      refine h.trans_eq (congrArg (3 * ·) ?_)
      congr 1; ext z
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, B, PromiseProblem.ofSet, Set.mem_compl_iff,
        Set.mem_ofPred_eq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
        Bool.eq_false_iff]

/-- **`BPP^C`** for a promise class `C` (`prop:prop_BP` (iii)): a single randomized polynomial-time
oracle program solves `A` against EVERY oracle language separating some `B ∈ C`. -/
@[expose] def BPPWithPromiseOracle (C : Set (PromiseProblem (List Bool))) :
    Set (PromiseProblem (List Bool)) :=
  {A | ∃ B ∈ C, ∃ p : Polynomial ℕ,
    PolyTimeOracleProgram (encPair encBits encBits) encBool
      (fun O => B.yes ⊆ O ∧ Disjoint O B.no)
      (fun V => ∀ x, (x ∈ A.yes → 2 * 2 ^ p.eval x.length ≤ 3 * acceptCount V x (p.eval x.length)) ∧
        (x ∈ A.no → 2 * 2 ^ p.eval x.length ≤
          3 * (Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
            V (x, List.ofFn z) = false).card))}

/-- **`prop:prop_BP` (i)**: `BP` is monotone. -/
theorem BPOp_mono {C D : Set (PromiseProblem (List Bool))} (h : C ⊆ D) : BPOp C ⊆ BPOp D :=
  fun _ ⟨B, hB, p, hyes, hno⟩ => ⟨B, h hB, p, hyes, hno⟩

/-- **`prop:prop_BP` (iii)**: `BP · C ⊆ BPP^C`. -/
theorem BPOp_subset_BPPWithPromiseOracle (C : Set (PromiseProblem (List Bool))) :
    BPOp C ⊆ BPPWithPromiseOracle C := by
  classical
  rintro A ⟨B, hB, p, hyes, hno⟩
  refine ⟨B, hB, p, PolyTimeOracleProgram.of_query
    (req := fun q : List Bool × List Bool => encPair encBits encBits q)
    (ComputableInPolyTime.of_eq fun _ => rfl) fun O ⟨hOyes, hOno⟩ x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine (hyes x hx).trans (Nat.mul_le_mul_left 3 (card_le_card fun z hz => ?_))
    exact mem_filter.mpr ⟨mem_univ _, decide_eq_true (hOyes (mem_filter.mp hz).2)⟩
  · refine (hno x hx).trans (Nat.mul_le_mul_left 3 (card_le_card fun z hz => ?_))
    exact mem_filter.mpr ⟨mem_univ _, decide_eq_false
      (Set.disjoint_right.mp hOno (mem_filter.mp hz).2)⟩

private theorem card_filter_maj_of_equiv {α : Type*} [Fintype α] {M k : ℕ}
    (e : α ≃ (Fin M → Bool)) (L : (Fin M → Bool) → List (List Bool))
    (f : α → Fin k → List Bool) (T : Set (List Bool)) [DecidablePred (· ∈ T)]
    (hlen : ∀ v, (L (e v)).length = k)
    (hget : ∀ v (i : Fin k), (L (e v))[i.1]'(by rw [hlen v]; exact i.2) = f v i) :
    (Finset.univ.filter fun z : Fin M → Bool =>
        (L z).length <
          2 * (Finset.univ.filter fun i : Fin (L z).length => (L z)[i] ∈ T).card).card =
      (Finset.univ.filter fun v : α =>
        k < 2 * (Finset.univ.filter fun i : Fin k => f v i ∈ T).card).card := by
  have hcnt (v : α) :
      (Finset.univ.filter fun i : Fin (L (e v)).length => (L (e v))[i] ∈ T).card =
        (Finset.univ.filter fun i : Fin k => f v i ∈ T).card := by
    refine Finset.card_bij (fun i _ => i.cast (hlen v)) ?_ ?_ ?_
    · intro i hi
      have hm : (L (e v))[i.1]'i.2 ∈ T := (mem_filter.mp hi).2
      have hg := hget v (i.cast (hlen v))
      change (L (e v))[i.1]'_ = _ at hg
      rw [hg] at hm
      exact mem_filter.mpr ⟨mem_univ _, hm⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      refine ⟨i.cast (hlen v).symm, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext; rfl⟩
      have hm := (mem_filter.mp hi).2
      rw [← hget v i] at hm
      exact hm
  refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
  · intro z hz
    have h1 := (mem_filter.mp hz).2
    have hz' : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [hz', hcnt (e.symm z), hlen (e.symm z)] at h1
    exact mem_filter.mpr ⟨mem_univ _, h1⟩
  · intro a _ b _ h; exact e.symm.injective h
  · intro v hv
    refine ⟨e v, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.symm_apply_apply v⟩
    rw [hcnt v, hlen v]
    exact (mem_filter.mp hv).2

/-- Probability amplification for `BP · C` when `C` is closed under majority reducibility
(`main.tex:330`). -/
theorem BPOp_amplification {C : Set (PromiseProblem (List Bool))}
    (hC : ClosedUnderMajority C) {A : PromiseProblem (List Bool)} (hA : A ∈ BPOp C)
    (q : Polynomial ℕ) :
    ∃ B ∈ C, ∃ p' : Polynomial ℕ,
      let _ := Classical.decPred (· ∈ B.yes)
      let _ := Classical.decPred (· ∈ B.no)
      (∀ x ∈ A.yes, 1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        ((Finset.univ.filter fun z : Fin (p'.eval x.length) → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ B.yes).card : ℝ) /
          (2 : ℝ) ^ p'.eval x.length) ∧
      (∀ x ∈ A.no, 1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        ((Finset.univ.filter fun z : Fin (p'.eval x.length) → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ B.no).card : ℝ) /
          (2 : ℝ) ^ p'.eval x.length) := by
  classical
  obtain ⟨B, hB, p, hyes, hno⟩ := hA
  let rPoly : Polynomial ℕ := Polynomial.C 6 * (q + 1)
  let kPoly : Polynomial ℕ := Polynomial.C 2 * rPoly
  let p' : Polynomial ℕ := kPoly * p
  have hk_eval (n : ℕ) : kPoly.eval n = 2 * rPoly.eval n := by simp [kPoly]
  have hp'_eval (n : ℕ) : p'.eval n = kPoly.eval n * p.eval n := by simp [p']
  let sliceList (w : List Bool) : List (List Bool) :=
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
    let x := pair.1
    let z := pair.2
    let k := kPoly.eval x.length
    let m := p.eval x.length
    (List.range k).map fun i => encPair encBits encBits (x, (z.drop (i * m)).take m)
  let C_maj : PromiseProblem (List Bool) := {
    yes := {w | (sliceList w).length <
      2 * (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.yes).card}
    no := {w | (sliceList w).length <
      2 * (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.no).card}
    disjoint := Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.yes)
          (Finset.univ.filter fun i : Fin (sliceList w).length => (sliceList w)[i] ∈ B.no) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact Set.disjoint_left.mp B.disjoint (mem_filter.mp hi1).2 (mem_filter.mp hi2).2
      have hsum : (Finset.univ.filter fun i : Fin (sliceList w).length =>
            (sliceList w)[i] ∈ B.yes).card +
          (Finset.univ.filter fun i : Fin (sliceList w).length =>
            (sliceList w)[i] ∈ B.no).card ≤ (sliceList w).length := by
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
  }
  have hslice_pt : ComputableInPolyTime sliceList encBits (encList encBits) := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hx : ComputableInPolyTime
        (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1) encBits encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp hdec
    have hz : ComputableInPolyTime
        (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2) encBits encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp hdec
    have hxlen : ComputableInPolyTime
        (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hx)
    have hk : ComputableInPolyTime
        (fun w => kPoly.eval ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
        encBits encUnary := (ComputableInPolyTime.unary_eval kPoly).comp hxlen
    have hm : ComputableInPolyTime
        (fun w => p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
        encBits encUnary := (ComputableInPolyTime.unary_eval p).comp hxlen
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_
    have hdrop : ComputableInPolyTime
        (fun q : List Bool × ℕ =>
          ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).2.drop
            (q.2 * p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1.length))
        (encPair encBits encUnary) encBits :=
      ComputableInPolyTime.bitsDropWithInput (hz.comp (.fst _ _))
        (ComputableInPolyTime.unary_mul' (.snd _ _) (hm.comp (.fst _ _)))
    have htake : ComputableInPolyTime
        (fun q : List Bool × ℕ =>
          (((Decoder.pair Decoder.bits Decoder.bits).decode q.1).2.drop
            (q.2 * p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1.length)).take
            (p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1.length))
        (encPair encBits encUnary) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hdrop (hm.comp (.fst _ _))
    exact ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.bitsFrame encBits).comp (hx.comp (.fst _ _))) htake
  have hCmaj : C_maj ∈ C := hC C_maj B ⟨sliceList, hslice_pt, fun _ h => h, fun _ h => h⟩ hB
  -- Helper applying `Cslib.sum_prod_le_of_card_filter_le` on uniform chunks
  have hampl (x : List Bool) (T : Set (List Bool))
      (hT : 2 * 2 ^ p.eval x.length ≤
        3 * (Finset.univ.filter fun z : Fin (p.eval x.length) → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ T).card) :
      1 - ((2 : ℝ) ^ q.eval x.length)⁻¹ ≤
        ((Finset.univ.filter fun z : Fin (p'.eval x.length) → Bool =>
          (sliceList (encPair encBits encBits (x, List.ofFn z))).length <
            2 * (Finset.univ.filter fun i :
                Fin (sliceList (encPair encBits encBits (x, List.ofFn z))).length =>
              (sliceList (encPair encBits encBits (x, List.ofFn z)))[i] ∈ T).card).card : ℝ) /
          (2 : ℝ) ^ p'.eval x.length := by
    set R := rPoly.eval x.length
    set m := p.eval x.length
    have hp'_eq : p'.eval x.length = (2 * R) * m := by rw [hp'_eval, hk_eval]
    let toFlat : (Fin (2 * R) → Fin m → Bool) ≃ (Fin (p'.eval x.length) → Bool) := {
      toFun v j :=
        let q := j.1 / m
        let r := j.1 % m
        have hm0 : 0 < m := by
          have hj : j.1 < (2 * R) * m := hp'_eq ▸ j.2
          by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hj; omega
        have hq : q < 2 * R :=
          (Nat.div_lt_iff_lt_mul hm0).mpr (hp'_eq ▸ j.2)
        v ⟨q, hq⟩ ⟨r, Nat.mod_lt j.1 hm0⟩
      invFun z i t := z ⟨i.1 * m + t.1, by
        have h1 : (i.1 + 1) * m ≤ (2 * R) * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [hp'_eq]; omega⟩
      left_inv v := by
        funext i t
        have hm0 : 0 < m := Nat.zero_lt_of_lt t.2
        have hq : (i.1 * m + t.1) / m = i.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt t.2, Nat.add_zero]
        have hr : (i.1 * m + t.1) % m = t.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
        simp [hq, hr]
      right_inv z := by
        funext j
        have hm0 : 0 < m := by
          have hj : j.1 < (2 * R) * m := hp'_eq ▸ j.2
          by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hj; omega
        have hdm := Nat.div_add_mod j.1 m
        dsimp only
        congr 1; ext; dsimp only; rw [Nat.mul_comm (j.1 / m) m]; exact hdm
    }
    have hslice_eq (v : Fin (2 * R) → Fin m → Bool) (i : Fin (2 * R)) :
        (((List.ofFn (toFlat v)).drop (i.1 * m)).take m) = List.ofFn (v i) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        have h1 : (i.1 + 1) * m ≤ (2 * R) * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [hp'_eq]; omega
      · intro t ht₁ ht₂
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, toFlat,
          Equiv.coe_fn_mk]
        have ht' : t < m := by simpa using ht₂
        have hm0 : 0 < m := Nat.zero_lt_of_lt ht'
        have hq : (i.1 * m + t) / m = i.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt ht', Nat.add_zero]
        have hr : (i.1 * m + t) % m = t := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
        simp [hq, hr]
    have hslice_list_aux (z : List Bool) :
        sliceList (encPair encBits encBits (x, z)) =
          (List.range (2 * R)).map fun i => encPair encBits encBits (x,
            (z.drop (i * m)).take m) := by
      dsimp only [sliceList]
      rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      simp only [hk_eval, R, m]
    have hslice_len_aux (z : List Bool) :
        (sliceList (encPair encBits encBits (x, z))).length = 2 * R := by
      rw [hslice_list_aux]; simp only [List.length_map, List.length_range]
    have hslice_get_aux (z : List Bool) (i : Fin (2 * R)) :
        (sliceList (encPair encBits encBits (x, z)))[i.1]'(by rw [hslice_len_aux]; exact i.2) =
        encPair encBits encBits (x, (z.drop (i.1 * m)).take m) := by
      simp only [hslice_list_aux, List.getElem_map, List.getElem_range]
    let Ω := Fin m → Bool
    let unif : Ω → ℝ := fun _ => ((2 : ℝ) ^ m)⁻¹
    let G : Finset Ω := Finset.univ.filter fun u => encPair encBits encBits (x, List.ofFn u) ∈ T
    have hunif_sum : ∑ u : Ω, unif u = 1 := by
      simp [unif, Ω]
    have hG_good : 2 ≤ 3 * ∑ u ∈ G, unif u := by
      simp only [unif, sum_const, nsmul_eq_mul]
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hT' : (2 : ℝ) * (2 : ℝ) ^ m ≤ 3 * (G.card : ℝ) := by exact_mod_cast hT
      rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h2m]; linarith
    have hbad := Cslib.sum_prod_le_of_card_filter_le unif (fun _ => by positivity) hunif_sum G
      hG_good R
    have hprod_const (v : Fin (2 * R) → Ω) : (∏ i : Fin (2 * R), unif (v i)) =
        ((2 : ℝ) ^ p'.eval x.length)⁻¹ := by
      simp only [unif, prod_const, card_univ, Fintype.card_fin, inv_pow, ← pow_mul, hp'_eq,
        mul_comm]
    have hbad_card : ((Finset.univ.filter fun v : Fin (2 * R) → Ω =>
        (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card ≤ R).card : ℝ) /
        (2 : ℝ) ^ p'.eval x.length ≤ (8 / 9 : ℝ) ^ R := by
      simpa only [hprod_const, sum_const, nsmul_eq_mul, div_eq_mul_inv] using hbad
    have hcard_good_eq :
        (Finset.univ.filter fun z : Fin (p'.eval x.length) → Bool =>
          (sliceList (encPair encBits encBits (x, List.ofFn z))).length <
            2 * (Finset.univ.filter fun i :
                Fin (sliceList (encPair encBits encBits (x, List.ofFn z))).length =>
              (sliceList (encPair encBits encBits (x, List.ofFn z)))[i] ∈ T).card).card =
        (Finset.univ.filter fun v : Fin (2 * R) → Ω =>
          R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card).card := by
      rw [card_filter_maj_of_equiv toFlat
        (fun z => sliceList (encPair encBits encBits (x, List.ofFn z)))
        (fun v i => encPair encBits encBits (x, List.ofFn (v i))) T
        (fun v => hslice_len_aux (List.ofFn (toFlat v)))
        (fun v i => by rw [hslice_get_aux, hslice_eq v i])]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G]
      have hsame : (Finset.univ.filter fun i : Fin (2 * R) =>
          encPair encBits encBits (x, List.ofFn (v i)) ∈ T) =
          Finset.univ.filter fun i : Fin (2 * R) =>
            v i ∈ Finset.univ.filter fun u : Ω =>
              encPair encBits encBits (x, List.ofFn u) ∈ T := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
      rw [hsame]; omega
    have htotal_card :
        (Finset.univ.filter fun v : Fin (2 * R) → Ω =>
          R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card).card +
        (Finset.univ.filter fun v : Fin (2 * R) → Ω =>
          (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card ≤ R).card =
        2 ^ p'.eval x.length := by
      have h := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * R) → Ω)))
        (fun v => R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card)
      have hcardΩ : Fintype.card Ω = 2 ^ m := by simp [Ω]
      simp only [not_lt, card_univ, Fintype.card_fun, hcardΩ, Fintype.card_fin, ← pow_mul] at h
      rw [hp'_eq, mul_comm (2 * R) m]
      exact h
    have h89 : (8 / 9 : ℝ) ^ R ≤ ((2 : ℝ) ^ q.eval x.length)⁻¹ := by
      have hR_eq : R = 6 * (q.eval x.length + 1) := by simp [R, rPoly]
      rw [hR_eq]
      refine (Cslib.Complexity.eight_ninths_pow_le (q.eval x.length + 1)).trans ?_
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p'.eval x.length := by positivity
    rw [hcard_good_eq]
    have htotR : ((Finset.univ.filter fun v : Fin (2 * R) → Ω =>
        R < (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card).card : ℝ) /
          (2 : ℝ) ^ p'.eval x.length +
        ((Finset.univ.filter fun v : Fin (2 * R) → Ω =>
          (Finset.univ.filter fun i : Fin (2 * R) => v i ∈ G).card ≤ R).card : ℝ) /
          (2 : ℝ) ^ p'.eval x.length = 1 := by
      rw [← add_div, ← Nat.cast_add, htotal_card, Nat.cast_pow, Nat.cast_ofNat, div_self h2p.ne']
    linarith
  exact ⟨C_maj, hCmaj, p',
    fun x hx => by
      dsimp only [C_maj, Set.mem_ofPred_eq]
      convert hampl x B.yes (hyes x hx),
    fun x hx => by
      dsimp only [C_maj, Set.mem_ofPred_eq]
      convert hampl x B.no (hno x hx)⟩

/-- **`prop:prop_BP` (ii)**: `BP · BP · C = BP · C` whenever `C` is closed under majority
reducibility (`main.tex:336`). -/
theorem BPOp_BPOp {C : Set (PromiseProblem (List Bool))} (hC : ClosedUnderMajority C) :
    BPOp (BPOp C) = BPOp C := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro A ⟨B, hB, p₁, hyes₁, hno₁⟩
    obtain ⟨C₀, hC₀, p₂, hyes₂, hno₂⟩ := BPOp_amplification hC hB (Polynomial.C 10)
    -- 36 parallel copies of the outer random bits + 36 inner random strings
    let outerLen (n : ℕ) : ℕ := 2 * n + 1 + p₁.eval n
    let p_in : Polynomial ℕ := p₂.comp (Polynomial.C 2 * Polynomial.X + 1 + p₁)
    have hpin_eval (n : ℕ) : p_in.eval n = p₂.eval (outerLen n) := by
      simp [p_in, outerLen, Polynomial.eval_comp]
    let p_all : Polynomial ℕ := Polynomial.C 36 * (p₁ + p_in)
    let split36 (w : List Bool) : List (List Bool) :=
      let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
      let x := pair.1
      let z := pair.2
      let m₁ := p₁.eval x.length
      let m₂ := p_in.eval x.length
      let stride := m₁ + m₂
      (List.range 36).map fun i =>
        let chunk := (z.drop (i * stride)).take stride
        let y := chunk.take m₁
        let u := chunk.drop m₁
        encPair encBits encBits (encPair encBits encBits (x, y), u)
    let C_final : PromiseProblem (List Bool) := {
      yes := {w | (split36 w).length <
        2 * (Finset.univ.filter fun i : Fin (split36 w).length => (split36 w)[i] ∈ C₀.yes).card}
      no := {w | (split36 w).length <
        2 * (Finset.univ.filter fun i : Fin (split36 w).length => (split36 w)[i] ∈ C₀.no).card}
      disjoint := Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin (split36 w).length => (split36 w)[i] ∈ C₀.yes)
            (Finset.univ.filter fun i : Fin (split36 w).length => (split36 w)[i] ∈ C₀.no) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact Set.disjoint_left.mp C₀.disjoint (mem_filter.mp hi1).2 (mem_filter.mp hi2).2
        have hsum : (Finset.univ.filter fun i : Fin (split36 w).length =>
              (split36 w)[i] ∈ C₀.yes).card +
            (Finset.univ.filter fun i : Fin (split36 w).length =>
              (split36 w)[i] ∈ C₀.no).card ≤ (split36 w).length := by
          rw [← card_union_of_disjoint hdisj]
          exact (card_le_univ _).trans_eq (Fintype.card_fin _)
        omega
    }
    have hsplit_pt : ComputableInPolyTime split36 encBits (encList encBits) := by
      have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
      have hx : ComputableInPolyTime
          (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1) encBits encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp hdec
      have hz : ComputableInPolyTime
          (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2) encBits encBits :=
        (ComputableInPolyTime.snd encBits encBits).comp hdec
      have hxlen : ComputableInPolyTime
          (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
          encBits encUnary :=
        (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hx)
      have hm₁ : ComputableInPolyTime
          (fun w => p₁.eval ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
          encBits encUnary := (ComputableInPolyTime.unary_eval p₁).comp hxlen
      have hm₂ : ComputableInPolyTime
          (fun w => p_in.eval ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)
          encBits encUnary := (ComputableInPolyTime.unary_eval p_in).comp hxlen
      have hstride := ComputableInPolyTime.unary_add' hm₁ hm₂
      refine ComputableInPolyTime.mapWithInput (encA := encUnary)
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 36)) ?_
      have hchunk : ComputableInPolyTime
          (fun q : List Bool × ℕ =>
            (((Decoder.pair Decoder.bits Decoder.bits).decode q.1).2.drop
              (q.2 * (p₁.eval ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1.length +
                p_in.eval ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1.length))).take
              (p₁.eval ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1.length +
                p_in.eval ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1.length))
          (encPair encBits encUnary) encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput (hz.comp (.fst _ _))
            (ComputableInPolyTime.unary_mul' (.snd _ _) (hstride.comp (.fst _ _))))
          (hstride.comp (.fst _ _))
      have hy := ComputableInPolyTime.bitsTakeWithInput hchunk (hm₁.comp (.fst _ _))
      have hu := ComputableInPolyTime.bitsDropWithInput hchunk (hm₁.comp (.fst _ _))
      have hxy := ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.bitsFrame encBits).comp (hx.comp (.fst _ _))) hy
      exact ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsFrame encBits).comp hxy) hu
    have hCfinal : C_final ∈ C := hC C_final C₀ ⟨split36, hsplit_pt, fun _ h => h, fun _ h => h⟩ hC₀
    have hbound (x : List Bool) (TB TC : Set (List Bool))
        (hB_good : 2 * 2 ^ p₁.eval x.length ≤
          3 * (Finset.univ.filter fun y : Fin (p₁.eval x.length) → Bool =>
            encPair encBits encBits (x, List.ofFn y) ∈ TB).card)
        (hC_good : ∀ w ∈ TB, w.length = outerLen x.length →
          1 - ((2 : ℝ) ^ (10 : ℕ))⁻¹ ≤
            ((Finset.univ.filter fun u : Fin (p_in.eval x.length) → Bool =>
              encPair encBits encBits (w, List.ofFn u) ∈ TC).card : ℝ) /
              (2 : ℝ) ^ p_in.eval x.length) :
        2 * 2 ^ p_all.eval x.length ≤
          3 * (Finset.univ.filter fun z : Fin (p_all.eval x.length) → Bool =>
            (split36 (encPair encBits encBits (x, List.ofFn z))).length <
              2 * (Finset.univ.filter fun i :
                  Fin (split36 (encPair encBits encBits (x, List.ofFn z))).length =>
                (split36 (encPair encBits encBits (x, List.ofFn z)))[i] ∈ TC).card).card := by
      set m₁ := p₁.eval x.length
      set m₂ := p_in.eval x.length
      set stride := m₁ + m₂
      have hpall_eq : p_all.eval x.length = 36 * stride := by simp [p_all, stride, m₁, m₂]
      let toFlat : (Fin 36 → (Fin m₁ → Bool) × (Fin m₂ → Bool)) ≃
          (Fin (p_all.eval x.length) → Bool) := {
        toFun v j :=
          let q := j.1 / stride
          let r := j.1 % stride
          have hs : 0 < stride := by
            have hj : j.1 < 36 * stride := hpall_eq ▸ j.2
            by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hj; omega
          have hq : q < 36 :=
            (Nat.div_lt_iff_lt_mul hs).mpr (hpall_eq ▸ j.2)
          if hr : r < m₁ then (v ⟨q, hq⟩).1 ⟨r, hr⟩
          else (v ⟨q, hq⟩).2 ⟨r - m₁, by have := Nat.mod_lt j.1 hs; omega⟩
        invFun z i :=
          (fun a => z ⟨i.1 * stride + a.1, by
              have h1 : (i.1 + 1) * stride ≤ 36 * stride := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1; rw [hpall_eq]; omega⟩,
           fun b => z ⟨i.1 * stride + m₁ + b.1, by
              have h1 : (i.1 + 1) * stride ≤ 36 * stride := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1; rw [hpall_eq]; omega⟩)
        left_inv v := by
          funext i
          refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
          · have ha := a.2
            have hs : 0 < stride := by omega
            have hq : (i.1 * stride + a.1) / stride = i.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hr : (i.1 * stride + a.1) % stride = a.1 := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp [hq, hr, a.2]
          · have hb := b.2
            have hs : 0 < stride := by omega
            have hq : (i.1 * stride + m₁ + b.1) / stride = i.1 := by
              rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hs,
                Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hr : (i.1 * stride + m₁ + b.1) % stride = m₁ + b.1 := by
              rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp [hq, hr, show ¬ (m₁ + b.1 < m₁) by omega]
        right_inv z := by
          funext j
          have hs : 0 < stride := by
            have hj : j.1 < 36 * stride := hpall_eq ▸ j.2
            by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hj; omega
          have hdm := Nat.div_add_mod j.1 stride
          dsimp only
          split_ifs with hr
          · congr 1; ext; dsimp only; rw [Nat.mul_comm (j.1 / stride) stride]; omega
          · congr 1; ext; dsimp only; rw [Nat.mul_comm (j.1 / stride) stride]; omega
      }
      have hchunk_eq (v : Fin 36 → (Fin m₁ → Bool) × (Fin m₂ → Bool)) (i : Fin 36) :
          let chunk := ((List.ofFn (toFlat v)).drop (i.1 * stride)).take stride
          chunk.take m₁ = List.ofFn (v i).1 ∧ chunk.drop m₁ = List.ofFn (v i).2 := by
        have hlen_c : (((List.ofFn (toFlat v)).drop (i.1 * stride)).take stride).length =
          stride := by
          simp only [List.length_take, List.length_drop, List.length_ofFn]
          have h1 : (i.1 + 1) * stride ≤ 36 * stride := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; rw [hpall_eq]; omega
        refine ⟨List.ext_getElem (by simp [hlen_c, stride]) fun a ha₁ ha₂ => ?_,
          List.ext_getElem (by simp [hlen_c, stride]) fun b hb₁ hb₂ => ?_⟩
        · have ha' : a < m₁ := by simpa using ha₂
          have hs : 0 < stride := by omega
          have hq : (i.1 * stride + a) / stride = i.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hr : (i.1 * stride + a) % stride = a := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp [toFlat, hq, hr, ha']
        · have hb' : b < m₂ := by simpa using hb₂
          have hs : 0 < stride := by omega
          have hq : (i.1 * stride + m₁ + b) / stride = i.1 := by
            rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hs,
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hr : (i.1 * stride + m₁ + b) % stride = m₁ + b := by
            rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [List.getElem_drop, List.getElem_take, List.getElem_ofFn]
          have hadd : i.1 * stride + (m₁ + b) = i.1 * stride + m₁ + b := (Nat.add_assoc ..).symm
          dsimp only [toFlat, Equiv.coe_fn_mk]
          simp only [hadd, hq, hr, show ¬ (m₁ + b < m₁) by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]
      -- Probability over `(Fin 36 → (Fin m₁ → Bool) × (Fin m₂ → Bool))`:
      -- split into outer `y : Fin 36 → Fin m₁ → Bool` and inner `u : Fin 36 → Fin m₂ → Bool`
      let Ω₁ := Fin m₁ → Bool
      let Ω₂ := Fin m₂ → Bool
      let unif₁ : Ω₁ → ℝ := fun _ => ((2 : ℝ) ^ m₁)⁻¹
      let G₁ : Finset Ω₁ :=
        Finset.univ.filter fun y => encPair encBits encBits (x, List.ofFn y) ∈ TB
      have hbad₁ := Cslib.sum_prod_le_of_card_filter_le unif₁ (fun _ => by positivity)
        (by simp [unif₁, Ω₁]) G₁
        (by
          simp only [unif₁, sum_const, nsmul_eq_mul]
          have h2m : (0 : ℝ) < (2 : ℝ) ^ m₁ := by positivity
          have hB' : (2 : ℝ) * (2 : ℝ) ^ m₁ ≤ 3 * (G₁.card : ℝ) := by exact_mod_cast hB_good
          rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h2m]; linarith) 18
      have hbad₁_card : ((Finset.univ.filter fun ys : Fin 36 → Ω₁ =>
          (Finset.univ.filter fun i : Fin 36 => ys i ∈ G₁).card ≤ 18).card : ℝ) /
          ((2 : ℝ) ^ (36 * m₁)) ≤ (8 / 9 : ℝ) ^ (18 : ℕ) := by
        have hpc (ys : Fin 36 → Ω₁) : (∏ i : Fin 36, unif₁ (ys i)) = ((2 : ℝ) ^ (36 * m₁))⁻¹ := by
          simp only [unif₁, prod_const, card_univ, Fintype.card_fin, inv_pow, ← pow_mul, mul_comm]
        simpa only [show 2 * 18 = 36 from rfl, hpc, sum_const, nsmul_eq_mul, div_eq_mul_inv]
          using hbad₁
      -- For any `ys` with `> 18` entries in `G₁`, at most `36 / 2^10` fraction of `us` fail on some
      -- good coordinate `i` with `ys i ∈ G₁`
      let badOuter : Finset (Fin 36 → Ω₁) :=
        Finset.univ.filter fun ys => (Finset.univ.filter fun i : Fin 36 => ys i ∈ G₁).card ≤ 18
      let badInner (ys : Fin 36 → Ω₁) : Finset (Fin 36 → Ω₂) :=
        Finset.univ.filter fun us =>
          ∃ i : Fin 36, ys i ∈ G₁ ∧
            encPair encBits encBits (encPair encBits encBits (x, List.ofFn (ys i)),
              List.ofFn (us i)) ∉ TC
      have hbadInner_card (ys : Fin 36 → Ω₁) :
          ((badInner ys).card : ℝ) ≤ 36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (36 * m₂) := by
        have hsub : badInner ys ⊆ Finset.univ.biUnion fun i : Fin 36 =>
            Finset.univ.filter fun us : Fin 36 → Ω₂ =>
              ys i ∈ G₁ ∧
                encPair encBits encBits
                  (encPair encBits encBits (x, List.ofFn (ys i)), List.ofFn (us i)) ∉ TC := by
          intro us hus
          obtain ⟨i, hi1, hi2⟩ := (mem_filter.mp hus).2
          exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi1, hi2⟩⟩
        have hle_sum : ((badInner ys).card : ℝ) ≤ ∑ i : Fin 36,
            ((Finset.univ.filter fun us : Fin 36 → Ω₂ =>
              ys i ∈ G₁ ∧
                encPair encBits encBits
                  (encPair encBits encBits (x, List.ofFn (ys i)),
                    List.ofFn (us i)) ∉ TC).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        refine hle_sum.trans ?_
        have hterm (i : Fin 36) :
            ((Finset.univ.filter fun us : Fin 36 → Ω₂ =>
              ys i ∈ G₁ ∧
                encPair encBits encBits
                  (encPair encBits encBits (x, List.ofFn (ys i)),
                    List.ofFn (us i)) ∉ TC).card : ℝ) ≤
            ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (36 * m₂) := by
          by_cases hyi : ys i ∈ G₁
          · let B_i : Finset Ω₂ := Finset.univ.filter fun u =>
              encPair encBits encBits (encPair encBits encBits (x, List.ofFn (ys i)),
                List.ofFn u) ∉ TC
            have hcard_i : (Finset.univ.filter fun us : Fin 36 → Ω₂ =>
                ys i ∈ G₁ ∧
                  encPair encBits encBits
                    (encPair encBits encBits (x, List.ofFn (ys i)), List.ofFn (us i)) ∉ TC).card =
                B_i.card * (2 ^ m₂) ^ 35 := by
              let : Unique {j : Fin 36 // j = i} :=
                ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, hj⟩ => Subtype.ext hj⟩
              let e_i : (Fin 36 → Ω₂) ≃ Ω₂ × ({j : Fin 36 // j ≠ i} → Ω₂) :=
                (Equiv.piEquivPiSubtypeProd (fun j : Fin 36 => j = i) (fun _ => Ω₂)).trans
                  (Equiv.prodCongr (Equiv.funUnique {j : Fin 36 // j = i} Ω₂) (Equiv.refl _))
              have he_i_fst (us : Fin 36 → Ω₂) : (e_i us).1 = us i := rfl
              have hbij : (Finset.univ.filter fun us : Fin 36 → Ω₂ =>
                  ys i ∈ G₁ ∧
                    encPair encBits encBits
                      (encPair encBits encBits (x, List.ofFn (ys i)), List.ofFn (us i)) ∉ TC).card =
                  (B_i ×ˢ (Finset.univ : Finset ({j : Fin 36 // j ≠ i} → Ω₂))).card := by
                refine Finset.card_bij (fun us _ => e_i us) ?_ ?_ ?_
                · intro us hus
                  have h1 := (mem_filter.mp hus).2.2
                  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
                  rwa [he_i_fst]
                · intro a _ b _ h; exact e_i.injective h
                · intro p hp
                  refine ⟨e_i.symm p, mem_filter.mpr ⟨mem_univ _, hyi, ?_⟩, e_i.apply_symm_apply p⟩
                  have h1 := (mem_filter.mp (mem_product.mp hp).1).2
                  have hev : (e_i.symm p) i = p.1 :=
                    (he_i_fst (e_i.symm p)).symm.trans (congrArg Prod.fst (e_i.apply_symm_apply p))
                  rwa [hev]
              have hcard_ne : Fintype.card {j : Fin 36 // j ≠ i} = 35 := by
                rw [Fintype.card_subtype]
                have hne := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 36)))
                  (fun j => j = i)
                simp only [filter_eq', mem_univ, ↓reduceIte, card_singleton, card_univ,
                  Fintype.card_fin] at hne
                simpa only [ne_eq] using
                  (by omega : (Finset.univ.filter fun j : Fin 36 => ¬ j = i).card = 35)
              rw [hbij, card_product, card_univ, Fintype.card_fun, hcard_ne,
                show Fintype.card Ω₂ = 2 ^ m₂ by simp [Ω₂]]
            have hw_len : (encPair encBits encBits (x, List.ofFn (ys i))).length =
              outerLen x.length := by
              simp [outerLen, m₁]
            have hgood := hC_good _ (mem_filter.mp hyi).2 hw_len
            have hBi_le : (B_i.card : ℝ) ≤ ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ m₂ := by
              have hcomp := card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω₂))
                (fun u => encPair encBits encBits
                  (encPair encBits encBits (x, List.ofFn (ys i)), List.ofFn u) ∈ TC)
              have hcardΩ₂ : (Finset.univ : Finset Ω₂).card = 2 ^ m₂ := by simp [Ω₂]
              rw [hcardΩ₂] at hcomp
              have hcompR : ((Finset.univ.filter fun u : Ω₂ =>
                  encPair encBits encBits
                    (encPair encBits encBits (x, List.ofFn (ys i)), List.ofFn u) ∈ TC).card : ℝ) +
                (B_i.card : ℝ) = (2 : ℝ) ^ m₂ := by exact_mod_cast hcomp
              have h2m₂ : (0 : ℝ) < (2 : ℝ) ^ m₂ := by positivity
              rw [le_div_iff₀ h2m₂] at hgood
              linarith
            rw [hcard_i, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
            calc (B_i.card : ℝ) * ((2 : ℝ) ^ m₂) ^ 35
                ≤ (((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ m₂) * ((2 : ℝ) ^ m₂) ^ 35 :=
                  mul_le_mul_of_nonneg_right hBi_le (by positivity)
              _ = ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (36 * m₂) := by
                  rw [mul_assoc, ← pow_succ', ← pow_mul, show m₂ * 36 = 36 * m₂ by omega]
          · simp [hyi]
        calc ∑ i : Fin 36, _ ≤ ∑ _ : Fin 36, ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (36 * m₂) :=
              sum_le_sum fun i _ => hterm i
          _ = 36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (36 * m₂) := by
              simp [mul_assoc]
      -- Total bad `(ys, us)` has cardinality `≤ badOuter * 2^{36 m₂} + 2^{36 m₁} * 36 * 2^{-10} *
      -- 2^{36 m₂}`
      let goodPairs : Finset ((Fin 36 → Ω₁) × (Fin 36 → Ω₂)) :=
        Finset.univ.filter fun p =>
          18 < (Finset.univ.filter fun i : Fin 36 =>
            encPair encBits encBits
              (encPair encBits encBits (x, List.ofFn (p.1 i)), List.ofFn (p.2 i)) ∈ TC).card
      have hsplit_list (z : List Bool) :
          split36 (encPair encBits encBits (x, z)) =
            (List.range 36).map fun i =>
              let chunk := (z.drop (i * stride)).take stride
              encPair encBits encBits
                (encPair encBits encBits (x, chunk.take m₁), chunk.drop m₁) := by
        dsimp only [split36]
        rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      have hsplit_len (z : List Bool) :
          (split36 (encPair encBits encBits (x, z))).length = 36 := by
        rw [hsplit_list]; simp only [List.length_map, List.length_range]
      have hsplit_get (v : Fin 36 → Ω₁ × Ω₂) (i : Fin 36) :
          (split36 (encPair encBits encBits (x, List.ofFn (toFlat v))))[i.1]'(by
            rw [hsplit_len]; exact i.2) =
          encPair encBits encBits
            (encPair encBits encBits (x, List.ofFn (v i).1), List.ofFn (v i).2) := by
        simp only [hsplit_list, List.getElem_map, List.getElem_range]
        obtain ⟨hch1, hch2⟩ := hchunk_eq v i
        rw [hch1, hch2]
      have hgood_eq : (Finset.univ.filter fun z : Fin (p_all.eval x.length) → Bool =>
            (split36 (encPair encBits encBits (x, List.ofFn z))).length <
              2 * (Finset.univ.filter fun i :
                  Fin (split36 (encPair encBits encBits (x, List.ofFn z))).length =>
                (split36 (encPair encBits encBits (x, List.ofFn z)))[i] ∈ TC).card).card =
          goodPairs.card := by
        let ePair : (Fin 36 → Ω₁ × Ω₂) ≃ (Fin 36 → Ω₁) × (Fin 36 → Ω₂) :=
          Equiv.arrowProdEquivProdArrow _ _ _
        rw [card_filter_maj_of_equiv (ePair.symm.trans toFlat)
          (fun z => split36 (encPair encBits encBits (x, List.ofFn z)))
          (fun p i => encPair encBits encBits
            (encPair encBits encBits (x, List.ofFn (p.1 i)), List.ofFn (p.2 i))) TC
          (fun p => hsplit_len (List.ofFn (toFlat (ePair.symm p))))
          (fun p i => hsplit_get (ePair.symm p) i)]
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodPairs]
        omega
      let badPairs := Finset.univ.filter fun p : (Fin 36 → Ω₁) × (Fin 36 → Ω₂) => p ∉ goodPairs
      have hbad_sub : badPairs ⊆
          (badOuter ×ˢ (Finset.univ : Finset (Fin 36 → Ω₂))) ∪
            ((Finset.univ.sigma fun ys : Fin 36 → Ω₁ => badInner ys).map
              ⟨fun s => (s.1, s.2), fun _ _ h => Sigma.ext (Prod.mk.inj h).1
                (heq_of_eq (Prod.mk.inj h).2)⟩) := by
        intro ⟨ys, us⟩ hp
        have hnot := (mem_filter.mp hp).2
        by_cases hout : ys ∈ badOuter
        · exact mem_union_left _ (mem_product.mpr ⟨hout, mem_univ _⟩)
        · refine mem_union_right _ (mem_map.mpr ⟨⟨ys, us⟩, mem_sigma.mpr ⟨mem_univ _, ?_⟩, rfl⟩)
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hnone
          push Not at hnone
          apply hnot
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hgt : 18 < (Finset.univ.filter fun i : Fin 36 => ys i ∈ G₁).card := by
            simp [badOuter] at hout; omega
          exact hgt.trans_le (card_le_card fun i hi =>
            mem_filter.mpr ⟨mem_univ _, hnone i (mem_filter.mp hi).2⟩)
      have hbad_card : (badPairs.card : ℝ) ≤
          ((8 / 9 : ℝ) ^ (18 : ℕ) +
            36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹) * (2 : ℝ) ^ p_all.eval x.length := by
        have hle1 : (badPairs.card : ℝ) ≤
            (badOuter.card : ℝ) * (2 : ℝ) ^ (36 * m₂) +
              ∑ ys : Fin 36 → Ω₁, ((badInner ys).card : ℝ) := by
          have hnat : badPairs.card ≤
              badOuter.card * 2 ^ (36 * m₂) + ∑ ys : Fin 36 → Ω₁, (badInner ys).card := by
            calc badPairs.card
                ≤ ((badOuter ×ˢ (Finset.univ : Finset (Fin 36 → Ω₂))) ∪
                    (Finset.univ.sigma fun ys => badInner ys).map _).card := card_le_card hbad_sub
              _ ≤ (badOuter ×ˢ (Finset.univ : Finset (Fin 36 → Ω₂))).card +
                    ((Finset.univ.sigma fun ys => badInner ys).map _).card := card_union_le _ _
              _ = badOuter.card * 2 ^ (36 * m₂) + ∑ ys : Fin 36 → Ω₁, (badInner ys).card := by
                  rw [card_product, card_map, card_sigma, card_univ, Fintype.card_fun,
                    Fintype.card_fin, show Fintype.card Ω₂ = 2 ^ m₂ by simp [Ω₂],
                    ← pow_mul, mul_comm m₂ 36]
          exact_mod_cast hnat
        have h1 : (badOuter.card : ℝ) * (2 : ℝ) ^ (36 * m₂) ≤
            (8 / 9 : ℝ) ^ (18 : ℕ) * (2 : ℝ) ^ p_all.eval x.length := by
          have h2a : (0 : ℝ) < (2 : ℝ) ^ (36 * m₁) := by positivity
          have hb1 : (badOuter.card : ℝ) ≤ (8 / 9 : ℝ) ^ (18 : ℕ) * (2 : ℝ) ^ (36 * m₁) :=
            (div_le_iff₀ h2a).mp hbad₁_card
          calc (badOuter.card : ℝ) * (2 : ℝ) ^ (36 * m₂)
              ≤ ((8 / 9 : ℝ) ^ (18 : ℕ) * (2 : ℝ) ^ (36 * m₁)) * (2 : ℝ) ^ (36 * m₂) :=
                mul_le_mul_of_nonneg_right hb1 (by positivity)
            _ = (8 / 9 : ℝ) ^ (18 : ℕ) * (2 : ℝ) ^ p_all.eval x.length := by
                rw [mul_assoc, ← pow_add, hpall_eq, show stride = m₁ + m₂ from rfl, mul_add]
        have h2 : ∑ ys : Fin 36 → Ω₁, ((badInner ys).card : ℝ) ≤
            36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ p_all.eval x.length := by
          calc ∑ ys : Fin 36 → Ω₁, ((badInner ys).card : ℝ)
              ≤ ∑ _ : Fin 36 → Ω₁, 36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (36 * m₂) :=
                sum_le_sum fun ys _ => hbadInner_card ys
            _ = (2 : ℝ) ^ (36 * m₁) * (36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (36 * m₂)) := by
                simp [Ω₁, ← pow_mul, mul_comm]
            _ = 36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ p_all.eval x.length := by
                rw [hpall_eq, show stride = m₁ + m₂ from rfl, mul_add, pow_add]; ring
        linarith
      have htot : (goodPairs.card : ℝ) + (badPairs.card : ℝ) = (2 : ℝ) ^ p_all.eval x.length := by
        have hnat : goodPairs.card + badPairs.card = 2 ^ p_all.eval x.length := by
          have := card_filter_add_card_filter_not
            (s := (Finset.univ : Finset ((Fin 36 → Ω₁) × (Fin 36 → Ω₂)))) (fun p => p ∈ goodPairs)
          have h1 : (Finset.univ.filter fun p => p ∈ goodPairs) = goodPairs := by ext; simp
          simp only [h1, Ω₁, Ω₂, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, ← pow_mul, ← pow_add] at this
          rw [hpall_eq, show stride = m₁ + m₂ from rfl, mul_add, mul_comm 36 m₁, mul_comm 36 m₂]
          exact this
        exact_mod_cast hnat
      have hnum : (8 / 9 : ℝ) ^ (18 : ℕ) + 36 * ((2 : ℝ) ^ (10 : ℕ))⁻¹ ≤ 1 / 3 := by norm_num
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p_all.eval x.length := by positivity
      rw [hgood_eq]
      rw [← @Nat.cast_le ℝ]
      push_cast
      nlinarith
    refine ⟨C_final, hCfinal, p_all, fun x hx => ?_, fun x hx => ?_⟩
    · dsimp only [C_final, Set.mem_ofPred_eq]
      convert hbound x B.yes C₀.yes (hyes₁ x hx) fun w hw hwlen => by
        have h := hyes₂ w hw
        simp only [Polynomial.eval_C] at h
        rw [hpin_eval, ← hwlen]
        exact h
    · dsimp only [C_final, Set.mem_ofPred_eq]
      convert hbound x B.no C₀.no (hno₁ x hx) fun w hw hwlen => by
        have h := hno₂ w hw
        simp only [Polynomial.eval_C] at h
        rw [hpin_eval, ← hwlen]
        exact h
  · rintro A ⟨B, hB, p, hyes, hno⟩
    let B' : PromiseProblem (List Bool) := {
      yes := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ∈ A.yes}
      no := {w | ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ∈ A.no}
      disjoint := Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp A.disjoint h1 h2
    }
    have hB' : B' ∈ BPOp C := by
      let B'' : PromiseProblem (List Bool) := {
        yes := {w |
          let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
          let x := ((Decoder.pair Decoder.bits Decoder.bits).decode pair.1).1
          encPair encBits encBits (x, pair.2.take (p.eval x.length)) ∈ B.yes}
        no := {w |
          let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
          let x := ((Decoder.pair Decoder.bits Decoder.bits).decode pair.1).1
          encPair encBits encBits (x, pair.2.take (p.eval x.length)) ∈ B.no}
        disjoint := Set.disjoint_left.mpr fun w h1 h2 => Set.disjoint_left.mp B.disjoint h1 h2
      }
      have hB''_pt : PromiseProblem.PolyTimeReducible encBits encBits B'' B := by
        have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
        have hx : ComputableInPolyTime
            (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode
              ((Decoder.pair Decoder.bits Decoder.bits).decode w).1).1) encBits encBits :=
          (ComputableInPolyTime.fst encBits encBits).comp
            (hdec.comp ((ComputableInPolyTime.fst encBits encBits).comp hdec))
        have hz : ComputableInPolyTime
            (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).2) encBits encBits :=
          (ComputableInPolyTime.snd encBits encBits).comp hdec
        have hpx : ComputableInPolyTime
            (fun w => p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode
              ((Decoder.pair Decoder.bits Decoder.bits).decode w).1).1.length)
            encBits encUnary :=
          (ComputableInPolyTime.unary_eval p).comp
            ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hx))
        exact ⟨_, ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsFrame encBits).comp hx)
          (ComputableInPolyTime.bitsTakeWithInput hz hpx), fun _ h => h, fun _ h => h⟩
      have hB'' : B'' ∈ C := hC.mem_of_polyTimeReducible hB''_pt hB
      have hp_mono : Monotone p.eval := eval_poly_mono p
      have hfst_pt : ComputableInPolyTime
          (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1) encBits encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp
          (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
      obtain ⟨cF, dF, hcF⟩ := hfst_pt.polyBounded_length.exists_le
      let p' : Polynomial ℕ := p.comp (Polynomial.C cF * (Polynomial.X + 1) ^ dF)
      have hscale (w : List Bool) (T : Set (List Bool))
          (hT : 2 * 2 ^ p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length ≤
            3 * (Finset.univ.filter fun z :
              Fin (p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length) → Bool =>
              encPair encBits encBits
                (((Decoder.pair Decoder.bits Decoder.bits).decode w).1, List.ofFn z) ∈ T).card) :
          2 * 2 ^ p'.eval w.length ≤
            3 * (Finset.univ.filter fun z : Fin (p'.eval w.length) → Bool =>
              encPair encBits encBits
                (((Decoder.pair Decoder.bits Decoder.bits).decode w).1,
                  (List.ofFn z).take
                    (p.eval ((Decoder.pair Decoder.bits Decoder.bits).decode w).1.length)) ∈
                T).card := by
        set x := ((Decoder.pair Decoder.bits Decoder.bits).decode w).1
        set m₁ := p.eval x.length
        set m₂ := p'.eval w.length
        have hm : m₁ ≤ m₂ := by
          have h1 := hcF w
          simp only [encBits_apply] at h1
          have h2 : m₂ = p.eval (cF * (w.length + 1) ^ dF) := by
            simp [m₂, p', Polynomial.eval_comp]
          rw [h2]
          exact hp_mono h1
        let eSplit : (Fin m₂ → Bool) ≃ (Fin m₁ → Bool) × (Fin (m₂ - m₁) → Bool) := {
          toFun z := (fun i => z ⟨i.1, by omega⟩, fun j => z ⟨m₁ + j.1, by omega⟩)
          invFun q i := if hi : i.1 < m₁ then q.1 ⟨i.1, hi⟩ else q.2 ⟨i.1 - m₁, by omega⟩
          left_inv z := by
            funext i
            dsimp only
            split_ifs with hi
            · rfl
            · congr 1; ext; dsimp only; omega
          right_inv q := by
            refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
            · simp [i.2]
            · simp [show ¬ (m₁ + j.1 < m₁) by omega]
        }
        have htake_eq (z : Fin m₂ → Bool) : (List.ofFn z).take m₁ = List.ofFn (eSplit z).1 := by
          apply List.ext_getElem (by simp; omega)
          intro i hi₁ hi₂; simp [eSplit]
        have hcard_eq : (Finset.univ.filter fun z : Fin m₂ → Bool =>
              encPair encBits encBits (x, (List.ofFn z).take m₁) ∈ T).card =
            (Finset.univ.filter fun u : Fin m₁ → Bool =>
              encPair encBits encBits (x, List.ofFn u) ∈ T).card * 2 ^ (m₂ - m₁) := by
          have hbij : (Finset.univ.filter fun z : Fin m₂ → Bool =>
              encPair encBits encBits (x, (List.ofFn z).take m₁) ∈ T).card =
              ((Finset.univ.filter fun u : Fin m₁ → Bool =>
                encPair encBits encBits (x, List.ofFn u) ∈ T) ×ˢ
                (Finset.univ : Finset (Fin (m₂ - m₁) → Bool))).card := by
            refine Finset.card_bij (fun z _ => eSplit z) ?_ ?_ ?_
            · intro z hz
              have h1 := (mem_filter.mp hz).2
              rw [htake_eq z] at h1
              exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_univ _⟩
            · intro a _ b _ h; exact eSplit.injective h
            · intro q hq
              refine ⟨eSplit.symm q, mem_filter.mpr ⟨mem_univ _, ?_⟩, eSplit.apply_symm_apply q⟩
              rw [htake_eq, eSplit.apply_symm_apply]
              exact (mem_filter.mp (mem_product.mp hq).1).2
          rw [hbij, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [hcard_eq]
        conv_lhs => rw [show m₂ = m₁ + (m₂ - m₁) by omega, pow_add]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (2 ^ (m₂ - m₁)) hT
      refine ⟨B'', hB'', p', fun w hw => ?_, fun w hw => ?_⟩
      · simpa only [B'', Set.mem_ofPred_eq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
          using hscale w B.yes (hyes _ hw)
      · simpa only [B'', Set.mem_ofPred_eq, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
          using hscale w B.no (hno _ hw)
    refine ⟨B', hB', 0, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : (Finset.univ.filter fun z : Fin (Polynomial.eval x.length 0) → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ B'.yes) = Finset.univ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B', Set.mem_ofPred_eq,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hx]
      rw [h1]; simp
    · have h1 : (Finset.univ.filter fun z : Fin (Polynomial.eval x.length 0) → Bool =>
          encPair encBits encBits (x, List.ofFn z) ∈ B'.no) = Finset.univ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B', Set.mem_ofPred_eq,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hx]
      rw [h1]; simp

/-! ### Quantum Reductions and the `BQ`-Operator -/

/-- Relativized **quantum reduction** `A ≤_q^O B` (`main.tex:348-354, 448`). -/
@[expose] def QuantumReducibleWithOracle (O : Set (List Bool))
    (A B : PromiseProblem (List Bool)) : Prop :=
  ∃ F : UniformDualOracleCircuit, F.IsProofFree ∧
    (∀ x ∈ A.yes, 2 / 3 ≤ ((F.outputDist O [] x).toOuterMeasure B.yes).toReal) ∧
    (∀ x ∈ A.no, 2 / 3 ≤ ((F.outputDist O [] x).toOuterMeasure B.no).toReal)

/-- Unrelativized **quantum reduction** `A ≤_q B` (`main.tex:348-354`). -/
@[expose] def QuantumReducible (A B : PromiseProblem (List Bool)) : Prop :=
  ∃ F : UniformDualOracleCircuit, F.IsOracleFree ∧ F.IsProofFree ∧
    (∀ x ∈ A.yes, 2 / 3 ≤ ((F.outputDist ∅ [] x).toOuterMeasure B.yes).toReal) ∧
    (∀ x ∈ A.no, 2 / 3 ≤ ((F.outputDist ∅ [] x).toOuterMeasure B.no).toReal)

/-- Characterization of `QuantumReducible`. -/
theorem quantumReducible_iff {A B : PromiseProblem (List Bool)} :
    QuantumReducible A B ↔
      ∃ F : UniformDualOracleCircuit, F.IsOracleFree ∧ F.IsProofFree ∧
        (∀ x ∈ A.yes, 2 / 3 ≤ ((F.outputDist ∅ [] x).toOuterMeasure B.yes).toReal) ∧
        (∀ x ∈ A.no, 2 / 3 ≤ ((F.outputDist ∅ [] x).toOuterMeasure B.no).toReal) := Iff.rfl

/-- Relativized **`(BQ · C)^O`** (`def:BQ_alt`, `main.tex:367-375, 448`). -/
@[expose] def BQOpWithOracle (O : Set (List Bool)) (C : Set (PromiseProblem (List Bool))) :
    Set (PromiseProblem (List Bool)) :=
  {A | ∃ B ∈ C, ∃ F : UniformDualOracleCircuit, F.IsProofFree ∧
    (∀ x ∈ A.yes, 2 / 3 ≤
      (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        B.yes).toReal) ∧
    (∀ x ∈ A.no, 2 / 3 ≤
      (((F.outputDist O [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        B.no).toReal)}

/-- Unrelativized **`BQ · C`** (`def:BQ_alt`, `main.tex:367-375`). -/
@[expose] def BQOp (C : Set (PromiseProblem (List Bool))) : Set (PromiseProblem (List Bool)) :=
  {A | ∃ B ∈ C, ∃ F : UniformDualOracleCircuit, F.IsOracleFree ∧ F.IsProofFree ∧
    (∀ x ∈ A.yes, 2 / 3 ≤
      (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        B.yes).toReal) ∧
    (∀ x ∈ A.no, 2 / 3 ≤
      (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
        B.no).toReal)}

/-- Membership characterization for `BQOp`. -/
theorem mem_BQOp_iff {C : Set (PromiseProblem (List Bool))} {A : PromiseProblem (List Bool)} :
    A ∈ BQOp C ↔ ∃ B ∈ C, ∃ F : UniformDualOracleCircuit, F.IsOracleFree ∧ F.IsProofFree ∧
      (∀ x ∈ A.yes, 2 / 3 ≤
        (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          B.yes).toReal) ∧
      (∀ x ∈ A.no, 2 / 3 ≤
        (((F.outputDist ∅ [] x).map fun z => encPair encBits encBits (x, z)).toOuterMeasure
          B.no).toReal) := Iff.rfl

/-- Complete-problem formulation of `BQ · C` (`def:BQ`, `main.tex:357-363`). -/
@[expose] def BQOpComplete (B : PromiseProblem (List Bool)) : Set (PromiseProblem (List Bool)) :=
  {A | QuantumReducible A B}

/-- Membership characterization for `BQOpComplete`. -/
theorem mem_BQOpComplete_iff {B A : PromiseProblem (List Bool)} :
    A ∈ BQOpComplete B ↔ QuantumReducible A B := Iff.rfl

end Papers.arxiv_2411_00946
