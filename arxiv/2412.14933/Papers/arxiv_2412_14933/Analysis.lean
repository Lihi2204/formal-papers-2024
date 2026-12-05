module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Tatiana Belova, Gregory
   Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov,
   Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev, "Cirbo: A New Tool for
   Boolean Circuit Analysis and Synthesis", arXiv:2412.14933, https://arxiv.org/abs/2412.14933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import Papers.arxiv_2412_14933.Bases

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Circuit & Function Analysis, Miter Equivalence, Factorization, and NPN Classification

This module formalizes Section 3.1 ("Analysis"), Figure 3 ("Miter"), and Section 3.4
("Database of (Nearly) Optimal Circuits") of `arXiv:2412.14933` (`main.tex:447-572, 679-739`).

## Main definitions

* `IsCircuitSat`: circuit satisfiability (`main.tex:157-158, 470`).
* `xaigToDeMorgan`, `aigToDeMorgan`: translations into `Cslib.Circuits.Boolean.signature`
  bridging directly to `Cslib.Circuits.Boolean.tseitinSatCNF`.
* `miterCircuitXAIG`, `fullAdderMiter`: miter equivalence-checking circuit (`main.tex:480-532`).
* `xaigRippleAdd`, `xaigMult`, `xaigEqConst`, `factorizationCircuitXAIG`: grade-school
  multiplier, equality comparator, and integer factorization reduction (`main.tex:555-571`).
* `NPNOEquiv`: generalized NPN equivalence with output permutations (`main.tex:687-696`).

## Main results

* `isSymmetricMulti_iff_perm`: weight-dependence iff input-permutation invariance
  (`main.tex:736-739`).
* `isCircuitSat_xaig_iff_tseitinSatCNF`, `isCircuitSat_aig_iff_tseitinSatCNF`: Tseitin CNF
  equisatisfiability (`main.tex:471-473`).
* `isCircuitSat_miterCircuitXAIG_iff`, `fullAdderMiter_unsat`: miter soundness (`main.tex:487-488`)
  and Figure 3 unsatisfiability (`main.tex:491-532`).
* `isCircuitSat_factorizationCircuitXAIG_iff_not_prime`, `factorizationCircuitXAIG_factors`:
  soundness and factor extraction for integer factorization (`main.tex:558-565`).
* `database_function_count`: `∑_{n=2}^3 ∑_{m=1}^3 C(2^(2^n), m) = 2,797,112` (`main.tex:686`).
* `xaigComplexity_eq_of_npnoEquiv`, `aigComplexity_eq_of_npnoEquiv`,
  `fullBinComplexity_eq_of_npnoEquiv`: generalized NPN circuit-size invariance (`main.tex:694`).
-/

public section

namespace Papers.arxiv_2412_14933

open Cslib Cslib.BitString Cslib.Circuits

/-! ### Section 3.1.1: Function Analysis — Symmetry and Monotonicity (`main.tex:450-465`) -/

/-- Decidability of multi-output monotonicity on finite truth tables (`main.tex:453-457`). -/
instance instDecidableMonotoneBitString {n m : ℕ} (f : BitString n → BitString m) :
    Decidable (Monotone f) :=
  inferInstanceAs (Decidable (∀ x y : BitString n, x ≤ y → f x ≤ f y))

/-- Decidability of multi-output symmetry on finite truth tables (`main.tex:453-457`). -/
instance instDecidableIsSymmetricMulti {n m : ℕ} (f : BitString n → BitString m) :
    Decidable (IsSymmetricMulti f) :=
  decidable_of_iff (∀ x y : BitString n, weight x = weight y → f x = f y)
    isSymmetricMulti_iff.symm

/-- **Symmetry characterization (`main.tex:736-739`)**: a multi-output Boolean function depends
only on `weight x` if and only if it is invariant under every permutation of its inputs. -/
theorem isSymmetricMulti_iff_perm {n m : ℕ} (f : BitString n → BitString m) :
    IsSymmetricMulti f ↔ ∀ (π : Equiv.Perm (Fin n)) (x : BitString n), f (x ∘ π) = f x := by
  classical
  rw [isSymmetricMulti_iff]
  constructor
  · intro hsym π x
    exact hsym (x ∘ π) x (BitString.weight_comp_equiv x π)
  · intro hperm x y hxy
    have hcardTrue : Fintype.card {i : Fin n // x i = true} =
        Fintype.card {i : Fin n // y i = true} := by
      rw [← BitString.weight_eq_card_subtype, ← BitString.weight_eq_card_subtype, hxy]
    have hcardFalse : Fintype.card {i : Fin n // x i = false} =
        Fintype.card {i : Fin n // y i = false} := by
      have hx : Fintype.card {i : Fin n // x i = false} = n - weight x := by
        simpa [Fintype.card_subtype] using BitString.card_filter_eq_false_eq_card_sub_weight x
      have hy : Fintype.card {i : Fin n // y i = false} = n - weight y := by
        simpa [Fintype.card_subtype] using BitString.card_filter_eq_false_eq_card_sub_weight y
      rw [hx, hy, hxy]
    obtain ⟨eT⟩ := Fintype.card_eq.mp hcardTrue
    obtain ⟨eF⟩ := Fintype.card_eq.mp hcardFalse
    let sX : Fin n ≃ {i : Fin n // x i = true} ⊕ {i : Fin n // x i = false} :=
      { toFun := fun i =>
          if h : x i = true then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i => by by_cases h : x i = true <;> simp [h]
        right_inv := fun s => by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · simp [hi] }
    let sY : Fin n ≃ {i : Fin n // y i = true} ⊕ {i : Fin n // y i = false} :=
      { toFun := fun i =>
          if h : y i = true then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i => by by_cases h : y i = true <;> simp [h]
        right_inv := fun s => by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · simp [hi] }
    let π : Equiv.Perm (Fin n) := (sY.trans (Equiv.sumCongr eT.symm eF.symm)).trans sX.symm
    have hcomp : x ∘ π = y := by
      funext i
      simp only [Function.comp_apply, π, Equiv.trans_apply, Equiv.sumCongr_apply, sY, sX,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      by_cases h : y i = true
      · simp only [h, ↓reduceDIte, Sum.map_inl, Sum.elim_inl]
        exact (eT.symm ⟨i, h⟩).property
      · have hf : y i = false := Bool.eq_false_iff.mpr h
        split_ifs
        simp only [Sum.map_inr, Sum.elim_inr]
        exact ((eF.symm ⟨i, hf⟩).property).trans hf.symm
    rw [← hcomp]
    exact (hperm π x).symm

/-- `SUM_n` is symmetric (`main.tex:740`). -/
theorem isSymmetricMulti_sumFun (n : ℕ) : IsSymmetricMulti (sumFun n) := by
  rw [isSymmetricMulti_iff]
  intro x y hxy
  rw [sumFun_eq_binOfNat, sumFun_eq_binOfNat, hxy]

/-- `SORT_n` is symmetric (`main.tex:740`). -/
theorem isSymmetricMulti_sortFun (n : ℕ) : IsSymmetricMulti (sortFun n) := by
  rw [isSymmetricMulti_iff]
  intro x y hxy
  funext i
  rw [sortFun_eq_decide, sortFun_eq_decide, hxy]

/-- `MAJ_n` (as a single-output function) is symmetric (`main.tex:740`). -/
theorem isSymmetricMulti_single_majFun (n : ℕ) : IsSymmetricMulti (single (majFun n)) := by
  rw [isSymmetricMulti_iff]
  intro x y hxy
  funext j
  simp only [single_apply]
  exact Bool.eq_iff_iff.mpr (by rw [majFun_eq_true_iff, majFun_eq_true_iff, hxy])

/-- `MAJ_n` is monotone (`main.tex:454`). -/
theorem monotone_majFun (n : ℕ) : Monotone (majFun n) := by
  intro x y hxy
  cases hx : majFun n x
  · exact Bool.false_le _
  · have hwx : n < 2 * weight x := majFun_eq_true_iff.mp hx
    have hle : weight x ≤ weight y := BitString.monotone_weight hxy
    have hy : majFun n y = true := majFun_eq_true_iff.mpr (by omega)
    rw [hy]

/-- `SORT_n` is monotone (`main.tex:454`). -/
theorem monotone_sortFun (n : ℕ) : Monotone (sortFun n) := by
  intro x y hxy i
  have hle : weight x ≤ weight y := BitString.monotone_weight hxy
  rw [sortFun_eq_decide, sortFun_eq_decide]
  by_cases hx : n - weight x ≤ i.val
  · have hy : n - weight y ≤ i.val := by omega
    simp [hx, hy]
  · simp [hx]

/-! ### Section 3.1.2: Circuit SAT and Tseitin Transformation (`main.tex:466-478`) -/

/-- Circuit satisfiability: a single-output circuit is satisfiable if some Boolean input makes
it evaluate to `true` (`main.tex:157-158, 470`). -/
def IsCircuitSat {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (I : Interpretation σ Bool) : Prop :=
  ∃ x : BitString n, c.eval I x 0 = true

/-- Characterization of `IsCircuitSat`. -/
theorem isCircuitSat_iff {σ : Signature} {n : ℕ} {c : Circuit σ n 1}
    {I : Interpretation σ Bool} :
    IsCircuitSat c I ↔ ∃ x : BitString n, c.eval I x 0 = true :=
  Iff.rfl

/-- Translate each `XAIGOp` into a De Morgan (`Cslib.Circuits.Boolean.signature`) circuit. -/
def xaigOpToDeMorgan : (op : XAIGOp) → Circuit Boolean.signature (xaigSignature.Arity op) 1
  | .const b => Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0
  | .not => Circuit.oneGate (σ := Boolean.signature) .not id
  | .and => Circuit.oneGate (σ := Boolean.signature) .and id
  | .xor =>
    let p1 : Program Boolean.signature 2 1 := Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩
    let p2 : Program Boolean.signature 2 2 := p1.gate ⟨.and, ![.input 0, .input 1]⟩
    let p3 : Program Boolean.signature 2 3 := p2.gate ⟨.not, ![.gate 1]⟩
    let p4 : Program Boolean.signature 2 4 := p3.gate ⟨.and, ![.gate 0, .gate 2]⟩
    ⟨p4, ![.gate 3]⟩

private theorem xaigOpToDeMorgan_computes (op : XAIGOp) :
    (xaigOpToDeMorgan op).Computes Boolean.interpretation (single (xaigInterpretation op)) := by
  cases op with
  | const b =>
    intro x; funext j; rw [xaigOpToDeMorgan, Circuit.eval_oneGate]; rfl
  | not =>
    intro x; funext j; rw [xaigOpToDeMorgan, Circuit.eval_oneGate]; rfl
  | and =>
    intro x; funext j; rw [xaigOpToDeMorgan, Circuit.eval_oneGate]; rfl
  | xor =>
    intro x
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [hx]
    funext j
    generalize x 0 = b0
    generalize x 1 = b1
    fin_cases j
    cases b0 <;> cases b1 <;> decide

/-- Translate an XAIG circuit into an equivalent De Morgan `Cslib.Circuits.Boolean` circuit. -/
def xaigToDeMorgan {n m : ℕ} (c : Circuit xaigSignature n m) : Circuit Boolean.signature n m :=
  ⟨c.program.simulateProgram xaigOpToDeMorgan,
    c.program.simulateRenaming xaigOpToDeMorgan ∘ c.outputs⟩

/-- `xaigToDeMorgan` preserves circuit evaluation. -/
@[simp] theorem eval_xaigToDeMorgan {n m : ℕ} (c : Circuit xaigSignature n m) (x : BitString n) :
    (xaigToDeMorgan c).eval Boolean.interpretation x = c.eval xaigInterpretation x :=
  congrArg (· ∘ c.outputs) (c.program.trace_simulate xaigOpToDeMorgan xaigOpToDeMorgan_computes x)

/-- Translate an AIG circuit into an equivalent De Morgan circuit. -/
def aigToDeMorgan {n m : ℕ} (c : Circuit aigSignature n m) : Circuit Boolean.signature n m :=
  xaigToDeMorgan (aigToXAIG c)

/-- `aigToDeMorgan` preserves circuit evaluation. -/
@[simp] theorem eval_aigToDeMorgan {n m : ℕ} (c : Circuit aigSignature n m) (x : BitString n) :
    (aigToDeMorgan c).eval Boolean.interpretation x = c.eval aigInterpretation x := by
  rw [aigToDeMorgan, eval_xaigToDeMorgan, eval_aigToXAIG]

/-- **Tseitin transformation equisatisfiability for XAIG circuits (`main.tex:470-478`)**:
an XAIG circuit is satisfiable iff the Tseitin CNF of its De Morgan translation is satisfiable
(reusing `Cslib.Circuits.Boolean.satisfiable_tseitinSatCNF_circuit_iff`). -/
theorem isCircuitSat_xaig_iff_tseitinSatCNF {n : ℕ} (c : Circuit xaigSignature n 1) :
    IsCircuitSat c xaigInterpretation ↔
      (Boolean.tseitinSatCNF [] n (xaigToDeMorgan c).code.1
        ((xaigToDeMorgan c).outputs 0).toNat).Satisfiable := by
  rw [Boolean.satisfiable_tseitinSatCNF_circuit_iff (xaigToDeMorgan c) (x := []) (Nat.zero_le n)]
  simp only [List.nil_prefix, true_and, eval_xaigToDeMorgan, isCircuitSat_iff]

/-- **Tseitin transformation equisatisfiability for AIG circuits (`main.tex:470-478`)**. -/
theorem isCircuitSat_aig_iff_tseitinSatCNF {n : ℕ} (c : Circuit aigSignature n 1) :
    IsCircuitSat c aigInterpretation ↔
      (Boolean.tseitinSatCNF [] n (aigToDeMorgan c).code.1
        ((aigToDeMorgan c).outputs 0).toNat).Satisfiable := by
  rw [Boolean.satisfiable_tseitinSatCNF_circuit_iff (aigToDeMorgan c) (x := []) (Nat.zero_le n)]
  simp only [List.nil_prefix, true_and, eval_aigToDeMorgan, isCircuitSat_iff]

/-! ### Section 3.1.2: Miter Circuit and Figure 3 (`main.tex:480-532`) -/

/-- A 1-binary-gate XAIG OR circuit computing `x 0 || x 1 = !(!x 0 && !x 1)`. -/
def xaigOrGate : Circuit xaigSignature 2 1 :=
  xaigAndSigned true true true

/-- Evaluation of `xaigOrGate`. -/
@[simp] theorem eval_xaigOrGate (x : BitString 2) (j : Fin 1) :
    xaigOrGate.eval xaigInterpretation x j = (x 0 || x 1) := by
  rw [xaigOrGate, eval_xaigAndSigned]
  cases x 0 <;> cases x 1 <;> rfl

/-- Binary-gate size of `xaigOrGate` is `1`. -/
@[simp] theorem binarySize_xaigOrGate : binarySize xaigOrGate = 1 :=
  binarySize_xaigAndSigned true true true

/-- Multi-input OR tree in XAIG of exact binary-gate size `m - 1`: computes `⋁_{i < m} x_i`. -/
def xaigOrTree : (m : ℕ) → Circuit xaigSignature m 1
  | 0 => Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0
  | 1 => Circuit.wiring xaigSignature (fun _ => 0)
  | m + 2 =>
    let rest := (xaigOrTree (m + 1)).mapInputs Fin.succ
    xaigOrGate.comp ((Circuit.wiring xaigSignature (fun _ => 0)).append rest)

/-- Evaluation of `xaigOrTree m`: outputs `true` iff some input bit is `true`. -/
@[simp] theorem eval_xaigOrTree (m : ℕ) (x : BitString m) (j : Fin 1) :
    (xaigOrTree m).eval xaigInterpretation x j = decide (∃ i : Fin m, x i = true) := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  induction m with
  | zero =>
    simp [xaigOrTree]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [xaigOrTree, Circuit.eval_wiring, Function.comp_apply]
      cases h : x 0 <;> simp [Fin.exists_fin_one, h]
    | succ m =>
      simp only [xaigOrTree, Circuit.eval_comp, eval_xaigOrGate, Circuit.eval_append]
      have h0 : Fin.append ((Circuit.wiring xaigSignature (fun _ : Fin 1 => (0 : Fin (m + 2)))).eval
            xaigInterpretation x)
          (((xaigOrTree (m + 1)).mapInputs Fin.succ).eval xaigInterpretation x) 0 = x 0 := by
        change Fin.append _ _ (Fin.castAdd 1 (0 : Fin 1)) = _
        rw [Fin.append_left]
        rfl
      have h1 : Fin.append ((Circuit.wiring xaigSignature (fun _ : Fin 1 => (0 : Fin (m + 2)))).eval
            xaigInterpretation x)
          (((xaigOrTree (m + 1)).mapInputs Fin.succ).eval xaigInterpretation x) 1 =
          decide (∃ i : Fin (m + 1), x i.succ = true) := by
        change Fin.append _ _ (Fin.natAdd 1 (0 : Fin 1)) = _
        rw [Fin.append_right, Circuit.eval_mapInputs, ih]
        rfl
      rw [h0, h1]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.exists_fin_succ]

/-- Binary-gate size of `xaigOrTree m` is `m - 1`. -/
@[simp] theorem binarySize_xaigOrTree (m : ℕ) : binarySize (xaigOrTree m) = m - 1 := by
  induction m with
  | zero => simp [xaigOrTree]
  | succ m ih =>
    cases m with
    | zero => simp [xaigOrTree]
    | succ m =>
      simp only [xaigOrTree, binarySize_comp, binarySize_append, binarySize_wiring,
        binarySize_mapInputs, binarySize_xaigOrGate, zero_add, ih]
      omega

/-- **Miter circuit (`main.tex:483-485`)**: given `c₁, c₂ : Circuit xaigSignature n m`, computes
`M(x) = ⋁_{i=1}^m (c₁(x)_i ⊕ c₂(x)_i)`. -/
def miterCircuitXAIG {n m : ℕ} (c₁ c₂ : Circuit xaigSignature n m) : Circuit xaigSignature n 1 :=
  let xorLayer : Circuit xaigSignature (m + m) m :=
    Circuit.pi fun i =>
      Circuit.oneGate (σ := xaigSignature) .xor ![Fin.castAdd m i, Fin.natAdd m i]
  (xaigOrTree m).comp (xorLayer.comp (c₁.append c₂))

/-- Binary-gate size of `miterCircuitXAIG c₁ c₂` equals
`binarySize c₁ + binarySize c₂ + m + (m - 1)`. -/
@[simp] theorem binarySize_miterCircuitXAIG {n m : ℕ} (c₁ c₂ : Circuit xaigSignature n m) :
    binarySize (miterCircuitXAIG c₁ c₂) = binarySize c₁ + binarySize c₂ + m + (m - 1) := by
  simp only [miterCircuitXAIG, binarySize_comp, binarySize_append, binarySize_pi,
    binarySize_oneGate, binarySize_xaigOrTree]
  simp [Nat.add_assoc]

/-- Evaluation of `miterCircuitXAIG c₁ c₂` is `true` iff `c₁` and `c₂` differ on `x`. -/
theorem eval_miterCircuitXAIG {n m : ℕ} (c₁ c₂ : Circuit xaigSignature n m) (x : BitString n) :
    (miterCircuitXAIG c₁ c₂).eval xaigInterpretation x 0 =
      decide (c₁.eval xaigInterpretation x ≠ c₂.eval xaigInterpretation x) := by
  simp only [miterCircuitXAIG, Circuit.eval_comp, eval_xaigOrTree, Circuit.eval_pi,
    Circuit.eval_oneGate, xaigInterpretation_xor, Circuit.eval_append, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.append_left, Fin.append_right]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ne_eq, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by cases h1 : c₁.eval xaigInterpretation x i <;>
      cases h2 : c₂.eval xaigInterpretation x i <;> simp_all⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by cases h1 : c₁.eval xaigInterpretation x i <;>
      cases h2 : c₂.eval xaigInterpretation x i <;> simp_all⟩

/-- **Miter equivalence checking theorem (`main.tex:487-488`)**: the miter of `c₁` and `c₂` is
satisfiable if and only if `c₁` and `c₂` do not compute the same Boolean function. -/
theorem isCircuitSat_miterCircuitXAIG_iff {n m : ℕ} (c₁ c₂ : Circuit xaigSignature n m) :
    IsCircuitSat (miterCircuitXAIG c₁ c₂) xaigInterpretation ↔
      c₁.eval xaigInterpretation ≠ c₂.eval xaigInterpretation := by
  simp only [isCircuitSat_iff, eval_miterCircuitXAIG, decide_eq_true_eq, ne_eq, funext_iff,
    not_forall]

/-- Unsatisfiability form of miter equivalence checking (`main.tex:487-488`). -/
theorem not_isCircuitSat_miterCircuitXAIG_iff {n m : ℕ} (c₁ c₂ : Circuit xaigSignature n m) :
    ¬ IsCircuitSat (miterCircuitXAIG c₁ c₂) xaigInterpretation ↔
      c₁.eval xaigInterpretation = c₂.eval xaigInterpretation := by
  rw [isCircuitSat_miterCircuitXAIG_iff, not_not]

/-- **Figure 3 (`main.tex:491-532`)**: miter composed out of the size-5 XAIG Full Adder (Figure 1)
and the size-7 AIG Full Adder (Figure 2). -/
def fullAdderMiter : Circuit xaigSignature 3 1 :=
  miterCircuitXAIG fullAdderXAIG (aigToXAIG fullAdderAIG)

/-- Figure 3's miter has binary-gate size `5 + 7 + 3 = 15`. -/
@[simp] theorem binarySize_fullAdderMiter : binarySize fullAdderMiter = 15 := by
  simp [fullAdderMiter]

/-- **Figure 3 unsatisfiability (`main.tex:492-493`)**: because Figures 1 and 2 both compute
`SUM₃`, their miter is unsatisfiable. -/
theorem fullAdderMiter_unsat : ¬ IsCircuitSat fullAdderMiter xaigInterpretation := by
  rw [fullAdderMiter, not_isCircuitSat_miterCircuitXAIG_iff]
  funext x
  rw [eval_aigToXAIG, fullAdderXAIG_computes x, fullAdderAIG_computes x]

/-! ### Section 3.1.2: Integer Factorization Reduction to Circuit SAT (`main.tex:555-571`) -/

/-- XAIG ripple-carry adder on two `w`-bit numbers plus a carry-in bit, producing the
`(w + 1)`-bit sum `bin(int(x) + int(y) + c)`. -/
def xaigRippleAddWithCarry : (w : ℕ) → Circuit xaigSignature (w + w + 1) (w + 1)
  | 0 => Circuit.wiring xaigSignature (fun _ => 0)
  | w + 1 =>
    let faIn : Fin 3 → Fin ((w + 1) + (w + 1) + 1) :=
      ![Fin.castAdd 1 (Fin.castAdd (w + 1) 0),
        Fin.castAdd 1 (Fin.natAdd (w + 1) 0),
        Fin.last ((w + 1) + (w + 1))]
    let fa : Circuit xaigSignature ((w + 1) + (w + 1) + 1) 2 :=
      fullAdderXAIG.mapInputs faIn
    let restIn : Fin (w + w) → Fin ((w + 1) + (w + 1) + 1) :=
      Fin.addCases
        (fun i => Fin.castAdd 1 (Fin.castAdd (w + 1) i.succ))
        (fun i => Fin.castAdd 1 (Fin.natAdd (w + 1) i.succ))
    let stage1 : Circuit xaigSignature ((w + 1) + (w + 1) + 1) (1 + (w + w + 1)) :=
      (fa.comapOutputs (fun _ => 0)).append
        ((Circuit.wiring xaigSignature restIn).append (fa.comapOutputs (fun _ => 1)))
    let recPart : Circuit xaigSignature (1 + (w + w + 1)) (w + 1) :=
      (xaigRippleAddWithCarry w).mapInputs (Fin.natAdd 1)
    let stage2 : Circuit xaigSignature (1 + (w + w + 1)) (1 + (w + 1)) :=
      (Circuit.wiring xaigSignature (fun _ => 0)).append recPart
    let reindex : Fin (w + 2) → Fin (1 + (w + 1)) :=
      Fin.cases (Fin.castAdd (w + 1) 0) (fun i => Fin.natAdd 1 i)
    (stage2.comapOutputs reindex).comp stage1

/-- Correctness of `xaigRippleAddWithCarry`: computes the exact `(w + 1)`-bit binary sum of
`int(x) + int(y) + c.toNat`. -/
theorem eval_xaigRippleAddWithCarry (w : ℕ) (x y : BitString w) (c : Bool) :
    (xaigRippleAddWithCarry w).eval xaigInterpretation (Fin.append (Fin.append x y) ![c]) =
      binOfNat (w + 1) (natOfBits x + natOfBits y + c.toNat) := by
  induction w generalizing c with
  | zero =>
    funext i
    fin_cases i
    simp only [xaigRippleAddWithCarry, Circuit.eval_wiring, Function.comp_apply, binOfNat_apply,
      natOfBits_eq_sum, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have h0 : Fin.append (Fin.append x y) ![c] (0 : Fin 1) = c := by
      change Fin.append (Fin.append x y) ![c] (Fin.natAdd 0 (0 : Fin 1)) = c
      rw [Fin.append_right]; rfl
    rw [h0]
    cases c <;> decide
  | succ w ih =>
    set inp : BitString ((w + 1) + (w + 1) + 1) := Fin.append (Fin.append x y) ![c]
    have hfa0 : inp (Fin.castAdd 1 (Fin.castAdd (w + 1) 0)) = x 0 := by
      simp only [inp, Fin.append_left]
    have hfa1 : inp (Fin.castAdd 1 (Fin.natAdd (w + 1) 0)) = y 0 := by
      simp only [inp, Fin.append_left, Fin.append_right]
    have hfa2 : inp (Fin.last ((w + 1) + (w + 1))) = c := by
      change Fin.append (Fin.append x y) ![c] (Fin.natAdd ((w + 1) + (w + 1)) (0 : Fin 1)) = c
      rw [Fin.append_right]; rfl
    have hfaEval :
        (fullAdderXAIG.mapInputs
          ![Fin.castAdd 1 (Fin.castAdd (w + 1) 0), Fin.castAdd 1 (Fin.natAdd (w + 1) 0),
            Fin.last ((w + 1) + (w + 1))]).eval xaigInterpretation inp =
          fullAdderXAIG.eval xaigInterpretation ![x 0, y 0, c] := by
      rw [Circuit.eval_mapInputs]
      congr 1
      funext k
      fin_cases k
      · exact hfa0
      · exact hfa1
      · exact hfa2
    set s0 : Bool := fullAdderXAIG.eval xaigInterpretation ![x 0, y 0, c] 0
    set c1 : Bool := fullAdderXAIG.eval xaigInterpretation ![x 0, y 0, c] 1
    have hsum3 : s0.toNat + 2 * c1.toNat = (x 0).toNat + (y 0).toNat + c.toNat :=
      fullAdderXAIG_arith (x 0) (y 0) c
    have hxTail : natOfBits x = (x 0).toNat + 2 * natOfBits (Fin.tail x) := by
      have := natOfBits_cons (x 0) (Fin.tail x)
      rwa [Fin.cons_self_tail] at this
    have hyTail : natOfBits y = (y 0).toNat + 2 * natOfBits (Fin.tail y) := by
      have := natOfBits_cons (y 0) (Fin.tail y)
      rwa [Fin.cons_self_tail] at this
    have hrest :
        Fin.append (inp ∘ Fin.addCases
          (fun i : Fin w => Fin.castAdd 1 (Fin.castAdd (w + 1) i.succ))
          (fun i : Fin w => Fin.castAdd 1 (Fin.natAdd (w + 1) i.succ))) ![c1] =
        Fin.append (Fin.append (Fin.tail x) (Fin.tail y)) ![c1] := by
      congr 1
      funext k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [Function.comp_apply, Fin.addCases_left, inp, Fin.append_left, Fin.tail]
      · simp only [Function.comp_apply, Fin.addCases_right, inp, Fin.append_left, Fin.append_right,
          Fin.tail]
    have hstage1 :
        (((fullAdderXAIG.mapInputs
              ![Fin.castAdd 1 (Fin.castAdd (w + 1) 0), Fin.castAdd 1 (Fin.natAdd (w + 1) 0),
                Fin.last ((w + 1) + (w + 1))]).comapOutputs (fun _ => 0)).append
          ((Circuit.wiring xaigSignature (Fin.addCases
              (fun i : Fin w => Fin.castAdd 1 (Fin.castAdd (w + 1) i.succ))
              (fun i : Fin w => Fin.castAdd 1 (Fin.natAdd (w + 1) i.succ)))).append
            ((fullAdderXAIG.mapInputs
              ![Fin.castAdd 1 (Fin.castAdd (w + 1) 0), Fin.castAdd 1 (Fin.natAdd (w + 1) 0),
                Fin.last ((w + 1) + (w + 1))]).comapOutputs (fun _ => 1)))).eval
            xaigInterpretation inp =
          Fin.append ![s0] (Fin.append (Fin.append (Fin.tail x) (Fin.tail y)) ![c1]) := by
      simp only [Circuit.eval_append, Circuit.eval_comapOutputs, hfaEval, Circuit.eval_wiring]
      congr 1
      · funext j; fin_cases j; rfl
      · rw [← hrest]
        congr 1
        funext j; fin_cases j; rfl
    have hrec := ih (Fin.tail x) (Fin.tail y) c1
    have htotal : natOfBits x + natOfBits y + c.toNat =
        s0.toNat + 2 * (natOfBits (Fin.tail x) + natOfBits (Fin.tail y) + c1.toNat) := by
      omega
    rw [htotal, binOfNat_cons]
    funext i
    simp only [xaigRippleAddWithCarry, Circuit.eval_comp, Circuit.eval_comapOutputs,
      Function.comp_apply]
    rw [hstage1]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero, Fin.cons_zero, Circuit.eval_append, Fin.append_left,
        Circuit.eval_wiring, Function.comp_apply]
      change Fin.append ![s0] _ (Fin.castAdd (w + w + 1) (0 : Fin 1)) = s0
      rw [Fin.append_left]; rfl
    · simp only [Fin.cases_succ, Fin.cons_succ, Circuit.eval_append, Fin.append_right,
        Circuit.eval_mapInputs]
      have hcomp :
          Fin.append ![s0] (Fin.append (Fin.append (Fin.tail x) (Fin.tail y)) ![c1]) ∘
            Fin.natAdd 1 =
          Fin.append (Fin.append (Fin.tail x) (Fin.tail y)) ![c1] :=
        Fin.append_comp_natAdd _ _
      rw [hcomp, hrec]

/-- XAIG `w`-bit adder with carry-out (`c_in = false`), computing `bin_{w+1}(int(x) + int(y))`. -/
def xaigRippleAdd (w : ℕ) : Circuit xaigSignature (w + w) (w + 1) :=
  (xaigRippleAddWithCarry w).comp
    ((Circuit.id xaigSignature (w + w)).append
      (Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0))

/-- Evaluation of `xaigRippleAdd w`. -/
theorem eval_xaigRippleAdd (w : ℕ) (x y : BitString w) :
    (xaigRippleAdd w).eval xaigInterpretation (Fin.append x y) =
      binOfNat (w + 1) (natOfBits x + natOfBits y) := by
  have h0 : ((Circuit.id xaigSignature (w + w)).append
      (Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0)).eval
        xaigInterpretation (Fin.append x y) =
      Fin.append (Fin.append x y) ![false] := by
    rw [Circuit.eval_append]
    congr 1
    funext j; fin_cases j; rfl
  simp only [xaigRippleAdd, Circuit.eval_comp, h0, eval_xaigRippleAddWithCarry, Bool.toNat_false,
    add_zero]

/-- Rectangular XAIG multiplier computing the `(n + k)`-bit product of an `n`-bit number `x` and
a `k`-bit number `y` by grade-school shift-and-add (`main.tex:742-744`). -/
def xaigMultRect (n : ℕ) : (k : ℕ) → Circuit xaigSignature (n + k) (n + k)
  | 0 => Circuit.pi fun _ => Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0
  | k + 1 =>
    let zeroC : Circuit xaigSignature (n + (k + 1)) 1 :=
      Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0
    let lowBit : Circuit xaigSignature (n + (k + 1)) 1 :=
      if hn : 0 < n then
        Circuit.oneGate (σ := xaigSignature) .and
          ![Fin.castAdd (k + 1) ⟨0, hn⟩, Fin.natAdd n 0]
      else zeroC
    let maskHigh : Circuit xaigSignature (n + (k + 1)) (n + k) :=
      Circuit.pi fun i =>
        if h : i.val + 1 < n then
          Circuit.oneGate (σ := xaigSignature) .and
            ![Fin.castAdd (k + 1) ⟨i.val + 1, h⟩, Fin.natAdd n 0]
        else zeroC
    let recIn : Fin (n + k) → Fin (n + (k + 1)) :=
      Fin.addCases (Fin.castAdd (k + 1)) (fun j => Fin.natAdd n j.succ)
    let recProd : Circuit xaigSignature (n + (k + 1)) (n + k) :=
      (xaigMultRect n k).mapInputs recIn
    let addHigh : Circuit xaigSignature (n + (k + 1)) (n + k) :=
      ((xaigRippleAdd (n + k)).comapOutputs Fin.castSucc).comp (maskHigh.append recProd)
    let reindex : Fin (n + (k + 1)) → Fin (1 + (n + k)) :=
      Fin.cases (Fin.castAdd (n + k) 0) (fun i => Fin.natAdd 1 i)
    (lowBit.append addHigh).comapOutputs reindex

/-- Correctness of `xaigMultRect n k`: computes `bin_{n+k}(int(x) * int(y))`. -/
theorem eval_xaigMultRect (n k : ℕ) (x : BitString n) (y : BitString k) :
    (xaigMultRect n k).eval xaigInterpretation (Fin.append x y) =
      binOfNat (n + k) (natOfBits x * natOfBits y) := by
  induction k with
  | zero =>
    funext i
    simp [xaigMultRect, natOfBits_eq_sum]
  | succ k ih =>
    set inp : BitString (n + (k + 1)) := Fin.append x y
    set y0 : Bool := y 0
    set y' : BitString k := Fin.tail y
    have hy : natOfBits y = y0.toNat + 2 * natOfBits y' := by
      have := natOfBits_cons y0 y'
      rwa [Fin.cons_self_tail] at this
    set mLow : Bool := if hn : 0 < n then x ⟨0, hn⟩ && y0 else false
    set mHigh : BitString (n + k) :=
      fun i => if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ && y0 else false
    have hlowEval :
        (if hn : 0 < n then
            Circuit.oneGate (σ := xaigSignature) .and
              ![Fin.castAdd (k + 1) ⟨0, hn⟩, Fin.natAdd n 0]
          else Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0).eval
            xaigInterpretation inp 0 = mLow := by
      by_cases hn : 0 < n
      · simp only [hn, ↓reduceDIte, Circuit.eval_oneGate, xaigInterpretation_and,
          Matrix.cons_val_zero, Matrix.cons_val_one, inp, Fin.append_left, Fin.append_right,
          mLow, y0]
      · simp only [hn, ↓reduceDIte, Circuit.eval_oneGate, xaigInterpretation_const, mLow]
    have hmaskEval :
        (Circuit.pi fun i : Fin (n + k) =>
          if h : i.val + 1 < n then
            Circuit.oneGate (σ := xaigSignature) .and
              ![Fin.castAdd (k + 1) ⟨i.val + 1, h⟩, Fin.natAdd n 0]
          else Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0).eval
            xaigInterpretation inp = mHigh := by
      funext i
      rw [Circuit.eval_pi]
      by_cases h : i.val + 1 < n
      · simp only [h, ↓reduceDIte, Circuit.eval_oneGate, xaigInterpretation_and,
          Matrix.cons_val_zero, Matrix.cons_val_one, inp, Fin.append_left, Fin.append_right,
          mHigh, y0]
      · simp only [h, ↓reduceDIte, Circuit.eval_oneGate, xaigInterpretation_const, mHigh]
    have hrecIn : inp ∘ Fin.addCases (Fin.castAdd (k + 1)) (fun j : Fin k => Fin.natAdd n j.succ) =
        Fin.append x y' := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp [inp, Fin.append_left]
      · simp [inp, Fin.append_right, y', Fin.tail]
    have hrecEval :
        ((xaigMultRect n k).mapInputs
          (Fin.addCases (Fin.castAdd (k + 1)) (fun j : Fin k => Fin.natAdd n j.succ))).eval
            xaigInterpretation inp = binOfNat (n + k) (natOfBits x * natOfBits y') := by
      rw [Circuit.eval_mapInputs, hrecIn, ih y']
    have hmaskVal : mLow.toNat + 2 * natOfBits mHigh = natOfBits x * y0.toNat := by
      cases hy0 : y0
      · have hml : mLow = false := by simp [mLow, hy0]
        have hmh : mHigh = fun _ => false := by funext i; simp [mHigh, hy0]
        simp [hml, hmh]
      · simp only [Bool.toNat_true, mul_one]
        cases n with
        | zero =>
          have hml : mLow = false := by simp [mLow]
          have hmh : mHigh = fun _ => false := by funext i; simp [mHigh]
          simp [hml, hmh, natOfBits_eq_sum]
        | succ n' =>
          have hml : mLow = x 0 := by simp [mLow, hy0]
          have hmh_sum : natOfBits mHigh = natOfBits (Fin.tail x) := by
            rw [natOfBits_eq_sum, natOfBits_eq_sum]
            have hsub :
                ∑ i : Fin (n' + 1 + k), (mHigh i).toNat * 2 ^ (i : ℕ) =
                  ∑ i ∈ (Finset.univ : Finset (Fin (n' + 1 + k))).filter
                    (fun i => i.val < n'), (mHigh i).toNat * 2 ^ (i : ℕ) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) ?_
              intro i _ hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              have hnot : ¬ (i.val + 1 < n' + 1) := by omega
              simp only [mHigh, hnot, ↓reduceDIte, Bool.toNat_false, zero_mul]
            rw [hsub]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab
              exact Fin.ext (Fin.mk.inj hab)
            · intro j _
              refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
            · intro i hi
              have hlt : i.val + 1 < n' + 1 := by
                have := (Finset.mem_filter.mp hi).2
                omega
              simp only [mHigh, hlt, ↓reduceDIte, hy0, Bool.and_true, Fin.tail]
              rfl
          rw [hml, hmh_sum]
          have := natOfBits_cons (x 0) (Fin.tail x)
          rw [Fin.cons_self_tail] at this
          exact this.symm
    have hprodLt : natOfBits x * natOfBits y' < 2 ^ (n + k) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' (natOfBits_lt x) (natOfBits_lt y')
    have hhighSum : natOfBits x * natOfBits y =
        mLow.toNat + 2 * (natOfBits mHigh + natOfBits x * natOfBits y') := by
      rw [hy, mul_add, ← hmaskVal]
      ring
    funext i
    simp only [xaigMultRect, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append,
      Circuit.eval_comp]
    rw [hhighSum]
    change _ = binOfNat ((n + k) + 1)
      (mLow.toNat + 2 * (natOfBits mHigh + natOfBits x * natOfBits y')) i
    rw [binOfNat_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero, Fin.cons_zero, Fin.append_left]
      exact hlowEval
    · simp only [Fin.cases_succ, Fin.cons_succ, Fin.append_right]
      rw [hmaskEval, hrecEval, eval_xaigRippleAdd, natOfBits_binOfNat hprodLt]
      rfl

/-- Grade-school XAIG multiplier `MULT_n` (`main.tex:278-279, 561, 742-744`). -/
def xaigMult (n : ℕ) : Circuit xaigSignature (n + n) (n + n) :=
  xaigMultRect n n

/-- `xaigMult n` computes `multFun n`. -/
theorem xaigMult_computes (n : ℕ) : (xaigMult n).Computes xaigInterpretation (multFun n) := by
  intro xy
  rw [← append_fstBits_sndBits xy, xaigMult, eval_xaigMultRect, multFun_append]

/-- XAIG constant-equality comparator testing `natOfBits x = k` (`main.tex:561`). -/
def xaigEqConst (w k : ℕ) : Circuit xaigSignature w 1 :=
  if k < 2 ^ w then
    let mismatch : Circuit xaigSignature w w :=
      Circuit.pi fun i => xaigLit i (k.testBit i.val)
    (xaigNotWire 0).comp ((xaigOrTree w).comp mismatch)
  else
    Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0

/-- Evaluation of `xaigEqConst w k`: returns `true` iff `natOfBits x = k`. -/
@[simp] theorem eval_xaigEqConst (w k : ℕ) (x : BitString w) :
    (xaigEqConst w k).eval xaigInterpretation x 0 = decide (natOfBits x = k) := by
  by_cases hk : k < 2 ^ w
  · simp only [xaigEqConst, hk, ↓reduceIte, Circuit.eval_comp, eval_xaigNotWire, eval_xaigOrTree,
      Circuit.eval_pi, eval_xaigLit]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, decide_eq_true_eq]
    constructor
    · intro h
      have hbits : x = binOfNat w k := by
        funext i
        have hi := h i
        cases hx : x i <;> cases htb : k.testBit i.val <;> simp_all [binOfNat_apply]
      rw [hbits, natOfBits_binOfNat hk]
    · intro heq i
      have hbi : x i = k.testBit i.val := by
        have := congrFun (binOfNat_natOfBits x) i
        rw [heq] at this
        exact this.symm
      rw [hbi]
      cases k.testBit i.val <;> decide
  · simp only [xaigEqConst, hk, ↓reduceIte, Circuit.eval_oneGate, xaigInterpretation_const]
    symm
    refine decide_eq_false fun h => hk ?_
    rw [← h]
    exact natOfBits_lt x

/-- **Integer factorization circuit (`main.tex:555-571`)**: given `k : ℕ`, constructs an XAIG
circuit on two `(n - 1)`-bit inputs `p, q` (where `n = Nat.log 2 k + 1` is the bit length of
`k`, so `n - 1 = Nat.log 2 k`) checking `p * q = k`. -/
def factorizationCircuitXAIG (k : ℕ) :
    Circuit xaigSignature (Nat.log 2 k + Nat.log 2 k) 1 :=
  (xaigEqConst (Nat.log 2 k + Nat.log 2 k) k).comp (xaigMult (Nat.log 2 k))

/-- Evaluation of `factorizationCircuitXAIG k` on `(p, q)`. -/
theorem eval_factorizationCircuitXAIG (k : ℕ) (p q : BitString (Nat.log 2 k)) :
    (factorizationCircuitXAIG k).eval xaigInterpretation (Fin.append p q) 0 =
      decide (natOfBits p * natOfBits q = k) := by
  rw [factorizationCircuitXAIG, Circuit.eval_comp, eval_xaigEqConst, xaigMult_computes,
    natOfBits_multFun]

/-- **Factorization Circuit-SAT characterization (`main.tex:560-563`)**: for every `k`,
`factorizationCircuitXAIG k` is satisfiable iff there exist `(n - 1)`-bit non-negative integers
`p, q < 2^(n - 1)` with `p * q = k`. -/
theorem isCircuitSat_factorizationCircuitXAIG_iff_exists_mul (k : ℕ) :
    IsCircuitSat (factorizationCircuitXAIG k) xaigInterpretation ↔
      ∃ p q : ℕ, p < 2 ^ Nat.log 2 k ∧ q < 2 ^ Nat.log 2 k ∧ p * q = k := by
  rw [isCircuitSat_iff]
  constructor
  · rintro ⟨xy, hsat⟩
    rw [← append_fstBits_sndBits xy, eval_factorizationCircuitXAIG, decide_eq_true_eq] at hsat
    exact ⟨natOfBits (fstBits xy), natOfBits (sndBits xy), natOfBits_lt _, natOfBits_lt _, hsat⟩
  · rintro ⟨p, q, hp, hq, hmul⟩
    refine ⟨Fin.append (binOfNat (Nat.log 2 k) p) (binOfNat (Nat.log 2 k) q), ?_⟩
    rw [eval_factorizationCircuitXAIG, natOfBits_binOfNat hp, natOfBits_binOfNat hq,
      decide_eq_true_eq]
    exact hmul

/-- **Factorization reduction to Circuit SAT (`main.tex:558-565`)**: for every integer `k ≥ 2`,
`factorizationCircuitXAIG k` is satisfiable if and only if `k` is composite (`¬ Nat.Prime k`). -/
theorem isCircuitSat_factorizationCircuitXAIG_iff_not_prime {k : ℕ} (hk : 2 ≤ k) :
    IsCircuitSat (factorizationCircuitXAIG k) xaigInterpretation ↔ ¬ Nat.Prime k := by
  rw [isCircuitSat_factorizationCircuitXAIG_iff_exists_mul]
  have hlog_le : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hlog_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self one_lt_two k
  constructor
  · rintro ⟨p, q, hp, hq, hmul⟩ hprime
    rcases hprime.eq_one_or_self_of_dvd p ⟨q, hmul.symm⟩ with rfl | rfl
    · rw [one_mul] at hmul
      omega
    · omega
  · intro hnotprime
    rw [Nat.prime_def_lt'] at hnotprime
    push Not at hnotprime
    obtain ⟨m, hm2, hmlt, hdvd⟩ := hnotprime hk
    obtain ⟨q, hqeq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · omega
      · omega
      · omega
    have hlt_pow : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a * b = k → a < 2 ^ Nat.log 2 k := by
      intro a b _ hb hab
      have h2a : 2 * a ≤ k := by
        calc 2 * a ≤ b * a := Nat.mul_le_mul_right a hb
          _ = a * b := Nat.mul_comm b a
          _ = k := hab
      rw [pow_succ] at hlog_lt
      omega
    exact ⟨m, q, hlt_pow m q hm2 hq2 hqeq.symm,
      hlt_pow q m hq2 hm2 (by rw [Nat.mul_comm]; exact hqeq.symm), hqeq.symm⟩

/-- **Factor recovery (`main.tex:564-565`)**: any satisfying assignment of
`factorizationCircuitXAIG k` (for `k ≥ 2`) yields a nontrivial factorization `p * q = k` with
`1 < p < k` and `1 < q < k`. -/
theorem factorizationCircuitXAIG_factors {k : ℕ} (hk : 2 ≤ k)
    {xy : BitString (Nat.log 2 k + Nat.log 2 k)}
    (hsat : (factorizationCircuitXAIG k).eval xaigInterpretation xy 0 = true) :
    let p := natOfBits (fstBits xy)
    let q := natOfBits (sndBits xy)
    p * q = k ∧ 1 < p ∧ p < k ∧ 1 < q ∧ q < k := by
  have hlog_le : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  rw [← append_fstBits_sndBits xy, eval_factorizationCircuitXAIG, decide_eq_true_eq] at hsat
  have hp_lt : natOfBits (fstBits xy) < 2 ^ Nat.log 2 k := natOfBits_lt _
  have hq_lt : natOfBits (sndBits xy) < 2 ^ Nat.log 2 k := natOfBits_lt _
  have hp_gt : 1 < natOfBits (fstBits xy) := by
    by_contra h
    have hp_le : natOfBits (fstBits xy) ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp_le with h0 | h1
    · rw [h0, zero_mul] at hsat; omega
    · rw [h1, one_mul] at hsat; omega
  have hq_gt : 1 < natOfBits (sndBits xy) := by
    by_contra h
    have hq_le : natOfBits (sndBits xy) ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with h0 | h1
    · rw [h0, mul_zero] at hsat; omega
    · rw [h1, mul_one] at hsat; omega
  exact ⟨hsat, hp_gt, hp_lt.trans_le hlog_le, hq_gt, hq_lt.trans_le hlog_le⟩

/-! ### Section 3.4: Database Count and Generalized NPN Classification (`main.tex:679-731`) -/

/-- **Database function count (`main.tex:686`)**: the number of unordered `m`-tuples (`1 ≤ m ≤ 3`)
of `n`-input Boolean functions (`n ∈ {2, 3}`) is `∑_{n=2}^3 ∑_{m=1}^3 C(2^(2^n), m) = 2,797,112`. -/
theorem database_function_count :
    ∑ n ∈ ({2, 3} : Finset ℕ), ∑ m ∈ ({1, 2, 3} : Finset ℕ),
      Nat.choose (2 ^ (2 ^ n)) m = 2797112 := by
  have h1 : ∀ N : ℕ, Nat.choose N 1 = N := Nat.choose_one_right
  have h2 : ∀ N : ℕ, Nat.choose N 2 = N * (N - 1) / 2 := Nat.choose_two_right
  have h3 : ∀ N : ℕ, Nat.choose N 3 = N * (N - 1) * (N - 2) / 6 := fun N => by
    have hmul : Nat.choose N 3 * 3 = Nat.choose N 2 * (N - 2) :=
      Nat.choose_succ_right_eq N 2
    have hdiv2 : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
    rw [h2] at hmul
    have hrhs : 2 * (N * (N - 1) / 2 * (N - 2)) = N * (N - 1) * (N - 2) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdiv2]
    have h6 : 6 * Nat.choose N 3 = N * (N - 1) * (N - 2) := by
      have hmul2 : 2 * (Nat.choose N 3 * 3) = 2 * (N * (N - 1) / 2 * (N - 2)) :=
        congrArg (2 * ·) hmul
      rw [hrhs] at hmul2
      omega
    omega
  simp only [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)), h1, h2, h3]
  decide

/-- **Generalized NPN (NPNO) equivalence (`main.tex:687-696`)**: two functions `f, g ∈ B_{n,m}`
are equivalent if `g` is obtained from `f` by permuting and negating inputs and permuting and
negating outputs. -/
def NPNOEquiv {n m : ℕ} (f g : BitString n → BitString m) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (α : BitString n) (σ : Equiv.Perm (Fin m)) (β : BitString m),
    ∀ x j, g x j = (f (fun i => x (π i) ^^ α i) (σ j) ^^ β j)

/-- Characterization of `NPNOEquiv`. -/
theorem npnoEquiv_iff {n m : ℕ} {f g : BitString n → BitString m} :
    NPNOEquiv f g ↔
      ∃ (π : Equiv.Perm (Fin n)) (α : BitString n) (σ : Equiv.Perm (Fin m)) (β : BitString m),
        ∀ x j, g x j = (f (fun i => x (π i) ^^ α i) (σ j) ^^ β j) :=
  Iff.rfl

/-- `NPNOEquiv` is an equivalence relation on `B_{n,m}` (`main.tex:695`). -/
theorem equivalence_npnoEquiv {n m : ℕ} : Equivalence (NPNOEquiv (n := n) (m := m)) where
  refl f := ⟨Equiv.refl _, fun _ => false, Equiv.refl _, fun _ => false, fun x j => by simp⟩
  symm := by
    rintro f g ⟨π, α, σ, β, h⟩
    refine ⟨π.symm, fun i => α (π.symm i), σ.symm, fun j => β (σ.symm j), fun x j => ?_⟩
    have hstep := h (fun k => x (π.symm k) ^^ α (π.symm k)) (σ.symm j)
    have hx : (fun i => (x (π.symm (π i)) ^^ α (π.symm (π i))) ^^ α i) = x := by
      funext i
      simp only [Equiv.symm_apply_apply]
      cases x i <;> cases α i <;> rfl
    rw [hx, Equiv.apply_symm_apply] at hstep
    rw [hstep]
    dsimp only
    cases f x j <;> cases β (σ.symm j) <;> rfl
  trans := by
    rintro f g h ⟨π₁, α₁, σ₁, β₁, h₁⟩ ⟨π₂, α₂, σ₂, β₂, h₂⟩
    refine ⟨π₁.trans π₂, fun i => α₂ (π₁ i) ^^ α₁ i, σ₂.trans σ₁,
      fun j => β₁ (σ₂ j) ^^ β₂ j, fun x j => ?_⟩
    rw [h₂ x j, h₁ (fun i => x (π₂ i) ^^ α₂ i) (σ₂ j)]
    have hx : (fun i => (x (π₂ (π₁ i)) ^^ α₂ (π₁ i)) ^^ α₁ i) =
        (fun i => x ((π₁.trans π₂) i) ^^ (α₂ (π₁ i) ^^ α₁ i)) := by
      funext i
      simp only [Equiv.trans_apply, Bool.xor_assoc]
    rw [hx]
    simp only [Equiv.trans_apply, Bool.xor_assoc]

private theorem xaigComplexity_le_of_npnoEquiv {n m : ℕ} {f g : BitString n → BitString m}
    (h : NPNOEquiv f g) : xaigComplexity g ≤ xaigComplexity f := by
  rcases h with ⟨π, α, σ, β, hfg⟩
  obtain ⟨c, hc, hsize⟩ := exists_computes_binarySize_eq xaigInterpretation f
  let inLayer : Circuit xaigSignature n n := Circuit.pi fun i => xaigLit (π i) (α i)
  let outLayer : Circuit xaigSignature m m := Circuit.pi fun j => xaigLit (σ j) (β j)
  let d : Circuit xaigSignature n m := outLayer.comp (c.comp inLayer)
  have hd : d.Computes xaigInterpretation g := by
    intro x
    funext j
    simp only [d, outLayer, inLayer, Circuit.eval_comp, Circuit.eval_pi, eval_xaigLit]
    rw [hc]
    exact (hfg x j).symm
  have hdsize : binarySize d = binarySize c := by
    simp [d, outLayer, inLayer]
  calc xaigComplexity g ≤ binarySize d := binaryComplexity_le_of_computes d hd
    _ = binarySize c := hdsize
    _ = xaigComplexity f := hsize

/-- **Generalized NPN XAIG-size invariance (`main.tex:694`)**: equivalent Boolean functions have
the exact same minimum XAIG circuit size. -/
theorem xaigComplexity_eq_of_npnoEquiv {n m : ℕ} {f g : BitString n → BitString m}
    (h : NPNOEquiv f g) : xaigComplexity f = xaigComplexity g :=
  le_antisymm (xaigComplexity_le_of_npnoEquiv (equivalence_npnoEquiv.symm h))
    (xaigComplexity_le_of_npnoEquiv h)

private theorem aigComplexity_le_of_npnoEquiv {n m : ℕ} {f g : BitString n → BitString m}
    (h : NPNOEquiv f g) : aigComplexity g ≤ aigComplexity f := by
  rcases h with ⟨π, α, σ, β, hfg⟩
  obtain ⟨c, hc, hsize⟩ := exists_computes_binarySize_eq aigInterpretation f
  let inLayer : Circuit aigSignature n n := Circuit.pi fun i => aigLit (π i) (α i)
  let outLayer : Circuit aigSignature m m := Circuit.pi fun j => aigLit (σ j) (β j)
  let d : Circuit aigSignature n m := outLayer.comp (c.comp inLayer)
  have hd : d.Computes aigInterpretation g := by
    intro x
    funext j
    simp only [d, outLayer, inLayer, Circuit.eval_comp, Circuit.eval_pi, eval_aigLit]
    rw [hc]
    exact (hfg x j).symm
  have hdsize : binarySize d = binarySize c := by
    simp [d, outLayer, inLayer]
  calc aigComplexity g ≤ binarySize d := binaryComplexity_le_of_computes d hd
    _ = binarySize c := hdsize
    _ = aigComplexity f := hsize

/-- **Generalized NPN AIG-size invariance (`main.tex:694`)**: equivalent Boolean functions have
the exact same minimum AIG circuit size. -/
theorem aigComplexity_eq_of_npnoEquiv {n m : ℕ} {f g : BitString n → BitString m}
    (h : NPNOEquiv f g) : aigComplexity f = aigComplexity g :=
  le_antisymm (aigComplexity_le_of_npnoEquiv (equivalence_npnoEquiv.symm h))
    (aigComplexity_le_of_npnoEquiv h)

/-- **Generalized NPN full-basis (`B₁ ∪ B₂`) size invariance (`main.tex:694`)**. -/
theorem fullBinComplexity_eq_of_npnoEquiv {n m : ℕ} {f g : BitString n → BitString m}
    (h : NPNOEquiv f g) : fullBinComplexity f = fullBinComplexity g := by
  rw [fullBinComplexity_eq_xaigComplexity, fullBinComplexity_eq_xaigComplexity]
  exact xaigComplexity_eq_of_npnoEquiv h

/-- **Generalized NPN non-XOR basis size invariance (`main.tex:694`)**. -/
theorem nonXorBinComplexity_eq_of_npnoEquiv {n m : ℕ} {f g : BitString n → BitString m}
    (h : NPNOEquiv f g) : nonXorBinComplexity f = nonXorBinComplexity g := by
  rw [nonXorBinComplexity_eq_aigComplexity, nonXorBinComplexity_eq_aigComplexity]
  exact aigComplexity_eq_of_npnoEquiv h

end Papers.arxiv_2412_14933
