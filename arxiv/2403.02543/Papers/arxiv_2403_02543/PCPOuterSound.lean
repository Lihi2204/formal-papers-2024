module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import Papers.arxiv_2403_02543.PCPOuterCore

import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.LowDegreeTest
import Papers.arxiv_2403_02543.PCPAlgebra
import Papers.arxiv_2403_02543.PCPOuterCodec

/-!
# Soundness of the Seven-Query Outer Low-Degree PCP

This module proves that the seven-query outer low-degree PCP verifier accepts any unsatisfiable
succinct 3CNF formula with probability at most `799 / 800`, using the Friedl–Sudan low-degree test
(`multivariate_ldt`), its vector form (`vector_ldt_of_ldt`), line self-correction, and the
Boolean-cube Combinatorial Nullstellensatz.

## Main results

* `Papers.arxiv_2403_02543.outer_sound_of_not_satisfiable`: soundness upper bound `799 / 800`
  for any unsatisfiable succinct 3CNF formula.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Cslib.Complexity Cslib.Complexity.MIP Turing.MultiTapeTM MvPolynomial
open scoped BigOperators

/-! ### Coordinate Splitting Equivalences -/

private def outerPrefixEquiv {K M : ℕ} (hKM : K ≤ M) (α : Type*) :
    (Fin M → α) ≃ (Fin K → α) × (Fin (M - K) → α) where
  toFun y := (fun i => y ⟨i.val, by omega⟩, fun j => y ⟨K + j.val, by omega⟩)
  invFun q i := if h : i.val < K then q.1 ⟨i.val, h⟩ else q.2 ⟨i.val - K, by omega⟩
  left_inv y := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp only; omega
  right_inv q := by
    refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun j => ?_)
    have hnot : ¬ K + j.val < K := by omega
    simp [hnot]

private def outerTripletEquiv (m : ℕ) (α : Type*) :
    (Fin (2 * m + 1) → α) ≃ (Fin m → α) × (Fin m → α) × α where
  toFun w := (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨m + i.val, by omega⟩, w ⟨2 * m, by omega⟩)
  invFun q i :=
    if h1 : i.val < m then q.1 ⟨i.val, h1⟩
    else if h2 : i.val < 2 * m then q.2.1 ⟨i.val - m, by omega⟩
    else q.2.2
  left_inv w := by
    funext i; dsimp only; split_ifs with h1 h2
    · rfl
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega
  right_inv q := by
    refine Prod.ext (funext fun i => by simp [i.isLt]) (Prod.ext (funext fun i => ?_) ?_)
    · have h1 : ¬ m + i.val < m := by omega
      have h2 : m + i.val < 2 * m := by omega
      simp [h1, h2]
    · have h1 : ¬ 2 * m < m := by omega
      simp [h1]

private abbrev outerSCRest (N L : ℕ) (r : Fin 3) : Type :=
  {k : Fin (2 * N + 3 * L + 3) //
    N ≤ k.val ∧ (∀ i : Fin L, k.val ≠ N + r.val * L + i.val) ∧ k.val ≠ N + 3 * L + r.val}

private def outerSelfCorrectEquiv (N L : ℕ) (r : Fin 3) (α : Type*) :
    (Fin (2 * N + 3 * L + 3) → α) ≃
      (Fin N → α) × ((Fin L → α) × α) × (outerSCRest N L r → α) where
  toFun y :=
    (fun i => y ⟨i.val, by omega⟩,
      (fun i => y ⟨N + r.val * L + i.val, by have := r.isLt; have := i.isLt; nlinarith⟩,
        y ⟨N + 3 * L + r.val, by omega⟩),
      fun k => y k.val)
  invFun q k :=
    if h1 : k.val < N then q.1 ⟨k.val, h1⟩
    else if h2 : N + r.val * L ≤ k.val ∧ k.val < N + r.val * L + L then
      q.2.1.1 ⟨k.val - (N + r.val * L), by omega⟩
    else if h3 : k.val = N + 3 * L + r.val then q.2.1.2
    else q.2.2 ⟨k, by omega, fun i hki => by omega, h3⟩
  left_inv y := by
    funext k; dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; ext; dsimp only; omega
    · congr 1; ext; exact h3.symm
    · rfl
  right_inv q := by
    refine Prod.ext (funext fun i => by simp [i.isLt])
      (Prod.ext (Prod.ext (funext fun i => ?_) ?_) (funext fun ⟨k, hk1, hk2, hk3⟩ => ?_))
    · have h1 : ¬ N + r.val * L + i.val < N := by omega
      have h2 : N + r.val * L ≤ N + r.val * L + i.val ∧
          N + r.val * L + i.val < N + r.val * L + L := by omega
      simp [h1, h2]
    · have h1 : ¬ N + 3 * L + r.val < N := by omega
      have h2 : ¬ (N + r.val * L ≤ N + 3 * L + r.val ∧
          N + 3 * L + r.val < N + r.val * L + L) := by
        intro ⟨_, hlt⟩
        have hr2 : r.val + 1 ≤ 3 := by omega
        have hmul : (r.val + 1) * L ≤ 3 * L := Nat.mul_le_mul_right L hr2
        nlinarith
      simp [h1, h2]
    · have h1 : ¬ k.val < N := by omega
      have h2 : ¬ (N + r.val * L ≤ k.val ∧ k.val < N + r.val * L + L) := by
        intro h; exact hk2 ⟨k.val - (N + r.val * L), by omega⟩ (by dsimp only; omega)
      simp [h1, h2, hk3]

/-! ### Decoded Oracle Tables and Algebraic Acceptance Predicate -/

private def outerAtab (p b L : ℕ) (pf : ℕ → List Bool) (x : Fin L → ZMod p) : ZMod p :=
  ((unpackNatList p b 1 (pf (encTableAddr 0 p b (List.ofFn fun i => (x i).val)))).getD 0 0 : ZMod p)

private noncomputable def outerGA (p b L : ℕ) (pf : ℕ → List Bool)
    (u v : Fin L → ZMod p) : Polynomial (ZMod p) :=
  let cs := unpackNatList p b (L + 1)
    (pf (encTableAddr 1 p b ((List.ofFn fun i => (u i).val) ++ List.ofFn fun i => (v i).val)))
  ∑ j : Fin (L + 1), Polynomial.C ((cs.getD j.val 0 : ℕ) : ZMod p) * Polynomial.X ^ j.val

private def outerBtab (p b N : ℕ) (pf : ℕ → List Bool)
    (z : Fin N → ZMod p) : Fin N → ZMod p :=
  let bs := unpackNatList p b N (pf (encTableAddr 2 p b (List.ofFn fun i => (z i).val)))
  fun i => ((bs.getD i.val 0 : ℕ) : ZMod p)

private noncomputable def outerGQ (p b N D_Q : ℕ) (pf : ℕ → List Bool)
    (u v : Fin (N + 1) → ZMod p) : Polynomial (ZMod p) :=
  let cs := unpackNatList p b (D_Q + 1)
    (pf (encTableAddr 3 p b ((List.ofFn fun i => (u i).val) ++ List.ofFn fun i => (v i).val)))
  ∑ j : Fin (D_Q + 1), Polynomial.C ((cs.getD j.val 0 : ℕ) : ZMod p) * Polynomial.X ^ j.val

private theorem outerGA_natDegree_le (p b L : ℕ) [Fact p.Prime] (pf : ℕ → List Bool)
    (u v : Fin L → ZMod p) : (outerGA p b L pf u v).natDegree ≤ L := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]; omega

private theorem outerGQ_natDegree_le (p b N D_Q : ℕ) [Fact p.Prime] (pf : ℕ → List Bool)
    (u v : Fin (N + 1) → ZMod p) : (outerGQ p b N D_Q pf u v).natDegree ≤ D_Q := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]; omega

private def outerZOf {N L p : ℕ} (y : Fin (2 * N + 3 * L + 3) → ZMod p) : Fin N → ZMod p :=
  fun i => y ⟨i.val, by omega⟩

private def outerUOf {Q L S p : ℕ} (c : Circuit signature Q (3 * (L + 1))) (hS : c.size = S)
    (y : Fin (2 * (Q + S) + 3 * L + 3) → ZMod p) (r : Fin 3) : Fin L → ZMod p :=
  fun i => outerZOf y ⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat,
    by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.addressWire L r i)); omega⟩

private def outerVOf {N L p : ℕ} (y : Fin (2 * N + 3 * L + 3) → ZMod p) (r : Fin 3) :
    Fin L → ZMod p :=
  fun i => y ⟨N + r.val * L + i.val, by have := r.isLt; have := i.isLt; nlinarith⟩

private def outerTOf {N L p : ℕ} (y : Fin (2 * N + 3 * L + 3) → ZMod p) (r : Fin 3) : ZMod p :=
  y ⟨N + 3 * L + r.val, by omega⟩

private def outerAccZMod {Q L S : ℕ} (c : Circuit signature Q (3 * (L + 1))) (hS : c.size = S)
    (D_Q p b : ℕ) (pf : ℕ → List Bool) (sel : Bool × Bool)
    (y : Fin (2 * (Q + S) + 3 * L + 3) → ZMod p) : Prop :=
  let N := Q + S
  let Atab := outerAtab p b L pf
  let GA := outerGA p b L pf
  let Btab := outerBtab p b N pf
  let GQ := outerGQ p b N D_Q pf
  if !sel.1 && !sel.2 then
    let u : Fin L → ZMod p := fun i => y ⟨i.val, by omega⟩
    let v : Fin L → ZMod p := fun i => y ⟨L + i.val, by omega⟩
    let t : ZMod p := y ⟨2 * L, by omega⟩
    v = 0 ∨ Atab (u + t • v) = (GA u v).eval t
  else if !sel.1 && sel.2 then
    let u : Fin (N + 1) → ZMod p := fun i => y ⟨i.val, by omega⟩
    let v : Fin (N + 1) → ZMod p := fun i => y ⟨N + 1 + i.val, by omega⟩
    let s : ZMod p := y ⟨2 * (N + 1), by omega⟩
    v = 0 ∨ packVector Btab (u + s • v) = (GQ u v).eval s
  else
    outerVOf y 0 = 0 ∨ outerVOf y 1 = 0 ∨ outerVOf y 2 = 0 ∨
    outerTOf y 0 = 0 ∨ outerTOf y 1 = 0 ∨ outerTOf y 2 = 0 ∨
    ((∀ r : Fin 3, (GA (outerUOf c hS y r) (outerVOf y r)).eval (outerTOf y r) =
        Atab (outerUOf c hS y r + outerTOf y r • outerVOf y r)) ∧
      MvPolynomial.eval (fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩)
        (gateTracePoly (ZMod p) c) *
        (∏ r : Fin 3,
          let sVal := outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
            by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
          let vVal := (GA (outerUOf c hS y r) (outerVOf y r)).eval 0
          sVal * (1 - vVal) + (1 - sVal) * vVal) =
        ∑ i : Fin N, ((outerZOf y i) ^ 2 - outerZOf y i) * Btab (outerZOf y) i)

/-! ### Uniform Marginalization, LDT Error, and Self-Correction Helpers -/

private theorem card_filter_prefix_div {p K M : ℕ} [NeZero p] (hKM : K ≤ M)
    (P : (Fin K → ZMod p) → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun y : Fin M → ZMod p =>
        P fun i : Fin K => y ⟨i.val, by omega⟩).card : ℝ) / ((p : ℝ) ^ M) =
    ((Finset.univ.filter fun w : Fin K → ZMod p => P w).card : ℝ) / ((p : ℝ) ^ K) := by
  have hp_pos : 0 < p := NeZero.pos p
  let e := outerPrefixEquiv hKM (ZMod p)
  have hcard : (Finset.univ.filter fun y : Fin M → ZMod p =>
        P fun i : Fin K => y ⟨i.val, by omega⟩).card =
      (Finset.univ.filter fun w : Fin K → ZMod p => P w).card * p ^ (M - K) := by
    have h1 : (Finset.univ.filter fun y : Fin M → ZMod p =>
          P fun i : Fin K => y ⟨i.val, by omega⟩).card =
        (Finset.univ.filter fun q : (Fin K → ZMod p) × (Fin (M - K) → ZMod p) => P q.1).card :=
      Finset.card_bij (fun y _ => e y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun q hq => ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hq1 : (e (e.symm q)).1 = q.1 := congrArg Prod.fst (e.apply_symm_apply q)
          simpa [e, outerPrefixEquiv, hq1] using (Finset.mem_filter.mp hq).2⟩,
          e.apply_symm_apply q⟩)
    rw [h1, Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : P w
    · simp only [hw, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, smul_eq_mul, mul_one, one_mul]
    · simp only [hw, ↓reduceIte, Finset.sum_const_zero, zero_mul]
  rw [hcard, Nat.cast_mul, Nat.cast_pow]
  have hpow : (p : ℝ) ^ M = (p : ℝ) ^ K * (p : ℝ) ^ (M - K) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  exact mul_div_mul_right _ _ (by positivity)

private theorem linePointError_lt_of_acc_gt {p m M : ℕ} [Fact p.Prime]
    (hp100 : 100 ≤ p) (hm1 : 1 ≤ m) (h2m : 2 * m + 1 ≤ M)
    (f : (Fin m → ZMod p) → ZMod p)
    (G : (Fin m → ZMod p) → (Fin m → ZMod p) → Polynomial (ZMod p))
    (hacc : 199 / 200 - 1 / 1000000 <
      ((Finset.univ.filter fun y : Fin M → ZMod p =>
        (fun i : Fin m => y ⟨m + i.val, by omega⟩) = 0 ∨
        f ((fun i : Fin m => y ⟨i.val, by omega⟩) +
          y ⟨2 * m, by omega⟩ • (fun i : Fin m => y ⟨m + i.val, by omega⟩)) =
          (G (fun i : Fin m => y ⟨i.val, by omega⟩)
            (fun i : Fin m => y ⟨m + i.val, by omega⟩)).eval (y ⟨2 * m, by omega⟩)).card : ℝ) /
        ((p : ℝ) ^ M)) :
    linePointError f G < 6 / 1000 := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let e3 := outerTripletEquiv m (ZMod p)
  have hm := card_filter_prefix_div (p := p) h2m (fun w : Fin (2 * m + 1) → ZMod p =>
    (e3 w).2.1 = 0 ∨
      f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) = (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2)
  have hacc' : 199 / 200 - 1 / 1000000 <
      ((Finset.univ.filter fun y : Fin M → ZMod p =>
        (e3 fun i => y ⟨i.val, by omega⟩).2.1 = 0 ∨
        f ((e3 fun i => y ⟨i.val, by omega⟩).1 +
          (e3 fun i => y ⟨i.val, by omega⟩).2.2 • (e3 fun i => y ⟨i.val, by omega⟩).2.1) =
          (G (e3 fun i => y ⟨i.val, by omega⟩).1 (e3 fun i => y ⟨i.val, by omega⟩).2.1).eval
            (e3 fun i => y ⟨i.val, by omega⟩).2.2).card : ℝ) / ((p : ℝ) ^ M) := hacc
  rw [hm] at hacc'
  have hfail : ((Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
      (e3 w).2.1 ≠ 0 ∧ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) ≠
        (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2).card : ℝ) / ((p : ℝ) ^ (2 * m + 1)) <
      1 / 200 + 1 / 1000000 := by
    have htot : (Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
        (e3 w).2.1 = 0 ∨ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) =
          (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2).card +
        (Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
        (e3 w).2.1 ≠ 0 ∧ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) ≠
          (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2).card = p ^ (2 * m + 1) := by
      have hnot : (Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
          (e3 w).2.1 ≠ 0 ∧ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) ≠
            (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2) =
          Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
            ¬ ((e3 w).2.1 = 0 ∨ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) =
              (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2) := by
        ext w; simp [not_or]
      rw [hnot, Finset.card_filter_add_card_filter_not]
      simp [ZMod.card]
    have htot_r : (((Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
        (e3 w).2.1 = 0 ∨ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) =
          (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2).card : ℝ) / ((p : ℝ) ^ (2 * m + 1))) +
        (((Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
        (e3 w).2.1 ≠ 0 ∧ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) ≠
          (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2).card : ℝ) / ((p : ℝ) ^ (2 * m + 1))) = 1 := by
      rw [← add_div, ← Nat.cast_add, htot, Nat.cast_pow, div_self (by positivity)]
    linarith
  have hnum : (Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
      (e3 w).2.1 ≠ 0 ∧ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) ≠
        (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2).card =
      ∑ u : Fin m → ZMod p, ∑ v ∈ nonzeroDirs m (ZMod p),
        (Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card := by
    have h1 : (Finset.univ.filter fun w : Fin (2 * m + 1) → ZMod p =>
        (e3 w).2.1 ≠ 0 ∧ f ((e3 w).1 + (e3 w).2.2 • (e3 w).2.1) ≠
          (G (e3 w).1 (e3 w).2.1).eval (e3 w).2.2).card =
        (Finset.univ.filter fun q : (Fin m → ZMod p) × (Fin m → ZMod p) × ZMod p =>
          q.2.1 ≠ 0 ∧ f (q.1 + q.2.2 • q.2.1) ≠ (G q.1 q.2.1).eval q.2.2).card :=
      Finset.card_bij (fun w _ => e3 w)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => e3.injective h)
        (fun q hq => ⟨e3.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [e3.apply_symm_apply] using (Finset.mem_filter.mp hq).2⟩, e3.apply_symm_apply q⟩)
    rw [h1]
    simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [nonzeroDirs_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ≠ 0 <;> simp [hv]
  rw [linePointError_eq_sum_div]
  have hnd : ((nonzeroDirs m (ZMod p)).card : ℝ) = (p : ℝ) ^ m - 1 := by
    rw [card_nonzeroDirs, ZMod.card]
    have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
    rw [Nat.cast_sub hpm1]; simp
  have hnum_r : (∑ u : Fin m → ZMod p, ∑ v ∈ nonzeroDirs m (ZMod p),
      ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) /
      ((p : ℝ) ^ (2 * m + 1)) < 1 / 200 + 1 / 1000000 := by
    simpa only [hnum, Nat.cast_sum] using hfail
  have hpm_ge : (100 : ℝ) ≤ (p : ℝ) ^ m := by
    have h1 : 100 ≤ p ^ m := hp100.trans (Nat.le_self_pow (by omega) p)
    exact_mod_cast h1
  have hden_le : (99 / 100 : ℝ) * (p : ℝ) ^ (2 * m + 1) ≤
      ((Fintype.card (ZMod p) : ℝ) ^ m * ((nonzeroDirs m (ZMod p)).card : ℝ) *
        (Fintype.card (ZMod p) : ℝ)) := by
    rw [hnd, ZMod.card]
    have hpow : (p : ℝ) ^ (2 * m + 1) = (p : ℝ) ^ m * (p : ℝ) ^ m * (p : ℝ) := by
      rw [pow_succ, two_mul, pow_add]
    rw [hpow]
    have h1 : (99 / 100 : ℝ) * (p : ℝ) ^ m ≤ (p : ℝ) ^ m - 1 := by linarith
    have h2 : 0 ≤ (p : ℝ) ^ m * (p : ℝ) := by positivity
    nlinarith
  have hnum_nonneg : 0 ≤ ∑ u : Fin m → ZMod p, ∑ v ∈ nonzeroDirs m (ZMod p),
      ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdiv_le :
      (∑ u : Fin m → ZMod p, ∑ v ∈ nonzeroDirs m (ZMod p),
        ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) /
      ((Fintype.card (ZMod p) : ℝ) ^ m * ((nonzeroDirs m (ZMod p)).card : ℝ) *
        (Fintype.card (ZMod p) : ℝ)) ≤
      ((∑ u : Fin m → ZMod p, ∑ v ∈ nonzeroDirs m (ZMod p),
        ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) /
        ((p : ℝ) ^ (2 * m + 1))) / (99 / 100 : ℝ) :=
    calc _ ≤ (∑ u : Fin m → ZMod p, ∑ v ∈ nonzeroDirs m (ZMod p),
            ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) /
            ((99 / 100 : ℝ) * (p : ℝ) ^ (2 * m + 1)) :=
          div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le
      _ = _ := by rw [mul_comm (99 / 100 : ℝ), div_mul_eq_div_div]
  linarith

private theorem card_filter_coord_zero_div_le {p M : ℕ} [NeZero p]
    (hp10k : 10000 ≤ p) (idx : Fin M) :
    ((Finset.univ.filter fun y : Fin M → ZMod p => y idx = 0).card : ℝ) / ((p : ℝ) ^ M) ≤
      1 / 10000 := by
  have hp_pos : 0 < p := NeZero.pos p
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hcard : (Finset.univ.filter fun y : Fin M → ZMod p => y idx = 0).card * p = p ^ M := by
    let e := Equiv.piSplitAt idx (fun _ : Fin M => ZMod p)
    have h1 : (Finset.univ.filter fun y : Fin M → ZMod p => y idx = 0).card =
        Fintype.card ({j : Fin M // j ≠ idx} → ZMod p) :=
      Finset.card_bij (fun y _ => fun j => y j.val)
        (fun _ _ => Finset.mem_univ _)
        (fun y₁ h₁ y₂ h₂ h => funext fun x => if hx : x = idx then
          hx ▸ ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
          else congrFun h ⟨x, hx⟩)
        (fun g _ => ⟨fun x => if h : x = idx then 0 else g ⟨x, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          funext fun ⟨x, hx⟩ => by simp [hx]⟩)
    calc (Finset.univ.filter fun y : Fin M → ZMod p => y idx = 0).card * p
        = Fintype.card (ZMod p) * Fintype.card ({j : Fin M // j ≠ idx} → ZMod p) := by
            rw [h1, ZMod.card, mul_comm]
      _ = Fintype.card (ZMod p × ({j : Fin M // j ≠ idx} → ZMod p)) :=
        (Fintype.card_prod _ _).symm
      _ = Fintype.card (Fin M → ZMod p) := (Fintype.card_congr e).symm
      _ = p ^ M := by simp [ZMod.card]
  have hdiv : ((Finset.univ.filter fun y : Fin M → ZMod p => y idx = 0).card : ℝ) /
      ((p : ℝ) ^ M) = 1 / (p : ℝ) := by
    rw [div_eq_div_iff (by positivity) hp_r.ne', one_mul]
    exact_mod_cast hcard
  rw [hdiv]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp10k)

private theorem selfCorrect_branch_prob_le {N L p : ℕ} [Fact p.Prime]
    (hL : 1 ≤ L) (hp100 : 100 ≤ p) (hLp_nat : L * 10000 + 1 ≤ p)
    (Atab : (Fin L → ZMod p) → ZMod p) (Ap : MvPolynomial (Fin L) (ZMod p))
    (hAp_deg : Ap.totalDegree ≤ L)
    (hAp_err : pointError Atab (fun z => MvPolynomial.eval z Ap) < 24 / 1000)
    (GA : (Fin L → ZMod p) → (Fin L → ZMod p) → Polynomial (ZMod p))
    (hGA_deg : ∀ u v, (GA u v).natDegree ≤ L)
    (uMap : (Fin N → ZMod p) → Fin L → ZMod p) (r : Fin 3) :
    ((Finset.univ.filter fun y : Fin (2 * N + 3 * L + 3) → ZMod p =>
      outerVOf y r ≠ 0 ∧ outerTOf y r ≠ 0 ∧
        (GA (uMap (outerZOf y)) (outerVOf y r)).eval 0 ≠ MvPolynomial.eval (uMap (outerZOf y)) Ap ∧
      (GA (uMap (outerZOf y)) (outerVOf y r)).eval (outerTOf y r) =
        Atab (uMap (outerZOf y) + outerTOf y r • outerVOf y r)).card : ℝ) /
      ((p : ℝ) ^ (2 * N + 3 * L + 3)) ≤ 25 / 1000 := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set M := 2 * N + 3 * L + 3
  let eS := outerSelfCorrectEquiv N L r (ZMod p)
  have hRest_card : Fintype.card (outerSCRest N L r → ZMod p) = p ^ (M - N - L - 1) := by
    have htot := Fintype.card_congr eS
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
    have hpow : p ^ M = p ^ N * (p ^ L * p) * p ^ (M - N - L - 1) := by
      rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc (p ^ N) (p ^ L * p)] at htot
    rw [Fintype.card_fun, ZMod.card]
    have hpos : 0 < p ^ N * (p ^ L * p) := by positivity
    exact Nat.mul_left_cancel hpos htot.symm
  have hcard_eq :
      ((Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y r ≠ 0 ∧ outerTOf y r ≠ 0 ∧
        (GA (uMap (outerZOf y)) (outerVOf y r)).eval 0 ≠
          MvPolynomial.eval (uMap (outerZOf y)) Ap ∧
        (GA (uMap (outerZOf y)) (outerVOf y r)).eval (outerTOf y r) =
          Atab (uMap (outerZOf y) + outerTOf y r • outerVOf y r)).card : ℝ) =
      (∑ z : Fin N → ZMod p,
        (((nonzeroDirs L (ZMod p) ×ˢ (Finset.univ.erase (0 : ZMod p))).filter fun vt =>
          (GA (uMap z) vt.1).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
          (GA (uMap z) vt.1).eval vt.2 = Atab (uMap z + vt.2 • vt.1)).card : ℝ)) *
        ((p : ℝ) ^ (M - N - L - 1)) := by
    have hnat :
        (Finset.univ.filter fun y : Fin M → ZMod p =>
          outerVOf y r ≠ 0 ∧ outerTOf y r ≠ 0 ∧
          (GA (uMap (outerZOf y)) (outerVOf y r)).eval 0 ≠
            MvPolynomial.eval (uMap (outerZOf y)) Ap ∧
          (GA (uMap (outerZOf y)) (outerVOf y r)).eval (outerTOf y r) =
            Atab (uMap (outerZOf y) + outerTOf y r • outerVOf y r)).card =
        (∑ z : Fin N → ZMod p,
          ((nonzeroDirs L (ZMod p) ×ˢ (Finset.univ.erase (0 : ZMod p))).filter fun vt =>
            (GA (uMap z) vt.1).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
            (GA (uMap z) vt.1).eval vt.2 = Atab (uMap z + vt.2 • vt.1)).card) *
          p ^ (M - N - L - 1) := by
      have h1 : (Finset.univ.filter fun y : Fin M → ZMod p =>
            outerVOf y r ≠ 0 ∧ outerTOf y r ≠ 0 ∧
            (GA (uMap (outerZOf y)) (outerVOf y r)).eval 0 ≠
              MvPolynomial.eval (uMap (outerZOf y)) Ap ∧
            (GA (uMap (outerZOf y)) (outerVOf y r)).eval (outerTOf y r) =
              Atab (uMap (outerZOf y) + outerTOf y r • outerVOf y r)).card =
          (Finset.univ.filter fun q :
            (Fin N → ZMod p) × ((Fin L → ZMod p) × ZMod p) × (outerSCRest N L r → ZMod p) =>
            q.2.1.1 ≠ 0 ∧ q.2.1.2 ≠ 0 ∧
            (GA (uMap q.1) q.2.1.1).eval 0 ≠ MvPolynomial.eval (uMap q.1) Ap ∧
            (GA (uMap q.1) q.2.1.1).eval q.2.1.2 = Atab (uMap q.1 + q.2.1.2 • q.2.1.1)).card :=
        Finset.card_bij (fun y _ => eS y)
          (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => eS.injective h)
          (fun q hq => ⟨eS.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have ha := eS.apply_symm_apply q
            have hq1 : outerZOf (eS.symm q) = q.1 := congrArg Prod.fst ha
            have hqv : outerVOf (eS.symm q) r = q.2.1.1 := congrArg (fun x => x.2.1.1) ha
            have hqt : outerTOf (eS.symm q) r = q.2.1.2 := congrArg (fun x => x.2.1.2) ha
            simpa [hq1, hqv, hqt] using (Finset.mem_filter.mp hq).2⟩, eS.apply_symm_apply q⟩)
      rw [h1]
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hconst (v : Fin L → ZMod p) (t : ZMod p) :
          (∑ _w : outerSCRest N L r → ZMod p,
            if v ≠ 0 ∧ t ≠ 0 ∧
              (GA (uMap z) v).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
              (GA (uMap z) v).eval t = Atab (uMap z + t • v)
            then (1 : ℕ) else 0) =
          (if v ≠ 0 ∧ t ≠ 0 ∧
              (GA (uMap z) v).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
              (GA (uMap z) v).eval t = Atab (uMap z + t • v)
            then 1 else 0) * p ^ (M - N - L - 1) := by
        rw [Finset.sum_const, Finset.card_univ, hRest_card, smul_eq_mul, mul_comm]
      have hpull :
          (∑ v : Fin L → ZMod p, ∑ t : ZMod p, ∑ _w : outerSCRest N L r → ZMod p,
            if v ≠ 0 ∧ t ≠ 0 ∧
              (GA (uMap z) v).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
              (GA (uMap z) v).eval t = Atab (uMap z + t • v)
            then (1 : ℕ) else 0) =
          (∑ v : Fin L → ZMod p, ∑ t : ZMod p,
            if v ≠ 0 ∧ t ≠ 0 ∧
              (GA (uMap z) v).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
              (GA (uMap z) v).eval t = Atab (uMap z + t • v)
            then (1 : ℕ) else 0) * p ^ (M - N - L - 1) := by
        simp_rw [hconst, ← Finset.sum_mul]
      rw [hpull]
      congr 1
      rw [Finset.sum_product, nonzeroDirs_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ≠ 0
      · rw [ite_eq_left hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
        simp [hv, ht0]
      · simp [hv]
    rw [hnat, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  rw [hcard_eq]
  have hpowM : (p : ℝ) ^ M =
    ((p : ℝ) ^ N * ((p : ℝ) ^ L * (p : ℝ))) * (p : ℝ) ^ (M - N - L - 1) := by
    rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
  rw [hpowM, mul_div_mul_right _ _ (by positivity)]
  have hrow_sc (z : Fin N → ZMod p) :
      (((nonzeroDirs L (ZMod p) ×ˢ (Finset.univ.erase (0 : ZMod p))).filter fun vt =>
        (GA (uMap z) vt.1).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
        (GA (uMap z) vt.1).eval vt.2 = Atab (uMap z + vt.2 • vt.1)).card : ℝ) ≤
        (25 / 1000 : ℝ) * ((p : ℝ) ^ L * (p : ℝ)) := by
    have hsc := selfCorrect_point_error hL (uMap z) Atab Ap hAp_deg GA (fun v => hGA_deg (uMap z) v)
    rw [ZMod.card] at hsc
    have hnd_le : ((nonzeroDirs L (ZMod p)).card : ℝ) * ((p - 1 : ℕ) : ℝ) ≤
        (p : ℝ) ^ L * (p : ℝ) := by
      rw [card_nonzeroDirs, ZMod.card]
      have h1 : (p ^ L - 1) * (p - 1) ≤ p ^ L * p :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      exact_mod_cast h1
    have hnd_pos : (0 : ℝ) < ((nonzeroDirs L (ZMod p)).card : ℝ) * ((p - 1 : ℕ) : ℝ) := by
      rw [card_nonzeroDirs, ZMod.card]
      have h1 : 1 < p ^ L := (show 1 < p by omega).trans_le (Nat.le_self_pow (by omega) p)
      exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt h1) (by omega : 0 < p - 1)
    have hpL : (100 : ℝ) ≤ (p : ℝ) ^ L := by
      have hpL_nat : 100 ≤ p ^ L := hp100.trans (Nat.le_self_pow (by omega) p)
      exact_mod_cast hpL_nat
    have hratio : (p : ℝ) ^ L / ((p : ℝ) ^ L - 1) ≤ 100 / 99 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hLp : (L : ℝ) / ((p : ℝ) - 1) ≤ 1 / 10000 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
      have hLp_r : (L : ℝ) * 10000 + 1 ≤ (p : ℝ) := by exact_mod_cast hLp_nat
      rw [div_le_div_iff₀ (by linarith) (by norm_num), one_mul]
      linarith
    have hratio_nn : 0 ≤ (p : ℝ) ^ L / ((p : ℝ) ^ L - 1) :=
      div_nonneg (by positivity) (by linarith)
    have hbound : pointError Atab (fun w => MvPolynomial.eval w Ap) *
        ((p : ℝ) ^ L / ((p : ℝ) ^ L - 1)) + (L : ℝ) / ((p : ℝ) - 1) ≤ 25 / 1000 := by
      have hmul : pointError Atab (fun w => MvPolynomial.eval w Ap) *
          ((p : ℝ) ^ L / ((p : ℝ) ^ L - 1)) ≤ (24 / 1000) * (100 / 99) :=
        mul_le_mul hAp_err.le hratio hratio_nn (by norm_num)
      linarith
    have h1 : (((nonzeroDirs L (ZMod p) ×ˢ (Finset.univ.erase (0 : ZMod p))).filter fun vt =>
        (GA (uMap z) vt.1).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
        (GA (uMap z) vt.1).eval vt.2 = Atab (uMap z + vt.2 • vt.1)).card : ℝ) ≤
        (25 / 1000 : ℝ) * (((nonzeroDirs L (ZMod p)).card : ℝ) * ((p - 1 : ℕ) : ℝ)) :=
      (div_le_iff₀ hnd_pos).mp (hsc.trans hbound)
    exact h1.trans (mul_le_mul_of_nonneg_left hnd_le (by norm_num))
  calc (∑ z : Fin N → ZMod p,
        (((nonzeroDirs L (ZMod p) ×ˢ (Finset.univ.erase (0 : ZMod p))).filter fun vt =>
          (GA (uMap z) vt.1).eval 0 ≠ MvPolynomial.eval (uMap z) Ap ∧
          (GA (uMap z) vt.1).eval vt.2 = Atab (uMap z + vt.2 • vt.1)).card : ℝ)) /
        ((p : ℝ) ^ N * ((p : ℝ) ^ L * (p : ℝ)))
      ≤ (∑ _z : Fin N → ZMod p, (25 / 1000 : ℝ) * ((p : ℝ) ^ L * (p : ℝ))) /
          ((p : ℝ) ^ N * ((p : ℝ) ^ L * (p : ℝ))) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hrow_sc z) (by positivity)
    _ = 25 / 1000 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        have h1 : (p : ℝ) ^ N ≠ 0 := by positivity
        have h2 : (p : ℝ) ^ L * (p : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]

/-! ### Bridge from Concrete Bitstring Verifier to Algebraic Acceptance -/

private theorem outer_sound_bridge {Q L S R_pad : ℕ}
    (c : Circuit signature Q (3 * (L + 1))) (hS : c.size = S)
    {D_Q p b κ : ℕ} (hp_pos : 0 < p)
    (hR : 2 + (2 * (Q + S) + 3 * L + 3) * κ ≤ R_pad)
    (pf : ℕ → List Bool) :
    let N := Q + S
    let M := 2 * N + 3 * L + 3
    let cfg : OuterCfg := ⟨c.code, Q, L, S, N, D_Q, p, b, κ, M⟩
    ∀ (sel : Bool × Bool) (x : Fin M → Fin (2 ^ κ))
      (tail : Fin (R_pad - (2 + M * κ)) → Bool),
      let bits := [sel.1, sel.2] ++
        (List.ofFn x).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn tail
      ∀ hlen : bits.length = R_pad,
        outerVerdictCfg cfg (List.ofFn fun j : Fin R_pad => bits[j.val]'(hlen.symm ▸ j.isLt))
          ((outerQueriesCfg cfg
            (List.ofFn fun j : Fin R_pad => bits[j.val]'(hlen.symm ▸ j.isLt))).map pf) = true ↔
        outerAccZMod c hS D_Q p b pf sel (fun i => ((x i).val : ZMod p)) := by
  dsimp only
  have : NeZero p := ⟨hp_pos.ne'⟩
  set N := Q + S
  set M := 2 * N + 3 * L + 3
  set cfg : OuterCfg := ⟨c.code, Q, L, S, N, D_Q, p, b, κ, M⟩
  have hc_size : Q + c.size = N := by omega
  have hhorner_poly (d : ℕ) (cs : List ℕ) (hcs : cs.length = d + 1) (t : ZMod p) :
      ((hornerMod p t.val cs : ℕ) : ZMod p) =
        (∑ j : Fin (d + 1), Polynomial.C ((cs.getD j.val 0 : ℕ) : ZMod p) *
          Polynomial.X ^ j.val).eval t := by
    rw [natCast_hornerMod hp_pos, Polynomial.eval_finsetSum]
    refine Fintype.sum_equiv (finCongr hcs) _ _ fun j => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ZMod.natCast_zmod_val, finCongr_apply, Fin.val_cast, Fin.getElem_fin]
    rw [List.getD_eq_getElem _ _ j.isLt]
  intro sel x tail hlen
  set bits := [sel.1, sel.2] ++
    (List.ofFn x).flatMap (fun v => binaryWord κ v.val) ++ List.ofFn tail
  have hofFn : (List.ofFn fun j : Fin R_pad => bits[j.val]'(hlen.symm ▸ j.isLt)) = bits :=
    List.ext_getElem (by simp [hlen]) fun j _ _ => by simp
  rw [hofFn]
  obtain ⟨_, hs0, hs1, hxs⟩ := unpackNatList_of_chunks hp_pos hR sel x tail
  change bits.getD 0 false = sel.1 at hs0
  change bits.getD 1 false = sel.2 at hs1
  set y : Fin M → ZMod p := fun i => ((x i).val : ZMod p)
  have hval_y (i : Fin M) : (y i).val = (x i).val % p := by simp [y, ZMod.val_natCast]
  have hxs_y : unpackNatList p κ M (bits.drop 2) = List.ofFn fun i : Fin M => (y i).val := by
    rw [hxs]; congr 1; funext i; exact (hval_y i).symm
  have hall0_iff {m : ℕ} (v : Fin m → ZMod p) :
      ((List.ofFn fun i : Fin m => (v i).val).all (· == 0) = true) ↔ v = 0 := by
    simp only [List.all_eq_true, List.mem_ofFn, beq_iff_eq, forall_exists_index,
      forall_apply_eq_imp_iff, funext_iff, Pi.zero_apply]
    exact ⟨fun h i => (ZMod.val_eq_zero _).mp (h i), fun h i => by rw [h i, ZMod.val_zero]⟩
  have hslice (off len : ℕ) (hbound : off + len ≤ M) :
      ((List.ofFn fun i : Fin M => (y i).val).drop off).take len =
        List.ofFn fun i : Fin len => (y ⟨off + i.val, by omega⟩).val := by
    refine List.ext_getElem ?_ fun j hj _ => ?_
    · simp only [List.length_take, List.length_drop, List.length_ofFn]; omega
    · simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have hget (idx : ℕ) (hidx : idx < M) :
      (List.ofFn fun i : Fin M => (y i).val).getD idx 0 = (y ⟨idx, hidx⟩).val := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hidx), List.getElem_ofFn]
  have hvec_eq {m : ℕ} (u v : Fin m → ZMod p) (t : ZMod p) :
      vecAddSmulMod p t.val (List.ofFn fun i => (u i).val) (List.ofFn fun i => (v i).val) =
        List.ofFn fun i : Fin m => ((u + t • v) i).val := by
    rw [vecAddSmulMod_ofFn hp_pos]
    congr 1; funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_add, ZMod.val_mul]
    simp [Nat.add_mod, Nat.mul_mod]
  unfold outerAccZMod
  rw [outerVerdictCfg_eq, outerQueriesCfg_eq]
  dsimp only [cfg]
  simp only [hs0, hs1, hxs_y]
  by_cases h00 : (!sel.1 && !sel.2) = true
  · simp only [h00, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    have hu : (List.ofFn fun i : Fin M => (y i).val).take L =
        List.ofFn fun i : Fin L => (y ⟨i.val, by omega⟩).val := by
      simpa using hslice 0 L (by omega)
    have hv : ((List.ofFn fun i : Fin M => (y i).val).drop L).take L =
        List.ofFn fun i : Fin L => (y ⟨L + i.val, by omega⟩).val := hslice L L (by omega)
    have ht := hget (2 * L) (by omega)
    rw [hu, hv, ht, hvec_eq]
    by_cases hvz : (fun i : Fin L => y ⟨L + i.val, by omega⟩) = 0
    · have htrue := (hall0_iff _).mpr hvz
      simp [htrue, hvz]
    · have hfalse : ((List.ofFn fun i : Fin L => (y ⟨L + i.val, by omega⟩).val).all
          (· == 0)) = false := by
        cases h : ((List.ofFn fun i : Fin L => (y ⟨L + i.val, by omega⟩).val).all (· == 0))
        · rfl
        · exact absurd ((hall0_iff _).mp h) hvz
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hvz, false_or]
      set cGA := unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
        ((List.ofFn fun i : Fin L => (y ⟨i.val, by omega⟩).val) ++
          List.ofFn fun i : Fin L => (y ⟨L + i.val, by omega⟩).val)))
      set valA := (unpackNatList p b 1 (pf (encTableAddr 0 p b
        (List.ofFn fun i : Fin L => (((fun i : Fin L => y ⟨i.val, by omega⟩) +
          y ⟨2 * L, by omega⟩ • fun i : Fin L => y ⟨L + i.val, by omega⟩) i).val)))).getD 0 0
      have hvalA_lt : valA < p := by
        have h0lt : 0 < (unpackNatList p b 1 (pf (encTableAddr 0 p b
            (List.ofFn fun i : Fin L => (((fun i : Fin L => y ⟨i.val, by omega⟩) +
              y ⟨2 * L, by omega⟩ • fun i : Fin L => y ⟨L +
                i.val, by omega⟩) i).val)))).length := by
          rw [length_unpackNatList]; omega
        dsimp only [valA]; rw [List.getD_eq_getElem _ _ h0lt]
        exact mem_unpackNatList_lt hp_pos _ (List.getElem_mem h0lt)
      have hhor_lt : hornerMod p (y ⟨2 * L, by omega⟩).val cGA < p := hornerMod_lt hp_pos _
      constructor
      · intro heq
        have hcast : (valA : ZMod p) = ((hornerMod p (y ⟨2 * L, by omega⟩).val cGA : ℕ) :
            ZMod p) := congrArg Nat.cast heq
        rw [hhorner_poly L cGA (length_unpackNatList _ _ _ _)] at hcast
        exact hcast
      · intro hcast
        unfold outerAtab outerGA at hcast
        rw [← hhorner_poly L cGA (length_unpackNatList _ _ _ _)] at hcast
        have hzv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hvalA_lt,
          Nat.mod_eq_of_lt hhor_lt] at hzv
        exact hzv
  · by_cases h01 : (!sel.1 && sel.2) = true
    · simp only [h00, h01, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      have hu : (List.ofFn fun i : Fin M => (y i).val).take (N + 1) =
          List.ofFn fun i : Fin (N + 1) => (y ⟨i.val, by omega⟩).val := by
        simpa using hslice 0 (N + 1) (by omega)
      have hv : ((List.ofFn fun i : Fin M => (y i).val).drop (N + 1)).take (N + 1) =
          List.ofFn fun i : Fin (N + 1) => (y ⟨N + 1 + i.val, by omega⟩).val :=
        hslice (N + 1) (N + 1) (by omega)
      have hs := hget (2 * (N + 1)) (by omega)
      rw [hu, hv, hs, hvec_eq]
      set uV : Fin (N + 1) → ZMod p := fun i => y ⟨i.val, by omega⟩
      set vV : Fin (N + 1) → ZMod p := fun i => y ⟨N + 1 + i.val, by omega⟩
      set sV : ZMod p := y ⟨2 * (N + 1), by omega⟩
      by_cases hvz : vV = 0
      · have htrue : ((List.ofFn fun i : Fin (N + 1) => (vV i).val).all (· == 0)) = true :=
          (hall0_iff vV).mpr hvz
        dsimp only [vV] at htrue
        simp only [htrue, ↓reduceIte, hvz, true_or]
      · have hfalse : ((List.ofFn fun i : Fin (N + 1) => (vV i).val).all (· == 0)) = false := by
          cases h : ((List.ofFn fun i : Fin (N + 1) => (vV i).val).all (· == 0))
          · rfl
          · exact absurd ((hall0_iff vV).mp h) hvz
        dsimp only [vV] at hfalse
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hvz, false_or]
        have htakeN : (List.ofFn fun i : Fin (N + 1) => ((uV + sV • vV) i).val).take N =
            List.ofFn fun i : Fin N => ((uV + sV • vV) i.castSucc).val := by
          refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
            fun j _ _ => by simp only [List.getElem_take, List.getElem_ofFn]; rfl
        have hgetN : (List.ofFn fun i : Fin (N + 1) => ((uV + sV • vV) i).val).getD N 0 =
            ((uV + sV • vV) (Fin.last N)).val := by
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
        rw [htakeN, hgetN]
        set bVec := unpackNatList p b N (pf (encTableAddr 2 p b
          (List.ofFn fun i : Fin N => ((uV + sV • vV) i.castSucc).val)))
        set cGQ := unpackNatList p b (D_Q + 1) (pf (encTableAddr 3 p b
          ((List.ofFn fun i : Fin (N + 1) => (uV i).val) ++
            List.ofFn fun i : Fin (N + 1) => (vV i).val)))
        have hl_lt : hornerMod p ((uV + sV • vV) (Fin.last N)).val bVec < p :=
          hornerMod_lt hp_pos _
        have hr_lt : hornerMod p sV.val cGQ < p := hornerMod_lt hp_pos _
        have hpack_eq : ((hornerMod p ((uV + sV • vV) (Fin.last N)).val bVec : ℕ) : ZMod p) =
            packVector (outerBtab p b N pf) (uV + sV • vV) := by
          rw [natCast_hornerMod hp_pos]
          unfold outerBtab; rw [packVector_apply]
          refine Fintype.sum_equiv (finCongr (length_unpackNatList p b N _))
            _ _ fun i => ?_
          simp only [ZMod.natCast_zmod_val, finCongr_apply, Fin.val_cast, Fin.getElem_fin]
          rw [List.getD_eq_getElem _ _ i.isLt]
        constructor
        · intro heq
          have hcast : ((hornerMod p ((uV + sV • vV) (Fin.last N)).val bVec : ℕ) : ZMod p) =
              ((hornerMod p sV.val cGQ : ℕ) : ZMod p) := congrArg Nat.cast heq
          rw [hpack_eq, hhorner_poly D_Q cGQ (length_unpackNatList _ _ _ _)] at hcast
          exact hcast
        · intro hcast
          unfold outerGQ at hcast
          rw [← hpack_eq, ← hhorner_poly D_Q cGQ (length_unpackNatList _ _ _ _)] at hcast
          have hzv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hl_lt,
            Nat.mod_eq_of_lt hr_lt] at hzv
          exact hzv
    · simp only [h00, h01, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      have hz : (List.ofFn fun i : Fin M => (y i).val).take N =
          List.ofFn fun i : Fin N => (outerZOf y i).val := by
        simpa [outerZOf] using hslice 0 N (by omega)
      have hv0 : ((List.ofFn fun i : Fin M => (y i).val).drop N).take L =
          List.ofFn fun i : Fin L => (outerVOf y 0 i).val := by
        simpa [outerVOf] using hslice N L (by omega)
      have hv1 : ((List.ofFn fun i : Fin M => (y i).val).drop (N + L)).take L =
          List.ofFn fun i : Fin L => (outerVOf y 1 i).val := by
        simpa [outerVOf] using hslice (N + L) L (by omega)
      have hv2 : ((List.ofFn fun i : Fin M => (y i).val).drop (N + 2 * L)).take L =
          List.ofFn fun i : Fin L => (outerVOf y 2 i).val := by
        simpa [outerVOf] using hslice (N + 2 * L) L (by omega)
      have ht0 : (List.ofFn fun i : Fin M => (y i).val).getD (N + 3 * L) 0 = (outerTOf y 0).val :=
        hget (N + 3 * L) (by omega)
      have ht1 : (List.ofFn fun i : Fin M => (y i).val).getD (N + 3 * L + 1) 0 =
          (outerTOf y 1).val := hget (N + 3 * L + 1) (by omega)
      have ht2 : (List.ofFn fun i : Fin M => (y i).val).getD (N + 3 * L + 2) 0 =
          (outerTOf y 2).val := hget (N + 3 * L + 2) (by omega)
      rw [hz, hv0, hv1, hv2, ht0, ht1, ht2]
      have haddr (r : Fin 3) :
          addrVecOf cfg (List.ofFn fun i : Fin N => (outerZOf y i).val) r.val =
            List.ofFn fun i : Fin L => (outerUOf c hS y r i).val := by
        refine List.ext_getElem (by simp [addrVecOf_eq, cfg]) fun j hj _ => ?_
        have hjL : j < L := by simpa [addrVecOf_eq, cfg] using hj
        have hidx : r.val * (L + 1) + j < 3 * (L + 1) :=
          (SuccinctVerifier.addressWire L r ⟨j, hjL⟩).isLt
        have hcode2 : cfg.code.2.getD (r.val * (L + 1) + j) 0 =
            (c.outputs (SuccinctVerifier.addressWire L r ⟨j, hjL⟩)).toNat := by
          have hc2 : cfg.code.2 = List.ofFn fun k => (c.outputs k).toNat := rfl
          rw [hc2, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hidx),
            List.getElem_ofFn]
          rfl
        have hltN : (c.outputs (SuccinctVerifier.addressWire L r ⟨j, hjL⟩)).toNat < N := by
          have := Wire.toNat_lt (c.outputs (SuccinctVerifier.addressWire L r ⟨j, hjL⟩)); omega
        simp only [addrVecOf_eq, cfg, List.getElem_map, List.getElem_range, List.getElem_ofFn,
          outerUOf]
        have hcode2' : c.code.2.getD (r.val * (L + 1) + j) 0 =
            (c.outputs (SuccinctVerifier.addressWire L r ⟨j, hjL⟩)).toNat := hcode2
        rw [hcode2', List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hltN),
          List.getElem_ofFn]
      have haddr0 : addrVecOf
          { code := c.code, Q := Q, L := L, S := S, N := N, D_Q := D_Q, p := p, b := b,
            κ := κ, M_elem := M } (List.ofFn fun i : Fin N => (outerZOf y i).val) 0 =
          List.ofFn fun i : Fin L => (outerUOf c hS y 0 i).val := haddr 0
      have haddr1 : addrVecOf
          { code := c.code, Q := Q, L := L, S := S, N := N, D_Q := D_Q, p := p, b := b,
            κ := κ, M_elem := M } (List.ofFn fun i : Fin N => (outerZOf y i).val) 1 =
          List.ofFn fun i : Fin L => (outerUOf c hS y 1 i).val := haddr 1
      have haddr2 : addrVecOf
          { code := c.code, Q := Q, L := L, S := S, N := N, D_Q := D_Q, p := p, b := b,
            κ := κ, M_elem := M } (List.ofFn fun i : Fin N => (outerZOf y i).val) 2 =
          List.ofFn fun i : Fin L => (outerUOf c hS y 2 i).val := haddr 2
      rw [haddr0, haddr1, haddr2, hvec_eq, hvec_eq, hvec_eq]
      have hdeg_iff :
          (((List.ofFn fun i : Fin L => (outerVOf y 0 i).val).all (· == 0) ||
            (List.ofFn fun i : Fin L => (outerVOf y 1 i).val).all (· == 0) ||
            (List.ofFn fun i : Fin L => (outerVOf y 2 i).val).all (· == 0) ||
            ((outerTOf y 0).val == 0) || ((outerTOf y 1).val == 0) ||
            ((outerTOf y 2).val == 0)) = true) ↔
          (outerVOf y 0 = 0 ∨ outerVOf y 1 = 0 ∨ outerVOf y 2 = 0 ∨
            outerTOf y 0 = 0 ∨ outerTOf y 1 = 0 ∨ outerTOf y 2 = 0) := by
        simp only [Bool.or_eq_true, hall0_iff, beq_iff_eq, ZMod.val_eq_zero, or_assoc]
      by_cases hdeg : outerVOf y 0 = 0 ∨ outerVOf y 1 = 0 ∨ outerVOf y 2 = 0 ∨
          outerTOf y 0 = 0 ∨ outerTOf y 1 = 0 ∨ outerTOf y 2 = 0
      · have ht := hdeg_iff.mpr hdeg
        simp only [ht, ↓reduceIte, true_iff]
        rcases hdeg with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · have hf : ((List.ofFn fun i : Fin L => (outerVOf y 0 i).val).all (· == 0) ||
            (List.ofFn fun i : Fin L => (outerVOf y 1 i).val).all (· == 0) ||
            (List.ofFn fun i : Fin L => (outerVOf y 2 i).val).all (· == 0) ||
            ((outerTOf y 0).val == 0) || ((outerTOf y 1).val == 0) ||
            ((outerTOf y 2).val == 0)) = false := by
          cases h : ((List.ofFn fun i : Fin L => (outerVOf y 0 i).val).all (· == 0) ||
              (List.ofFn fun i : Fin L => (outerVOf y 1 i).val).all (· == 0) ||
              (List.ofFn fun i : Fin L => (outerVOf y 2 i).val).all (· == 0) ||
              ((outerTOf y 0).val == 0) || ((outerTOf y 1).val == 0) || ((outerTOf y 2).val == 0))
          · rfl
          · exact absurd (hdeg_iff.mp h) hdeg
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
        push Not at hdeg
        obtain ⟨hv0n, hv1n, hv2n, ht0n, ht1n, ht2n⟩ := hdeg
        simp only [hv0n, hv1n, hv2n, ht0n, ht1n, ht2n, false_or]
        have hsc_iff (r : Fin 3) :
            (hornerMod p (outerTOf y r).val
              (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                ((List.ofFn fun i : Fin L => (outerUOf c hS y r i).val) ++
                  List.ofFn fun i : Fin L => (outerVOf y r i).val)))) =
              (unpackNatList p b 1 (pf (encTableAddr 0 p b
                (List.ofFn fun i : Fin L =>
                  ((outerUOf c hS y r + outerTOf y r • outerVOf y r) i).val)))).getD 0 0) ↔
            (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval (outerTOf y r) =
              outerAtab p b L pf (outerUOf c hS y r + outerTOf y r • outerVOf y r) := by
          set cr := unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
            ((List.ofFn fun i : Fin L => (outerUOf c hS y r i).val) ++
              List.ofFn fun i : Fin L => (outerVOf y r i).val)))
          set ar := (unpackNatList p b 1 (pf (encTableAddr 0 p b
            (List.ofFn fun i : Fin L =>
              ((outerUOf c hS y r + outerTOf y r • outerVOf y r) i).val)))).getD 0 0
          have har_lt : ar < p := by
            have h0lt : 0 < (unpackNatList p b 1 (pf (encTableAddr 0 p b
                (List.ofFn fun i : Fin L =>
                  ((outerUOf c hS y r + outerTOf y r • outerVOf y r) i).val)))).length := by
              rw [length_unpackNatList]; omega
            dsimp only [ar]; rw [List.getD_eq_getElem _ _ h0lt]
            exact mem_unpackNatList_lt hp_pos _ (List.getElem_mem h0lt)
          have hhl : hornerMod p (outerTOf y r).val cr < p := hornerMod_lt hp_pos _
          constructor
          · intro heq
            have hcast := congrArg (Nat.cast (R := ZMod p)) heq
            rw [hhorner_poly L cr (length_unpackNatList _ _ _ _)] at hcast
            exact hcast
          · intro hcast
            unfold outerGA outerAtab at hcast
            rw [← hhorner_poly L cr (length_unpackNatList _ _ _ _)] at hcast
            change ((hornerMod p (outerTOf y r).val cr : ℕ) : ZMod p) = ((ar : ℕ) : ZMod p) at hcast
            have hzv := congrArg ZMod.val hcast
            rw [ZMod.val_natCast p (hornerMod p (outerTOf y r).val cr), ZMod.val_natCast p ar,
              Nat.mod_eq_of_lt hhl, Nat.mod_eq_of_lt har_lt] at hzv
            exact hzv
        have heq_alg_iff :
            (mulMod p (evalGateTraceMod p Q
                (List.ofFn fun i : Fin N => (outerZOf y i).val) cfg.code.1)
              (evalClauseUnsatMod p (List.ofFn fun i : Fin N => (outerZOf y i).val)
                (signWiresOf cfg)
                [(unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                    ((List.ofFn fun i : Fin L => (outerUOf c hS y 0 i).val) ++
                      List.ofFn fun i : Fin L => (outerVOf y 0 i).val)))).getD 0 0,
                 (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                    ((List.ofFn fun i : Fin L => (outerUOf c hS y 1 i).val) ++
                      List.ofFn fun i : Fin L => (outerVOf y 1 i).val)))).getD 0 0,
                 (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                    ((List.ofFn fun i : Fin L => (outerUOf c hS y 2 i).val) ++
                      List.ofFn fun i : Fin L => (outerVOf y 2 i).val)))).getD 0 0]) =
              vanishingSumMod p (List.ofFn fun i : Fin N => (outerZOf y i).val)
                (unpackNatList p b N (pf (encTableAddr 2 p b
                  (List.ofFn fun i : Fin N => (outerZOf y i).val))))) ↔
            (MvPolynomial.eval (fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩)
              (gateTracePoly (ZMod p) c) *
              (∏ r : Fin 3,
                let sVal := outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
                  by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
                let vVal := (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0
                sVal * (1 - vVal) + (1 - sVal) * vVal) =
              ∑ i : Fin N, ((outerZOf y i) ^ 2 - outerZOf y i) *
                outerBtab p b N pf (outerZOf y) i) := by
          set lhsN := mulMod p (evalGateTraceMod p Q
            (List.ofFn fun i : Fin N => (outerZOf y i).val) cfg.code.1)
            (evalClauseUnsatMod p (List.ofFn fun i : Fin N => (outerZOf y i).val) (signWiresOf cfg)
              [(unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                  ((List.ofFn fun i : Fin L => (outerUOf c hS y 0 i).val) ++
                    List.ofFn fun i : Fin L => (outerVOf y 0 i).val)))).getD 0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                  ((List.ofFn fun i : Fin L => (outerUOf c hS y 1 i).val) ++
                    List.ofFn fun i : Fin L => (outerVOf y 1 i).val)))).getD 0 0,
               (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                  ((List.ofFn fun i : Fin L => (outerUOf c hS y 2 i).val) ++
                    List.ofFn fun i : Fin L => (outerVOf y 2 i).val)))).getD 0 0])
          set rhsN := vanishingSumMod p (List.ofFn fun i : Fin N => (outerZOf y i).val)
            (unpackNatList p b N (pf (encTableAddr 2 p b
              (List.ofFn fun i : Fin N => (outerZOf y i).val))))
          have hlhs_lt : lhsN < p := by unfold lhsN mulMod; simp [hp_pos.ne', Nat.mod_lt _ hp_pos]
          have hrhs_lt : rhsN < p := vanishingSumMod_lt hp_pos _ _
          have hlhs_cast : (lhsN : ZMod p) =
              MvPolynomial.eval (fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩)
                (gateTracePoly (ZMod p) c) *
                (∏ r : Fin 3,
                  let sVal := outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
                    by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
                  let vVal := (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0
                  sVal * (1 - vVal) + (1 - sVal) * vVal) := by
            have hz_eq : (List.ofFn fun i : Fin N => (outerZOf y i).val) =
                List.ofFn fun i : Fin (Q + c.size) => (outerZOf y ⟨i.val, by omega⟩).val :=
              List.ext_getElem (by simp [hc_size]) fun j _ _ => by simp
            have hgt : ((evalGateTraceMod p Q
                (List.ofFn fun i : Fin N => (outerZOf y i).val) cfg.code.1 : ℕ) : ZMod p) =
                MvPolynomial.eval (fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩)
                  (gateTracePoly (ZMod p) c) := by
              rw [hz_eq, show cfg.code.1 = c.code.1 from rfl, natCast_evalGateTraceMod hp_pos]
              simp
            have hcl : ((evalClauseUnsatMod p (List.ofFn fun i : Fin N => (outerZOf y i).val)
                (signWiresOf cfg)
                [(unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                    ((List.ofFn fun i : Fin L => (outerUOf c hS y 0 i).val) ++
                      List.ofFn fun i : Fin L => (outerVOf y 0 i).val)))).getD 0 0,
                 (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                    ((List.ofFn fun i : Fin L => (outerUOf c hS y 1 i).val) ++
                      List.ofFn fun i : Fin L => (outerVOf y 1 i).val)))).getD 0 0,
                 (unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                    ((List.ofFn fun i : Fin L => (outerUOf c hS y 2 i).val) ++
                      List.ofFn fun i : Fin L => (outerVOf y 2 i).val)))).getD 0 0] : ℕ) : ZMod p) =
                ∏ r : Fin 3,
                  let sVal := outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
                    by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
                  let vVal := (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0
                  sVal * (1 - vVal) + (1 - sVal) * vVal := by
              have hga0 (r : Fin 3) :
                  (((unpackNatList p b (L + 1) (pf (encTableAddr 1 p b
                    ((List.ofFn fun i : Fin L => (outerUOf c hS y r i).val) ++
                      List.ofFn fun i : Fin L => (outerVOf y r i).val)))).getD 0 0 : ℕ) : ZMod p) =
                    (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0 := by
                simp only [outerGA, Polynomial.eval_finsetSum, Polynomial.eval_mul,
                  Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X]
                rw [Finset.sum_eq_single (0 : Fin (L + 1))]
                · simp
                · intro j _ hj; simp [zero_pow (Fin.val_ne_of_ne hj)]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hsw (r : Fin 3) :
                  (((List.ofFn fun i : Fin N => (outerZOf y i).val).getD
                    (c.outputs (SuccinctVerifier.signWire L r)).toNat 0 : ℕ) : ZMod p) =
                  outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
                    by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
                      := by
                have hltN : (c.outputs (SuccinctVerifier.signWire L r)).toNat < N := by
                  have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega
                rw [List.getD_eq_getElem _ _ (by simp [hltN]), List.getElem_ofFn,
                  ZMod.natCast_zmod_val]
              have hsign_eq : signWiresOf cfg =
                  [(c.outputs (SuccinctVerifier.signWire L 0)).toNat,
                   (c.outputs (SuccinctVerifier.signWire L 1)).toNat,
                   (c.outputs (SuccinctVerifier.signWire L 2)).toNat] := by
                have hout (j : Fin (3 * (L + 1))) :
                    cfg.code.2.getD j.val 0 = (c.outputs j).toNat := by
                  have hc2 : cfg.code.2 = List.ofFn fun k => (c.outputs k).toNat := rfl
                  rw [hc2, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
                    List.getElem_ofFn]
                have h0 := hout (SuccinctVerifier.signWire L 0)
                have h1 := hout (SuccinctVerifier.signWire L 1)
                have h2 := hout (SuccinctVerifier.signWire L 2)
                have hs0' : (SuccinctVerifier.signWire L 0).val = L := by
                  simp [SuccinctVerifier.signWire]
                have hs1' : (SuccinctVerifier.signWire L 1).val = 2 * L + 1 := by
                  simp [SuccinctVerifier.signWire]; omega
                have hs2' : (SuccinctVerifier.signWire L 2).val = 3 * L + 2 := by
                  simp [SuccinctVerifier.signWire]; omega
                rw [hs0'] at h0; rw [hs1'] at h1; rw [hs2'] at h2
                dsimp only [signWiresOf_eq]
                rw [h0, h1, h2]
              rw [hsign_eq, evalClauseUnsatMod]
              simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
                mulMod, hp_pos.ne', ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul,
                natCast_evalLitUnsatMod hp_pos, Nat.cast_one, mul_one,
                one_mul, hsw, hga0, Fin.prod_univ_three]
            rw [show lhsN = mulMod p _ _ from rfl]
            simp only [mulMod, hp_pos.ne', ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, hgt, hcl]
          have hrhs_cast : (rhsN : ZMod p) =
              ∑ i : Fin N, ((outerZOf y i) ^ 2 - outerZOf y i) *
                outerBtab p b N pf (outerZOf y) i := by
            have hb_ofFn : unpackNatList p b N (pf (encTableAddr 2 p b
                (List.ofFn fun i : Fin N => (outerZOf y i).val))) =
                List.ofFn fun i : Fin N =>
                  (unpackNatList p b N (pf (encTableAddr 2 p b
                    (List.ofFn fun i : Fin N => (outerZOf y i).val)))).getD i.val 0 :=
              List.ext_getElem (by simp [length_unpackNatList]) fun j hj _ => by
                rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
            dsimp only [rhsN]
            rw [hb_ofFn, natCast_vanishingSumMod hp_pos]
            simp [outerBtab]
          constructor
          · intro h; rw [← hlhs_cast, ← hrhs_cast, h]
          · intro h
            rw [← hlhs_cast, ← hrhs_cast] at h
            have hzv := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlhs_lt,
              Nat.mod_eq_of_lt hrhs_lt] at hzv
            exact hzv
        rw [hsc_iff 0, hsc_iff 1, hsc_iff 2, heq_alg_iff]
        exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨fun r => by fin_cases r <;> assumption, h3⟩,
          fun ⟨hall, h3⟩ => ⟨⟨⟨hall 0, hall 1⟩, hall 2⟩, h3⟩⟩

/-! ### Main Soundness Theorem -/

theorem outer_sound_of_not_satisfiable {Q L S R_pad : ℕ}
    (c : Circuit signature Q (3 * (L + 1))) (hS : c.size = S)
    (hL : 1 ≤ L) (hunsat : ¬ (SuccinctVerifier.toCNF c).Satisfiable)
    {p b κ : ℕ} (hp_prime : p.Prime)
    (hD_Q_lt : 30000 * (Q + S + (3 * S + 3 * (L + 1)) + L + 2) + 100 < p)
    (hκ : (2 * (Q + S) + 3 * L + 3) * p * 1000000 ≤ 2 ^ κ)
    (hR : 2 + (2 * (Q + S) + 3 * L + 3) * κ ≤ R_pad)
    (pf : ℕ → List Bool) :
    let N := Q + S
    let D_Q := N + (3 * S + 3 * (L + 1))
    let cfg : OuterCfg := ⟨c.code, Q, L, S, N, D_Q, p, b, κ, 2 * N + 3 * L + 3⟩
    (((Finset.univ : Finset (Fin R_pad → Bool)).filter fun r =>
        outerVerdictCfg cfg (List.ofFn r) ((outerQueriesCfg cfg (List.ofFn r)).map pf) =
          true).card : ℝ) / (2 : ℝ) ^ R_pad ≤ 799 / 800 := by
  classical
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set N := Q + S
  set D_P := 3 * S + 3 * (L + 1)
  set D_Q := N + D_P
  set M := 2 * N + 3 * L + 3
  set cfg : OuterCfg := ⟨c.code, Q, L, S, N, D_Q, p, b, κ, M⟩
  have hc_size : Q + c.size = N := by omega
  have hM_err : (M : ℝ) * (p : ℝ) / (2 ^ κ : ℝ) ≤ 1 / 1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast hκ
  dsimp only
  by_contra hgt
  push Not at hgt
  have hsum_acc := card_filter_coins_eq_sum_sel hR
    (fun sel x => outerAccZMod c hS D_Q p b pf sel fun i => ((x i).val : ZMod p))
    (fun r => outerVerdictCfg cfg (List.ofFn r) ((outerQueriesCfg cfg (List.ofFn r)).map pf) = true)
    (outer_sound_bridge c hS hp_pos hR pf)
  rw [hsum_acc] at hgt
  have hle1 (sel : Bool × Bool) :
      ((Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) =>
        outerAccZMod c hS D_Q p b pf sel fun i => ((x i).val : ZMod p)).card : ℝ) /
        ((2 ^ κ : ℝ) ^ M) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have hsel_ge (sel : Bool × Bool) :
      199 / 200 <
        ((Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) =>
          outerAccZMod c hS D_Q p b pf sel fun i => ((x i).val : ZMod p)).card : ℝ) /
          ((2 ^ κ : ℝ) ^ M) := by
    have h4 : ∑ s : Bool × Bool,
        ((Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) =>
          outerAccZMod c hS D_Q p b pf s fun i => ((x i).val : ZMod p)).card : ℝ) /
          ((2 ^ κ : ℝ) ^ M) =
        ((Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) =>
          outerAccZMod c hS D_Q p b pf sel fun i => ((x i).val : ZMod p)).card : ℝ) /
          ((2 ^ κ : ℝ) ^ M) +
        ∑ s ∈ Finset.univ.erase sel,
          ((Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) =>
            outerAccZMod c hS D_Q p b pf s fun i => ((x i).val : ZMod p)).card : ℝ) /
            ((2 ^ κ : ℝ) ^ M) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ sel)).symm
    have hrest : ∑ s ∈ Finset.univ.erase sel,
        ((Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) =>
          outerAccZMod c hS D_Q p b pf s fun i => ((x i).val : ZMod p)).card : ℝ) /
          ((2 ^ κ : ℝ) ^ M) ≤ 3 := by
      calc _ ≤ ∑ _s ∈ Finset.univ.erase sel, (1 : ℝ) := Finset.sum_le_sum fun s _ => hle1 s
        _ = 3 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            norm_num
    linarith
  have hunif_acc (sel : Bool × Bool) :
      199 / 200 - 1 / 1000000 <
        ((Finset.univ.filter fun y : Fin M → ZMod p =>
          outerAccZMod c hS D_Q p b pf sel y).card : ℝ) / ((p : ℝ) ^ M) := by
    have hle := mod_uniform_le (p := p) (k := κ) (M := M) hp_pos
      (Finset.univ.filter fun y : Fin M → ZMod p => outerAccZMod c hS D_Q p b pf sel y)
    have hfilt : (Finset.univ.filter fun x : Fin M → Fin (2 ^ κ) =>
        (fun i => ((x i).val : ZMod p)) ∈
          Finset.univ.filter (fun y : Fin M → ZMod p => outerAccZMod c hS D_Q p b pf sel y)) =
        Finset.univ.filter (fun x : Fin M → Fin (2 ^ κ) =>
          outerAccZMod c hS D_Q p b pf sel fun i => ((x i).val : ZMod p)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hfilt] at hle
    linarith [hsel_ge sel]
  -- Step 1: LDT on `outerAtab` and `outerGA` (Sub-test 0).
  have hlpeA : linePointError (outerAtab p b L pf) (outerGA p b L pf) < 6 / 1000 := by
    have h00 := hunif_acc (false, false)
    simp only [outerAccZMod, Bool.not_false, Bool.and_self, ↓reduceIte] at h00
    exact linePointError_lt_of_acc_gt (by omega) hL (by omega)
      (outerAtab p b L pf) (outerGA p b L pf) h00
  obtain ⟨Ap, hAp_deg, hAp_err⟩ := multivariate_ldt (outerAtab p b L pf) (outerGA p b L pf)
    (outerGA_natDegree_le p b L pf) (by linarith) (by rw [ZMod.card]; omega)
  have hAp_err' : pointError (outerAtab p b L pf)
    (fun z => MvPolynomial.eval z Ap) < 24 / 1000 := by
    linarith
  -- Step 2: Vector LDT on `outerBtab` and `outerGQ` (Sub-test 1).
  have hlpeB : linePointError (packVector (outerBtab p b N pf)) (outerGQ p b N D_Q pf) <
      6 / 1000 := by
    have h01 := hunif_acc (false, true)
    simp only [outerAccZMod, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte] at h01
    exact linePointError_lt_of_acc_gt (by omega) (Nat.succ_pos N) (by omega)
      (packVector (outerBtab p b N pf)) (outerGQ p b N D_Q pf) h01
  obtain ⟨H, hH_deg, hH_err⟩ := vector_ldt_of_ldt (outerBtab p b N pf) (outerGQ p b N D_Q pf)
    (outerGQ_natDegree_le p b N D_Q pf) (by omega) (by linarith) (by rw [ZMod.card]; omega)
  have hH_err' : ((Finset.univ.filter fun z : Fin N → ZMod p =>
      outerBtab p b N pf z ≠ fun i => MvPolynomial.eval z (H i)).card : ℝ) / ((p : ℝ) ^ N) <
      48 / 1000 := by
    rw [ZMod.card] at hH_err; linarith
  -- Step 3: Nonzero polynomial `R_poly` from unsatisfiability + Schwartz–Zippel.
  let eN : Fin (Q + c.size) ≃ Fin N := Fin.castOrderIso hc_size |>.toEquiv
  let R_poly : MvPolynomial (Fin N) (ZMod p) :=
    rename eN (gateTracePoly (ZMod p) c * clauseUnsatPoly c Ap) -
      ∑ i : Fin N, (X i ^ 2 - X i) * H i
  have hR_ne : R_poly ≠ 0 := by
    intro h0
    apply hunsat
    refine satisfiable_toCNF_of_forall_eval_base_eq_zero' c Ap fun y => ?_
    have hev := congrArg (MvPolynomial.eval (bitPoint (R := ZMod p) (y ∘ eN.symm))) h0
    simp only [R_poly, map_sub, map_zero, eval_rename, map_sum, map_mul, map_pow, eval_X,
      sub_eq_zero] at hev
    have hsum0 : ∑ i : Fin N, ((bitPoint (R := ZMod p) (y ∘ eN.symm) i) ^ 2 -
        bitPoint (R := ZMod p) (y ∘ eN.symm) i) *
        MvPolynomial.eval (bitPoint (y ∘ eN.symm)) (H i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [bitPoint, Function.comp_apply]
      cases y (eN.symm i) <;> simp [bitVal]
    rw [hsum0] at hev
    have hcomp : (bitPoint (R := ZMod p) (y ∘ eN.symm)) ∘ eN = bitPoint y := by
      funext i; simp [bitPoint]
    rw [hcomp] at hev
    simpa [map_mul] using hev
  have hR_deg : R_poly.totalDegree ≤ D_Q + 2 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_rename_le eN _).trans ((totalDegree_mul _ _).trans ?_)
      have h1 := gateTracePoly_totalDegree_le (ZMod p) c
      have h2 := clauseUnsatPoly_totalDegree_le_of_totalDegree c hAp_deg
      omega
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hX2 : ((X i : MvPolynomial (Fin N) (ZMod p)) ^ 2 - X i).totalDegree ≤ 2 :=
        (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X_pow])
          ((totalDegree_X i).le.trans (by omega)))
      have := hH_deg i
      omega
  have hSZ : ((Finset.univ.filter fun z : Fin N → ZMod p =>
      MvPolynomial.eval z R_poly = 0).card : ℝ) / ((p : ℝ) ^ N) ≤ 1 / 10000 := by
    have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hR_ne hR_deg
    rw [ZMod.card] at hsz
    have hsz_r : ((Finset.univ.filter fun z : Fin N → ZMod p =>
        MvPolynomial.eval z R_poly = 0).card : ℝ) * (p : ℝ) ≤
        ((D_Q + 2 : ℕ) : ℝ) * (p : ℝ) ^ N := by exact_mod_cast hsz
    have hdp : ((D_Q + 2 : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ hp_r (by norm_num), one_mul]
      have h10k : (D_Q + 2) * 10000 ≤ p := by linarith [hD_Q_lt]
      exact_mod_cast h10k
    calc ((Finset.univ.filter fun z : Fin N → ZMod p =>
          MvPolynomial.eval z R_poly = 0).card : ℝ) / ((p : ℝ) ^ N)
        ≤ ((D_Q + 2 : ℕ) : ℝ) / (p : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hp_r]; exact hsz_r
      _ ≤ 1 / 10000 := hdp
  -- Step 4: Bound uniform acceptance of Sub-test 2 (`sel = (true, false)`) by `< 1 / 2`.
  have h10 := hunif_acc (true, false)
  simp only [outerAccZMod, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h10
  have hsub_union :
      (Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y 0 = 0 ∨ outerVOf y 1 = 0 ∨ outerVOf y 2 = 0 ∨
        outerTOf y 0 = 0 ∨ outerTOf y 1 = 0 ∨ outerTOf y 2 = 0 ∨
        ((∀ r : Fin 3, (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval (outerTOf y r) =
            outerAtab p b L pf (outerUOf c hS y r + outerTOf y r • outerVOf y r)) ∧
          MvPolynomial.eval (fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩)
            (gateTracePoly (ZMod p) c) *
            (∏ r : Fin 3,
              let sVal := outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
                by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
              let vVal := (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0
              sVal * (1 - vVal) + (1 - sVal) * vVal) =
            ∑ i : Fin N, ((outerZOf y i) ^ 2 - outerZOf y i) *
              outerBtab p b N pf (outerZOf y) i)) ⊆
      (Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y 0 = 0) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y 1 = 0) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y 2 = 0) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p => outerTOf y 0 = 0) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p => outerTOf y 1 = 0) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p => outerTOf y 2 = 0) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p => MvPolynomial.eval (outerZOf y) R_poly = 0) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p =>
        outerBtab p b N pf (outerZOf y) ≠ fun i => MvPolynomial.eval (outerZOf y) (H i)) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y 0 ≠ 0 ∧ outerTOf y 0 ≠ 0 ∧
          (outerGA p b L pf (outerUOf c hS y 0) (outerVOf y 0)).eval 0 ≠
            MvPolynomial.eval (outerUOf c hS y 0) Ap ∧
        (outerGA p b L pf (outerUOf c hS y 0) (outerVOf y 0)).eval (outerTOf y 0) =
          outerAtab p b L pf (outerUOf c hS y 0 + outerTOf y 0 • outerVOf y 0)) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y 1 ≠ 0 ∧ outerTOf y 1 ≠ 0 ∧
          (outerGA p b L pf (outerUOf c hS y 1) (outerVOf y 1)).eval 0 ≠
            MvPolynomial.eval (outerUOf c hS y 1) Ap ∧
        (outerGA p b L pf (outerUOf c hS y 1) (outerVOf y 1)).eval (outerTOf y 1) =
          outerAtab p b L pf (outerUOf c hS y 1 + outerTOf y 1 • outerVOf y 1)) ∪
      (Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y 2 ≠ 0 ∧ outerTOf y 2 ≠ 0 ∧
          (outerGA p b L pf (outerUOf c hS y 2) (outerVOf y 2)).eval 0 ≠
            MvPolynomial.eval (outerUOf c hS y 2) Ap ∧
        (outerGA p b L pf (outerUOf c hS y 2) (outerVOf y 2)).eval (outerTOf y 2) =
          outerAtab p b L pf (outerUOf c hS y 2 + outerTOf y 2 • outerVOf y 2)) := by
    intro y hy
    have hacc_y := (Finset.mem_filter.mp hy).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv0 : outerVOf y 0 = 0
    · left; left; left; left; left; left; left; left; left; left; exact hv0
    by_cases hv1 : outerVOf y 1 = 0
    · left; left; left; left; left; left; left; left; left; right; exact hv1
    by_cases hv2 : outerVOf y 2 = 0
    · left; left; left; left; left; left; left; left; right; exact hv2
    by_cases ht0 : outerTOf y 0 = 0
    · left; left; left; left; left; left; left; right; exact ht0
    by_cases ht1 : outerTOf y 1 = 0
    · left; left; left; left; left; left; right; exact ht1
    by_cases ht2 : outerTOf y 2 = 0
    · left; left; left; left; left; right; exact ht2
    by_cases hB : outerBtab p b N pf (outerZOf y) ≠ fun i => MvPolynomial.eval (outerZOf y) (H i)
    · left; left; left; right; exact hB
    push Not at hB
    simp only [hv0, hv1, hv2, ht0, ht1, ht2, false_or] at hacc_y
    obtain ⟨hsc_all, halg⟩ := hacc_y
    by_cases hsc0 : (outerGA p b L pf (outerUOf c hS y 0) (outerVOf y 0)).eval 0 ≠
        MvPolynomial.eval (outerUOf c hS y 0) Ap
    · left; left; right; exact ⟨hv0, ht0, hsc0, hsc_all 0⟩
    by_cases hsc1 : (outerGA p b L pf (outerUOf c hS y 1) (outerVOf y 1)).eval 0 ≠
        MvPolynomial.eval (outerUOf c hS y 1) Ap
    · left; right; exact ⟨hv1, ht1, hsc1, hsc_all 1⟩
    by_cases hsc2 : (outerGA p b L pf (outerUOf c hS y 2) (outerVOf y 2)).eval 0 ≠
        MvPolynomial.eval (outerUOf c hS y 2) Ap
    · right; exact ⟨hv2, ht2, hsc2, hsc_all 2⟩
    push Not at hsc0 hsc1 hsc2
    left; left; left; left; right
    simp only [R_poly, map_sub, eval_rename, map_mul, map_sum, map_pow, eval_X, sub_eq_zero]
    have hcomp : outerZOf y ∘ eN = fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩ := rfl
    rw [hcomp]
    have hB' : ∀ i, MvPolynomial.eval (outerZOf y) (H i) = outerBtab p b N pf (outerZOf y) i :=
      fun i => (congrFun hB i).symm
    simp_rw [hB']
    rw [← halg]
    congr 1
    rw [clauseUnsatPoly, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [map_add, map_mul, map_sub, map_one, eval_X, eval_rename]
    have hvr : (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0 =
        MvPolynomial.eval (outerUOf c hS y r) Ap := by
      fin_cases r; exacts [hsc0, hsc1, hsc2]
    rw [hvr]; rfl
  have hv_zero (r : Fin 3) :
      ((Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y r = 0).card : ℝ) /
        ((p : ℝ) ^ M) ≤ 1 / 10000 := by
    have hsub : (Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y r = 0) ⊆
        Finset.univ.filter fun y : Fin M → ZMod p =>
          y ⟨N + r.val * L, by
            have hMdef : M = 2 * N + 3 * L + 3 := rfl
            have hr2 : r.val ≤ 2 := by omega
            nlinarith⟩ = 0 := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h0 := congrFun (Finset.mem_filter.mp hy).2 ⟨0, hL⟩
      simpa [outerVOf] using h0
    exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (by positivity)).trans (card_filter_coord_zero_div_le (by omega) _)
  have ht_zero (r : Fin 3) :
      ((Finset.univ.filter fun y : Fin M → ZMod p => outerTOf y r = 0).card : ℝ) /
        ((p : ℝ) ^ M) ≤ 1 / 10000 :=
    card_filter_coord_zero_div_le (by omega) ⟨N + 3 * L + r.val, by omega⟩
  have hR_prob :
      ((Finset.univ.filter fun y : Fin M → ZMod p =>
        MvPolynomial.eval (outerZOf y) R_poly = 0).card : ℝ) / ((p : ℝ) ^ M) ≤ 1 / 10000 := by
    unfold outerZOf
    rw [card_filter_prefix_div (p := p) (by omega : N ≤ M)
      (fun z => MvPolynomial.eval z R_poly = 0)]
    exact hSZ
  have hB_prob :
      ((Finset.univ.filter fun y : Fin M → ZMod p =>
        outerBtab p b N pf (outerZOf y) ≠ fun i => MvPolynomial.eval (outerZOf y) (H i)).card :
        ℝ) / ((p : ℝ) ^ M) ≤ 48 / 1000 := by
    unfold outerZOf
    rw [card_filter_prefix_div (p := p) (by omega : N ≤ M)
      (fun z => outerBtab p b N pf z ≠ fun i => MvPolynomial.eval z (H i))]
    exact hH_err'.le
  have hsc_prob (r : Fin 3) :
      ((Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y r ≠ 0 ∧ outerTOf y r ≠ 0 ∧
          (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0 ≠
            MvPolynomial.eval (outerUOf c hS y r) Ap ∧
        (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval (outerTOf y r) =
          outerAtab p b L pf (outerUOf c hS y r + outerTOf y r • outerVOf y r)).card : ℝ) /
        ((p : ℝ) ^ M) ≤ 25 / 1000 :=
    selfCorrect_branch_prob_le (N := N) hL (by linarith [hD_Q_lt]) (by linarith [hD_Q_lt])
      (outerAtab p b L pf) Ap hAp_deg hAp_err' (outerGA p b L pf) (outerGA_natDegree_le p b L pf)
      (fun z i => z ⟨(c.outputs (SuccinctVerifier.addressWire L r i)).toNat,
        by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.addressWire L r i)); omega⟩) r
  have hunion_le :
      ((Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y 0 = 0 ∨ outerVOf y 1 = 0 ∨ outerVOf y 2 = 0 ∨
        outerTOf y 0 = 0 ∨ outerTOf y 1 = 0 ∨ outerTOf y 2 = 0 ∨
        ((∀ r : Fin 3, (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval (outerTOf y r) =
            outerAtab p b L pf (outerUOf c hS y r + outerTOf y r • outerVOf y r)) ∧
          MvPolynomial.eval (fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩)
            (gateTracePoly (ZMod p) c) *
            (∏ r : Fin 3,
              let sVal := outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
                by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
              let vVal := (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0
              sVal * (1 - vVal) + (1 - sVal) * vVal) =
            ∑ i : Fin N, ((outerZOf y i) ^ 2 - outerZOf y i) *
              outerBtab p b N pf (outerZOf y) i)).card : ℝ) / ((p : ℝ) ^ M) ≤
      1 / 10000 + 1 / 10000 + 1 / 10000 + 1 / 10000 + 1 / 10000 + 1 / 10000 +
      1 / 10000 + 48 / 1000 + 25 / 1000 + 25 / 1000 + 25 / 1000 := by
    have hcard_u := (Finset.card_le_card hsub_union).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
                    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
                      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
                        (Finset.card_union_le _ _) _)) _)) _)) _)) _)) _)) _)) _)) _))
    have hcast : ((Finset.univ.filter fun y : Fin M → ZMod p =>
        outerVOf y 0 = 0 ∨ outerVOf y 1 = 0 ∨ outerVOf y 2 = 0 ∨
        outerTOf y 0 = 0 ∨ outerTOf y 1 = 0 ∨ outerTOf y 2 = 0 ∨
        ((∀ r : Fin 3, (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval (outerTOf y r) =
            outerAtab p b L pf (outerUOf c hS y r + outerTOf y r • outerVOf y r)) ∧
          MvPolynomial.eval (fun i : Fin (Q + c.size) => outerZOf y ⟨i.val, by omega⟩)
            (gateTracePoly (ZMod p) c) *
            (∏ r : Fin 3,
              let sVal := outerZOf y ⟨(c.outputs (SuccinctVerifier.signWire L r)).toNat,
                by have := Wire.toNat_lt (c.outputs (SuccinctVerifier.signWire L r)); omega⟩
              let vVal := (outerGA p b L pf (outerUOf c hS y r) (outerVOf y r)).eval 0
              sVal * (1 - vVal) + (1 - sVal) * vVal) =
            ∑ i : Fin N, ((outerZOf y i) ^ 2 - outerZOf y i) *
              outerBtab p b N pf (outerZOf y) i)).card : ℝ) / ((p : ℝ) ^ M) ≤
        ((Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y 0 = 0).card : ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y 1 = 0).card : ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p => outerVOf y 2 = 0).card : ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p => outerTOf y 0 = 0).card : ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p => outerTOf y 1 = 0).card : ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p => outerTOf y 2 = 0).card : ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M →
          ZMod p => MvPolynomial.eval (outerZOf y) R_poly = 0).card :
          ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p =>
          outerBtab p b N pf (outerZOf y) ≠ fun i => MvPolynomial.eval (outerZOf y) (H i)).card :
          ℝ) / ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p =>
          outerVOf y 0 ≠ 0 ∧ outerTOf y 0 ≠ 0 ∧
            (outerGA p b L pf (outerUOf c hS y 0) (outerVOf y 0)).eval 0 ≠
              MvPolynomial.eval (outerUOf c hS y 0) Ap ∧
          (outerGA p b L pf (outerUOf c hS y 0) (outerVOf y 0)).eval (outerTOf y 0) =
            outerAtab p b L pf (outerUOf c hS y 0 + outerTOf y 0 • outerVOf y 0)).card : ℝ) /
          ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p =>
          outerVOf y 1 ≠ 0 ∧ outerTOf y 1 ≠ 0 ∧
            (outerGA p b L pf (outerUOf c hS y 1) (outerVOf y 1)).eval 0 ≠
              MvPolynomial.eval (outerUOf c hS y 1) Ap ∧
          (outerGA p b L pf (outerUOf c hS y 1) (outerVOf y 1)).eval (outerTOf y 1) =
            outerAtab p b L pf (outerUOf c hS y 1 + outerTOf y 1 • outerVOf y 1)).card : ℝ) /
          ((p : ℝ) ^ M) +
        ((Finset.univ.filter fun y : Fin M → ZMod p =>
          outerVOf y 2 ≠ 0 ∧ outerTOf y 2 ≠ 0 ∧
            (outerGA p b L pf (outerUOf c hS y 2) (outerVOf y 2)).eval 0 ≠
              MvPolynomial.eval (outerUOf c hS y 2) Ap ∧
          (outerGA p b L pf (outerUOf c hS y 2) (outerVOf y 2)).eval (outerTOf y 2) =
            outerAtab p b L pf (outerUOf c hS y 2 + outerTOf y 2 • outerVOf y 2)).card : ℝ) /
          ((p : ℝ) ^ M) := by
      have h := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcard_u)
        (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ M)
      simpa only [Nat.cast_add, add_div] using h
    linarith [hcast, hv_zero 0, hv_zero 1, hv_zero 2, ht_zero 0, ht_zero 1, ht_zero 2,
      hR_prob, hB_prob, hsc_prob 0, hsc_prob 1, hsc_prob 2]
  linarith

end Papers.arxiv_2403_02543
