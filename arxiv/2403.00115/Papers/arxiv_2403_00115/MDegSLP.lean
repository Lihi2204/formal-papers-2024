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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.SLPConstruct

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Multivariate and Univariate `DegSLP` (Appendix C, `obs:mdegslptodegslp`)

Formalization of Appendix C of *PosSLP and Sum of Squares* (`arXiv:2403.00115`):
`MDegSLP ≡_P DegSLP` via Kronecker specialization.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity Turing.MultiTapeTM
open PolySLP (encPolySLP)
open MvSLP (encMvSLP)

/-! ### Appendix C: Equivalence of Multivariate and Univariate `DegSLP` (`obs:mdegslptodegslp`) -/

/-- Embedding a univariate `PolySLP` into a 1-variable `MvSLP` (`DegSLP ≤_P MDegSLP`). -/
def polySLPToMvSLP (P : PolySLP) : MvSLP := ⟨1, P.gates, P.valid⟩

theorem degSLP_reduces_mDegSLP :
    PolyTimeReducible (encPair encPolySLP encNat) (encPair encMvSLP encNat) DegSLP MDegSLP := by
  let red : PolySLP × ℕ → MvSLP × ℕ := fun p => (polySLPToMvSLP p.1, p.2)
  have hred : ComputableInPolyTime red (encPair encPolySLP encNat) (encPair encMvSLP encNat) := by
    have hmv : ComputableInPolyTime polySLPToMvSLP encPolySLP encMvSLP :=
      (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp
        ((ComputableInPolyTime.const 1).prod PolySLP.computableInPolyTime_gates)
    exact (hmv.comp (ComputableInPolyTime.fst encPolySLP encNat)).prod
      (ComputableInPolyTime.snd encPolySLP encNat)
  refine ⟨red, hred, fun ⟨P, d⟩ => ?_⟩
  change P.eval.natDegree ≤ d ↔ (polySLPToMvSLP P).eval.totalDegree ≤ d
  -- Identify `MvPolynomial (Fin 1) ℤ` with `Polynomial ℤ` via `aeval (MvPolynomial.X 0)`.
  have hmap : (polySLPToMvSLP P).eval =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) P.eval := by
    let φ : Polynomial ℤ →+* MvPolynomial (Fin 1) ℤ :=
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).toRingHom
    have h := evalOutput_map φ [1, Polynomial.X] P.gates
    have hinit : ([1, Polynomial.X] : List (Polynomial ℤ)).map φ = MvSLP.initRegs 1 := by
      simp [φ, MvSLP.initRegs_eq, List.finRange_succ]
    rw [hinit] at h
    change evalOutput (MvSLP.initRegs 1) P.gates = φ (evalOutput [1, Polynomial.X] P.gates)
    exact h
  have hdeg_eq : (polySLPToMvSLP P).eval.totalDegree = P.eval.natDegree := by
    rw [hmap]
    change (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) P.eval).totalDegree = P.eval.natDegree
    have hcoeff : ∀ (f : Polynomial ℤ) (s : Fin 1 →₀ ℕ),
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f).coeff s = f.coeff (s 0) := by
      intro f s
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | monomial k a =>
        have hs_eq : s = Finsupp.single (0 : Fin 1) (s 0) :=
          Finsupp.ext fun i => by fin_cases i; simp
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one, Polynomial.coeff_monomial, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X_pow]
        by_cases hsk : k = s 0
        · subst hsk
          have hcond : Finsupp.single (0 : Fin 1) (s 0) = s := hs_eq.symm
          simp only [hcond, ↓reduceIte, mul_one, Finsupp.single_eq_same]
        · have hne : Finsupp.single (0 : Fin 1) k ≠ s := fun h =>
            hsk (by simpa using congrArg (fun u : Fin 1 →₀ ℕ => u 0) h)
          simp only [hne, ↓reduceIte, mul_zero]
          rw [Finsupp.single_eq_of_ne (Ne.symm hsk)]
    by_cases hf : P.eval = 0
    · rw [hf, map_zero, MvPolynomial.totalDegree_zero, Polynomial.natDegree_zero]
    · apply le_antisymm
      · unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun s hs => ?_
        have hc : P.eval.coeff (s 0) ≠ 0 := by
          rw [← hcoeff]; exact MvPolynomial.mem_support_iff.mp hs
        have hle := Polynomial.le_natDegree_of_ne_zero hc
        simpa [Finsupp.sum_fintype] using hle
      · have hne : P.eval.coeff P.eval.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
        have hmem : Finsupp.single (0 : Fin 1) P.eval.natDegree ∈
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ)
              P.eval).support := by
          rw [MvPolynomial.mem_support_iff, hcoeff]; simpa using hne
        have hle := MvPolynomial.le_totalDegree hmem
        simpa using hle
  rw [hdeg_eq]

/-- Coefficient `ℓ₁`-norm of a multivariate integer polynomial. -/
private noncomputable def mvCoeffNorm1 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : ℕ :=
  ∑ e ∈ f.support, (f.coeff e).natAbs

private theorem mvCoeffNorm1_add_le {n : ℕ} (f g : MvPolynomial (Fin n) ℤ) :
    mvCoeffNorm1 (f + g) ≤ mvCoeffNorm1 f + mvCoeffNorm1 g := by
  classical
  unfold mvCoeffNorm1
  have hsub : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  calc ∑ e ∈ (f + g).support, ((f + g).coeff e).natAbs
      ≤ ∑ e ∈ f.support ∪ g.support, ((f + g).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ e ∈ f.support ∪ g.support, ((f.coeff e).natAbs + (g.coeff e).natAbs) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _
    _ = (∑ e ∈ f.support ∪ g.support, (f.coeff e).natAbs) +
        (∑ e ∈ f.support ∪ g.support, (g.coeff e).natAbs) := Finset.sum_add_distrib
    _ = (∑ e ∈ f.support, (f.coeff e).natAbs) + (∑ e ∈ g.support, (g.coeff e).natAbs) := by
        congr 1
        · symm; exact Finset.sum_subset Finset.subset_union_left fun e _ he => by
            simp [MvPolynomial.notMem_support_iff.mp he]
        · symm; exact Finset.sum_subset Finset.subset_union_right fun e _ he => by
            simp [MvPolynomial.notMem_support_iff.mp he]

private theorem mvCoeffNorm1_sub_le {n : ℕ} (f g : MvPolynomial (Fin n) ℤ) :
    mvCoeffNorm1 (f - g) ≤ mvCoeffNorm1 f + mvCoeffNorm1 g := by
  have hneg : mvCoeffNorm1 (-g) = mvCoeffNorm1 g := by
    unfold mvCoeffNorm1; simp [MvPolynomial.support_neg]
  simpa [sub_eq_add_neg, hneg] using mvCoeffNorm1_add_le f (-g)

private theorem mvCoeffNorm1_mul_le {n : ℕ} (f g : MvPolynomial (Fin n) ℤ) :
    mvCoeffNorm1 (f * g) ≤ mvCoeffNorm1 f * mvCoeffNorm1 g := by
  classical
  unfold mvCoeffNorm1
  calc ∑ e ∈ (f * g).support, ((f * g).coeff e).natAbs
      ≤ ∑ e ∈ (f * g).support,
          ∑ p ∈ Finset.antidiagonal e, (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [MvPolynomial.coeff_mul]
        calc (∑ p ∈ Finset.antidiagonal e, f.coeff p.1 * g.coeff p.2).natAbs
            ≤ ∑ p ∈ Finset.antidiagonal e, (f.coeff p.1 * g.coeff p.2).natAbs := by
              induction Finset.antidiagonal e using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
          _ = ∑ p ∈ Finset.antidiagonal e, (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
              refine Finset.sum_congr rfl fun p _ => Int.natAbs_mul _ _
    _ ≤ ∑ p ∈ f.support ×ˢ g.support, (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
        have h2 : ∀ e, ∑ p ∈ Finset.antidiagonal e, (f.coeff p.1).natAbs * (g.coeff p.2).natAbs =
            ∑ p ∈ (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 = e),
              (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
          intro e
          rw [← Finset.sum_subset (s₁ := (f.support ×ˢ g.support).filter (fun p => p.1 + p.2 = e))
            (s₂ := Finset.antidiagonal e)]
          · intro p hp; rw [Finset.mem_filter] at hp; exact Finset.mem_antidiagonal.mpr hp.2
          · intro p hp hnot
            rw [Finset.mem_filter, not_and] at hnot
            have hnm : ¬ (p.1 ∈ f.support ∧ p.2 ∈ g.support) := by
              intro h; exact hnot (Finset.mem_product.mpr h) (Finset.mem_antidiagonal.mp hp)
            rcases not_and_or.mp hnm with h1 | h2
            · simp [MvPolynomial.notMem_support_iff.mp h1]
            · simp [MvPolynomial.notMem_support_iff.mp h2]
        simp_rw [h2]
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset fun p hp => by
            rw [Finset.mem_biUnion] at hp; obtain ⟨_, _, h⟩ := hp
            exact (Finset.mem_filter.mp h).1
        · intro e₁ _ e₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 => hne ?_
          rw [Finset.mem_filter] at h1 h2
          exact h1.2.symm.trans h2.2
    _ = (∑ e ∈ f.support, (f.coeff e).natAbs) * (∑ e ∈ g.support, (g.coeff e).natAbs) := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]

private theorem mvSLP_bounds (P : MvSLP) :
    P.eval.totalDegree ≤ 2 ^ P.size ∧ mvCoeffNorm1 P.eval ≤ 2 ^ (2 ^ P.size) := by
  have haux : ∀ (gates : List SLPGate), IsValidGates (P.numVars + 1) gates →
      ∀ k (hk : k < (evalRegs (MvSLP.initRegs P.numVars) gates).length),
        (evalRegs (MvSLP.initRegs P.numVars) gates)[k].totalDegree ≤ 2 ^ (k - P.numVars) ∧
        mvCoeffNorm1 (evalRegs (MvSLP.initRegs P.numVars) gates)[k] ≤
          2 ^ (2 ^ (k - P.numVars)) := by
    intro gates
    induction gates using List.reverseRecOn with
    | nil =>
      intro _ k hk
      simp only [evalRegs_nil, MvSLP.length_initRegs] at hk
      have hk0 : k - P.numVars = 0 := by omega
      rw [hk0]
      cases k with
      | zero =>
        simp [MvSLP.initRegs_eq, mvCoeffNorm1]
      | succ j =>
        have hj : j < P.numVars := by omega
        have hget : (MvSLP.initRegs P.numVars)[j + 1]'(by simp; omega) =
            MvPolynomial.X ⟨j, hj⟩ := by
          simp [MvSLP.initRegs_eq]
        simp only [evalRegs_nil]
        rw [hget]
        refine ⟨by simp [MvPolynomial.totalDegree_X], ?_⟩
        simp [mvCoeffNorm1, MvPolynomial.support_X]
    | append_singleton gs g ih =>
      intro hvalid
      have hgs : IsValidGates (P.numVars + 1) gs := fun i hi => by
        have := hvalid i (by simp; omega)
        simpa [List.getElem_append_left hi] using this
      have hg : g.lhs < P.numVars + 1 + gs.length ∧ g.rhs < P.numVars + 1 + gs.length := by
        have := hvalid gs.length (by simp)
        simpa using this
      have ih' := ih hgs
      intro k hk
      simp only [evalRegs_append_singleton] at hk ⊢
      by_cases hlt : k < (evalRegs (MvSLP.initRegs P.numVars) gs).length
      · rw [List.getElem_append_left hlt]; exact ih' k hlt
      · have hlen : (evalRegs (MvSLP.initRegs P.numVars) gs).length =
            P.numVars + 1 + gs.length := by simp
        have hk_eq : k = P.numVars + 1 + gs.length := by
          rw [List.length_append, List.length_singleton, hlen] at hk; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hsub : k - (evalRegs (MvSLP.initRegs P.numVars) gs).length = 0 := by omega
        simp only [hsub, List.getElem_singleton]
        have hl_lt : g.lhs < (evalRegs (MvSLP.initRegs P.numVars) gs).length := by omega
        have hr_lt : g.rhs < (evalRegs (MvSLP.initRegs P.numVars) gs).length := by omega
        rw [List.getD_eq_getElem _ 0 hl_lt, List.getD_eq_getElem _ 0 hr_lt]
        set a := (evalRegs (MvSLP.initRegs P.numVars) gs)[g.lhs]
        set b := (evalRegs (MvSLP.initRegs P.numVars) gs)[g.rhs]
        have ha_deg : a.totalDegree ≤ 2 ^ gs.length :=
          (ih' g.lhs hl_lt).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hb_deg : b.totalDegree ≤ 2 ^ gs.length :=
          (ih' g.rhs hr_lt).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have ha_nrm : mvCoeffNorm1 a ≤ 2 ^ (2 ^ gs.length) :=
          (ih' g.lhs hl_lt).2.trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have hb_nrm : mvCoeffNorm1 b ≤ 2 ^ (2 ^ gs.length) :=
          (ih' g.rhs hr_lt).2.trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have hksub : k - P.numVars = gs.length + 1 := by omega
        have h2m : 2 ^ gs.length + 2 ^ gs.length = 2 ^ (k - P.numVars) := by
          rw [hksub, pow_succ, mul_two]
        have hpow2 : 2 ^ (2 ^ gs.length) * 2 ^ (2 ^ gs.length) = 2 ^ (2 ^ (k - P.numVars)) := by
          rw [← pow_add, h2m]
        have htwo_le : 2 ≤ 2 ^ (2 ^ gs.length) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 ^ gs.length) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
        cases g.op with
        | add =>
          simp only [SLPOp.eval_add]
          exact ⟨(MvPolynomial.totalDegree_add a b).trans
              ((max_le ha_deg hb_deg).trans (by omega)),
            (mvCoeffNorm1_add_le a b).trans (by nlinarith)⟩
        | sub =>
          simp only [SLPOp.eval_sub]
          exact ⟨(MvPolynomial.totalDegree_sub a b).trans
              ((max_le ha_deg hb_deg).trans (by omega)),
            (mvCoeffNorm1_sub_le a b).trans (by nlinarith)⟩
        | mul =>
          simp only [SLPOp.eval_mul]
          exact ⟨(MvPolynomial.totalDegree_mul a b).trans (by omega),
            (mvCoeffNorm1_mul_le a b).trans (by rw [← hpow2]; exact Nat.mul_le_mul ha_nrm hb_nrm)⟩
  have h := evalOutput_eq_getD_last (init := MvSLP.initRegs P.numVars)
    (MvSLP.initRegs_ne_nil P.numVars) P.gates
  have hlt : P.numVars + P.gates.length <
      (evalRegs (MvSLP.initRegs P.numVars) P.gates).length := by simp
  rw [MvSLP.eval_eq_evalOutput, h]
  have heq :
      (MvSLP.initRegs P.numVars).length + P.gates.length - 1 = P.numVars + P.gates.length := by
    simp
  rw [heq, List.getD_eq_getElem _ 0 hlt]
  simpa [MvSLP.size_eq_length] using haux P.gates P.valid (P.numVars + P.gates.length) hlt

/-- Kronecker univariate specialization of an `MvSLP` `P`: evaluates `P(X · α_0, ..., X · α_{n-1})`
where `α_j = 2 ^ (2 ^ ((j + 1) * (P.size + 2)))`. -/
def mvSLPToPolySLPGates (P : MvSLP) : List SLPGate :=
  let n := P.numVars
  let s := P.size
  let step := s + 2
  let kMax := n * step
  -- Block 1 (kMax + 1 gates, regs 2 .. 2 + kMax): reg `2 + t` holds `2 ^ (2 ^ t)`.
  let sqChain : List SLPGate :=
    ⟨.add, 0, 0⟩ :: (List.range kMax).map (fun t => ⟨.mul, 2 + t, 2 + t⟩)
  -- Block 2 (n gates, regs `base + j`, `base = 3 + kMax`): `X * α_j`.
  let varGates : List SLPGate :=
    (List.range n).map (fun j => ⟨.mul, 1, 2 + (j + 1) * step⟩)
  -- Block 3 (s gates, regs `base + n + i`): translated `P.gates`.
  let base := 3 + kMax
  let transGates : List SLPGate :=
    P.gates.map fun g =>
      ⟨g.op, if g.lhs = 0 then 0 else base + (g.lhs - 1),
        if g.rhs = 0 then 0 else base + (g.rhs - 1)⟩
  -- Final copy gate so even `P.gates = []` outputs the exact last register of `P`.
  let outReg := if P.gates.length = 0 then (if n = 0 then 0 else base + (n - 1))
    else base + n + P.gates.length - 1
  sqChain ++ varGates ++ transGates ++ [⟨.mul, 0, outReg⟩]

private theorem mvSLPToPolySLPGates_valid (P : MvSLP) :
    IsValidGates 2 (mvSLPToPolySLPGates P) := by
  unfold mvSLPToPolySLPGates
  set n := P.numVars; set s := P.size; set step := s + 2; set kMax := n * step
  set sqChain := SLPGate.mk .add 0 0 ::
    (List.range kMax).map (fun t => SLPGate.mk .mul (2 + t) (2 + t))
  set varGates := (List.range n).map (fun j => SLPGate.mk .mul 1 (2 + (j + 1) * step))
  set base := 3 + kMax
  set transGates := P.gates.map fun g =>
    SLPGate.mk g.op (if g.lhs = 0 then 0 else base + (g.lhs - 1))
      (if g.rhs = 0 then 0 else base + (g.rhs - 1))
  have h1 : IsValidGates 2 sqChain := by
    intro i hi
    cases i with
    | zero => simp [sqChain]
    | succ t =>
      simp only [sqChain, List.length_cons, List.length_map, List.length_range] at hi
      simp only [sqChain, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      omega
  have h1len : sqChain.length = kMax + 1 := by simp [sqChain]
  have h2 : IsValidGates (2 + sqChain.length) varGates := by
    intro j hj
    simp only [varGates, List.length_map, List.length_range] at hj
    simp only [varGates, List.getElem_map, List.getElem_range]
    have hmul : (j + 1) * step ≤ n * step := Nat.mul_le_mul_right step (by omega)
    omega
  have h12 := isValidGates_append h1 h2
  have h12len : (sqChain ++ varGates).length = kMax + 1 + n := by
    simp [sqChain, varGates]; omega
  have h3 : IsValidGates (2 + (sqChain ++ varGates).length) transGates := by
    intro i hi
    simp only [transGates, List.length_map] at hi
    simp only [transGates, List.getElem_map]
    have hg := P.valid i hi
    rw [h12len]
    constructor <;> split_ifs <;> omega
  have h123 := isValidGates_append h12 h3
  refine isValidGates_append_singleton h123 (by dsimp only; simp) ?_
  dsimp only
  have hn : n = P.numVars := rfl
  have hs : s = P.size := rfl
  have hkMax : kMax = n * (s + 2) := rfl
  have hbase : base = 3 + kMax := rfl
  rw [List.length_append, h12len]
  simp only [List.length_map]
  split_ifs <;> omega

/-- Kronecker univariate specialization `MvSLP → PolySLP` for Appendix C. -/
def mvSLPToPolySLP (P : MvSLP) : PolySLP :=
  ⟨mvSLPToPolySLPGates P, mvSLPToPolySLPGates_valid P⟩

private theorem eval_mvSLPToPolySLP (P : MvSLP) :
    (mvSLPToPolySLP P).eval =
      MvPolynomial.aeval
        (fun j : Fin P.numVars =>
          Polynomial.X * Polynomial.C ((2 : ℤ) ^ (2 ^ ((j.1 + 1) * (P.size + 2)))))
        P.eval := by
  set n := P.numVars; set s := P.size; set step := s + 2; set kMax := n * step
  set base := 3 + kMax
  set sqChain : List SLPGate :=
    ⟨.add, 0, 0⟩ :: (List.range kMax).map (fun t => ⟨.mul, 2 + t, 2 + t⟩)
  set varGates : List SLPGate :=
    (List.range n).map (fun j => ⟨.mul, 1, 2 + (j + 1) * step⟩)
  set transGates : List SLPGate :=
    P.gates.map fun g =>
      ⟨g.op, if g.lhs = 0 then 0 else base + (g.lhs - 1),
        if g.rhs = 0 then 0 else base + (g.rhs - 1)⟩
  let φ : MvPolynomial (Fin n) ℤ →+* Polynomial ℤ :=
    (MvPolynomial.aeval
      (fun j : Fin n => Polynomial.X * Polynomial.C ((2 : ℤ) ^ (2 ^ ((j.1 + 1) * step))))).toRingHom
  -- Step 1: values of `sqChain` at `2 + t` are `C (2 ^ (2 ^ t))`.
  have hsq : ∀ t (ht : t ≤ kMax),
      (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) sqChain).getD (2 + t) 0 =
        Polynomial.C ((2 : ℤ) ^ (2 ^ t)) := by
    have hpref : ∀ m, m ≤ kMax →
        let sc := SLPGate.mk .add 0 0 ::
          (List.range m).map (fun t => SLPGate.mk .mul (2 + t) (2 + t))
        (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) sc).getD (2 + m) 0 =
          Polynomial.C ((2 : ℤ) ^ (2 ^ m)) := by
      intro m
      induction m with
      | zero => intro _; dsimp only; simp [evalRegs_cons]; norm_num
      | succ m ih =>
        intro hm
        dsimp only
        have hrew : SLPGate.mk .add 0 0 ::
            (List.range (m + 1)).map (fun t => SLPGate.mk .mul (2 + t) (2 + t)) =
            (SLPGate.mk .add 0 0 ::
              (List.range m).map (fun t => SLPGate.mk .mul (2 + t) (2 + t))) ++
              [SLPGate.mk .mul (2 + m) (2 + m)] := by
          simp [List.range_succ]
        rw [hrew, evalRegs_append_singleton,
          List.getD_eq_getElem _ 0 (by simp),
          List.getElem_append_right (by simp)]
        have hsub : 2 + (m + 1) - (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
            (SLPGate.mk .add 0 0 ::
              (List.range m).map (fun t => SLPGate.mk .mul (2 + t) (2 + t)))).length = 0 := by
          simp
        simp only [hsub, List.getElem_singleton, SLPOp.eval_mul, ih (by omega),
          ← Polynomial.C_mul, ← pow_add, pow_succ, mul_two]
    intro t ht
    have hsplit : sqChain =
        (SLPGate.mk .add 0 0 :: (List.range t).map (fun u => SLPGate.mk .mul (2 + u) (2 + u))) ++
        ((List.range (kMax - t)).map fun u => SLPGate.mk .mul (2 + (t + u)) (2 + (t + u))) := by
      have hr : List.range kMax = List.range t ++ (List.range (kMax - t)).map (t + ·) := by
        have := List.range_add (n := t) (m := kMax - t)
        rwa [Nat.add_sub_cancel' ht] at this
      simp only [sqChain, hr, List.map_append, List.cons_append, List.map_map]
      rfl
    rw [hsplit, getD_evalRegs_append_left _ _ _ (by simp)]
    exact hpref t ht
  -- Step 2: values of `sqChain ++ varGates` at `base + j` are `X * C (2 ^ (2 ^ ((j+1)*step)))`.
  set regs12 := evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (sqChain ++ varGates)
  have hregs12_len : regs12.length = base + n := by
    simp [regs12, sqChain, varGates, base]; omega
  have hreg0 : regs12.getD 0 0 = 1 := by
    have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) []
      (sqChain ++ varGates) (j := 0) (by simp)
    simpa [regs12] using this
  have hregVar : ∀ j (hj : j < n),
      regs12.getD (base + j) 0 =
        Polynomial.X * Polynomial.C ((2 : ℤ) ^ (2 ^ ((j + 1) * step))) := by
    intro j hj
    have hsplit : varGates =
        (List.range j).map (fun u => SLPGate.mk .mul 1 (2 + (u + 1) * step)) ++
        [SLPGate.mk .mul 1 (2 + (j + 1) * step)] ++
        (List.range (n - (j + 1))).map
          (fun u => SLPGate.mk .mul 1 (2 + (j + 1 + u + 1) * step)) := by
      have hr1 : List.range n =
          List.range (j + 1) ++ (List.range (n - (j + 1))).map ((j + 1) + ·) := by
        have := List.range_add (n := j + 1) (m := n - (j + 1))
        rwa [Nat.add_sub_cancel' (by omega)] at this
      simp only [varGates, hr1, List.range_succ, List.map_append, List.map_singleton, List.map_map]
      rfl
    have hpref_eq : regs12.getD (base + j) 0 =
        (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
          ((sqChain ++ (List.range j).map (fun u => SLPGate.mk .mul 1 (2 + (u + 1) * step))) ++
            [SLPGate.mk .mul 1 (2 + (j + 1) * step)])).getD (base + j) 0 := by
      dsimp only [regs12]
      rw [hsplit, ← List.append_assoc, ← List.append_assoc]
      exact getD_evalRegs_append_left _ _ _ (by simp [sqChain, base]; omega)
    rw [hpref_eq, evalRegs_append_singleton,
      List.getD_eq_getElem _ 0 (by simp [sqChain, base]; omega),
      List.getElem_append_right (by simp [sqChain, base]; omega)]
    have hsub : base + j - (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
        (sqChain ++ (List.range j).map (fun u => SLPGate.mk .mul 1 (2 + (u + 1) * step)))).length =
        0 := by
      simp [sqChain, base]; omega
    simp only [hsub, List.getElem_singleton, SLPOp.eval_mul]
    have h1 := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) []
      (sqChain ++ (List.range j).map (fun u => SLPGate.mk .mul 1 (2 + (u + 1) * step)))
      (j := 1) (by simp)
    have h2 := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) sqChain
      ((List.range j).map (fun u => SLPGate.mk .mul 1 (2 + (u + 1) * step)))
      (j := 2 + (j + 1) * step) (by
        have : (j + 1) * step ≤ kMax := Nat.mul_le_mul_right step (by omega)
        simp [sqChain]; omega)
    rw [show (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
        (sqChain ++ (List.range j).map
          (fun u => SLPGate.mk .mul 1 (2 + (u + 1) * step)))).getD 1 0 =
        Polynomial.X by simpa using h1, h2,
      hsq ((j + 1) * step) (Nat.mul_le_mul_right step (by omega))]
  -- Step 3: induction on `P.gates` showing `transGates` mirrors `evalRegs (initRegs n) P.gates`.
  have htrans : ∀ (gs : List SLPGate), IsValidGates (n + 1) gs →
      let tg := gs.map fun g =>
        SLPGate.mk g.op (if g.lhs = 0 then 0 else base + (g.lhs - 1))
          (if g.rhs = 0 then 0 else base + (g.rhs - 1))
      evalRegs regs12 tg =
        regs12 ++ ((evalRegs (MvSLP.initRegs n) gs).drop (n + 1)).map φ := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _
      simp [MvSLP.initRegs_eq]
    | append_singleton gs g ih =>
      intro hvalid
      dsimp only
      have hgs : IsValidGates (n + 1) gs := fun i hi => by
        have := hvalid i (by simp; omega)
        simpa [List.getElem_append_left hi] using this
      have hg : g.lhs < n + 1 + gs.length ∧ g.rhs < n + 1 + gs.length := by
        have := hvalid gs.length (by simp)
        simpa using this
      rw [List.map_append, List.map_singleton, evalRegs_append_singleton, ih hgs,
        evalRegs_append_singleton,
        List.drop_append_of_le_length (by simp [MvSLP.length_initRegs]),
        List.map_append, List.map_singleton, ← List.append_assoc, SLPOp.map_eval]
      congr 2
      have hget : ∀ idx < n + 1 + gs.length,
          (regs12 ++ ((evalRegs (MvSLP.initRegs n) gs).drop (n + 1)).map φ).getD
            (if idx = 0 then 0 else base + (idx - 1)) 0 =
          φ ((evalRegs (MvSLP.initRegs n) gs).getD idx 0) := by
        intro idx hidx
        have hlen_gs : (evalRegs (MvSLP.initRegs n) gs).length = n + 1 + gs.length := by simp
        have hlen_drop : (((evalRegs (MvSLP.initRegs n) gs).drop (n + 1)).map φ).length =
            gs.length := by simp [hlen_gs]
        by_cases h0 : idx = 0
        · subst h0
          simp only [↓reduceIte]
          rw [List.getD_eq_getElem _ 0 (by rw [List.length_append, hregs12_len]; omega),
            List.getElem_append_left (by rw [hregs12_len]; omega),
            ← List.getD_eq_getElem _ 0 (by rw [hregs12_len]; omega), hreg0]
          have hmv0 := getD_evalRegs_append_left (MvSLP.initRegs n) [] gs (j := 0) (by simp)
          have hmv0' : (evalRegs (MvSLP.initRegs n) gs).getD 0 0 = 1 := by
            simpa [MvSLP.initRegs_eq] using hmv0
          rw [hmv0', map_one]
        · simp only [h0, ↓reduceIte]
          by_cases hvar : idx < n + 1
          · have hj : idx - 1 < n := by omega
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_append, hregs12_len]; omega),
              List.getElem_append_left (by rw [hregs12_len]; omega),
              ← List.getD_eq_getElem _ 0 (by rw [hregs12_len]; omega), hregVar (idx - 1) hj]
            have hmv := getD_evalRegs_append_left (MvSLP.initRegs n) [] gs (j := idx)
              (by simp; omega)
            have hmv' : (evalRegs (MvSLP.initRegs n) gs).getD idx 0 =
                MvPolynomial.X ⟨idx - 1, hj⟩ := by
              rw [show (evalRegs (MvSLP.initRegs n) gs).getD idx 0 =
                (MvSLP.initRegs n).getD idx 0 by simpa using hmv]
              rw [List.getD_eq_getElem _ 0 (by simp; omega)]
              cases idx with
              | zero => exact absurd rfl h0
              | succ j => simp [MvSLP.initRegs_eq]
            rw [hmv']
            simp [φ]
          · rw [List.getD_eq_getElem _ 0
                (by rw [List.length_append, hregs12_len, hlen_drop]; omega),
              List.getElem_append_right (by rw [hregs12_len]; omega)]
            have hsub : base + (idx - 1) - regs12.length = idx - (n + 1) := by
              rw [hregs12_len]; omega
            simp only [hsub, List.getElem_map, List.getElem_drop]
            rw [List.getD_eq_getElem _ 0 (by rw [hlen_gs]; omega)]
            congr 2; omega
      rw [hget g.lhs hg.1, hget g.rhs hg.2]
  -- Step 4: conclude from the final copy gate.
  have hout : (mvSLPToPolySLP P).eval =
      (evalRegs regs12 transGates).getD
        (if P.gates.length = 0 then (if n = 0 then 0 else base + (n - 1))
          else base + n + P.gates.length - 1) 0 := by
    rw [PolySLP.eval_eq_evalOutput]
    unfold mvSLPToPolySLP mvSLPToPolySLPGates
    dsimp only
    rw [evalOutput_append_singleton, SLPOp.eval_mul]
    have h0 : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
        (sqChain ++ varGates ++ transGates)).getD 0 0 = 1 := by
      have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) []
        (sqChain ++ varGates ++ transGates) (j := 0) (by simp)
      simpa using this
    rw [h0, one_mul, evalRegs_append]
  rw [hout, htrans P.gates P.valid]
  have hP_eval := evalOutput_eq_getD_last (init := MvSLP.initRegs n)
    (MvSLP.initRegs_ne_nil n) P.gates
  rw [MvSLP.eval_eq_evalOutput, hP_eval, MvSLP.length_initRegs]
  change _ = φ ((evalRegs (MvSLP.initRegs n) P.gates).getD (n + 1 + P.gates.length - 1) 0)
  cases hPg : P.gates with
  | nil =>
    simp only [List.length_nil, ↓reduceIte, evalRegs_nil, List.drop_of_length_le
      (by simp : (MvSLP.initRegs n).length ≤ n + 1), List.map_nil, List.append_nil,
      Nat.add_zero, Nat.add_sub_cancel]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      rw [hreg0]
      simp [MvSLP.initRegs_eq]
    · simp only [hn, ↓reduceIte]
      have hlt_n : n - 1 < n := by omega
      rw [hregVar (n - 1) hlt_n]
      have hget : (MvSLP.initRegs n).getD n 0 = MvPolynomial.X ⟨n - 1, hlt_n⟩ := by
        rw [List.getD_eq_getElem _ 0 (by simp)]
        have hpos : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
        obtain ⟨m, hm⟩ := hpos
        simp [hm, MvSLP.initRegs_eq]
      rw [hget]
      simp [φ]
  | cons g gs =>
    have hne : (g :: gs).length ≠ 0 := by simp
    simp only [hne, ↓reduceIte]
    have hlen_gs : (evalRegs (MvSLP.initRegs n) (g :: gs)).length = n + 1 + (g :: gs).length := by
      simp
    have hlen_drop : (((evalRegs (MvSLP.initRegs n) (g :: gs)).drop (n + 1)).map φ).length =
        (g :: gs).length := by simp [hlen_gs]
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_append, hregs12_len, hlen_drop]; simp),
      List.getElem_append_right (by rw [hregs12_len]; simp)]
    have hsub : base + n + (g :: gs).length - 1 - regs12.length = gs.length := by
      rw [hregs12_len]; simp
    simp only [hsub, List.getElem_map, List.getElem_drop]
    rw [List.getD_eq_getElem _ 0 (by rw [hlen_gs]; simp)]
    congr 2

/-- Base-`2^(s+2)` weight `W(e) = ∑ j, e j * 2 ^ ((j + 1) * (s + 2))` is injective on degree-`≤ 2^s`
monomials and all values are multiples of `2 ^ (s + 2)`. -/
private theorem kronecker_weight_injective {n s : ℕ} {e₁ e₂ : Fin n →₀ ℕ}
    (h₁ : ∀ j, e₁ j ≤ 2 ^ s) (h₂ : ∀ j, e₂ j ≤ 2 ^ s)
    (heq : ∑ j : Fin n, e₁ j * 2 ^ ((j.1 + 1) * (s + 2)) =
      ∑ j : Fin n, e₂ j * 2 ^ ((j.1 + 1) * (s + 2))) : e₁ = e₂ := by
  let B := 2 ^ (s + 2)
  have hB_gt : ∀ j, e₁ j < B ∧ e₂ j < B := fun j => by
    have hlt : 2 ^ s < B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact ⟨lt_of_le_of_lt (h₁ j) hlt, lt_of_le_of_lt (h₂ j) hlt⟩
  have hpow : ∀ k : ℕ, 2 ^ ((k + 1) * (s + 2)) = B ^ (k + 1) := fun k => by
    dsimp only [B]; rw [← pow_mul, mul_comm]
  -- Induction on `n` stripping the lowest-order digit (base `B`) via `% B` and `/ B`.
  have hbase : ∀ (m : ℕ) (a b : Fin m → ℕ), (∀ j, a j < B) → (∀ j, b j < B) →
      (∑ j : Fin m, a j * B ^ j.1 = ∑ j : Fin m, b j * B ^ j.1) → a = b := by
    intro m
    induction m with
    | zero => intro a b _ _ _; ext j; exact Fin.elim0 j
    | succ m ih =>
      intro a b ha hb hsum
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
        ← Finset.sum_mul] at hsum
      have hBpos : 0 < B := by positivity
      have h0 : a 0 = b 0 := by
        have hmod := congrArg (· % B) hsum
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
        exact hmod
      have htail : ∑ x : Fin m, a x.succ * B ^ x.1 = ∑ x : Fin m, b x.succ * B ^ x.1 := by
        have h1 : (∑ x : Fin m, a x.succ * B ^ x.1) * B =
            (∑ x : Fin m, b x.succ * B ^ x.1) * B := by omega
        exact Nat.eq_of_mul_eq_mul_right hBpos h1
      have hsucc := ih (fun x => a x.succ) (fun x => b x.succ)
        (fun x => ha x.succ) (fun x => hb x.succ) htail
      ext j
      refine Fin.cases h0 (fun x => congrFun hsucc x) j
  have hsumB : ∑ j : Fin n, e₁ j * B ^ j.1 = ∑ j : Fin n, e₂ j * B ^ j.1 := by
    have h1 : (∑ j : Fin n, e₁ j * B ^ j.1) * B = (∑ j : Fin n, e₂ j * B ^ j.1) * B := by
      simp_rw [Finset.sum_mul, mul_assoc, ← pow_succ, ← hpow]
      exact heq
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < B) h1
  have hfun := hbase n (fun j => e₁ j) (fun j => e₂ j)
    (fun j => (hB_gt j).1) (fun j => (hB_gt j).2) hsumB
  ext j
  exact congrFun hfun j

private theorem natDegree_mvSLPToPolySLP (P : MvSLP) :
    (mvSLPToPolySLP P).eval.natDegree = P.eval.totalDegree := by
  classical
  rw [eval_mvSLPToPolySLP]
  set f := P.eval
  set s := P.size
  set step := s + 2
  set α : Fin P.numVars → ℤ := fun j => (2 : ℤ) ^ (2 ^ ((j.1 + 1) * step))
  set g : Polynomial ℤ := MvPolynomial.aeval (fun j => Polynomial.X * Polynomial.C (α j)) f
  -- Formula for the `k`-th coefficient of `g`.
  have hcoeff : ∀ k : ℕ, g.coeff k =
      ∑ e ∈ f.support.filter (fun e => e.sum (fun _ m => m) = k),
        f.coeff e * ∏ j : Fin P.numVars, (α j) ^ (e j) := by
    intro k
    have hg_eq : g = ∑ e ∈ f.support,
        Polynomial.C (f.coeff e * ∏ j : Fin P.numVars, (α j) ^ (e j)) *
          Polynomial.X ^ (e.sum fun _ m => m) := by
      conv_lhs => dsimp only [g]; rw [f.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow Polynomial.C, ← map_prod Polynomial.C,
        Finset.prod_pow_eq_pow_sum, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul,
        mul_one, Polynomial.C_mul]
      ring
    rw [hg_eq, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.sum (fun _ m => m) = k
    · simp [h]
    · simp [h, Ne.symm h]
  by_cases hf0 : f = 0
  · simp [g, hf0]
  · obtain ⟨hdeg_le, hnorm_le⟩ := mvSLP_bounds P
    set D := f.totalDegree
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff k]
      apply Finset.sum_eq_zero
      intro e he
      rw [Finset.mem_filter] at he
      have hle : e.sum (fun _ m => m) ≤ D := MvPolynomial.le_totalDegree he.1
      omega
    · -- Show `g.coeff D ≠ 0` via Kronecker weight dominance.
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff D]
      let SD := f.support.filter (fun e => e.sum (fun _ m => m) = D)
      have hSD_ne : SD.Nonempty := by
        have hex := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.mpr hf0)
          (fun e => e.sum fun _ m => m)
        obtain ⟨e, he, hsup⟩ := hex
        exact ⟨e, Finset.mem_filter.mpr ⟨he, hsup.symm⟩⟩
      let W : (Fin P.numVars →₀ ℕ) → ℕ :=
        fun e => ∑ j : Fin P.numVars, e j * 2 ^ ((j.1 + 1) * step)
      obtain ⟨eMax, heMax_mem, heMax_ge⟩ := Finset.exists_max_image SD W hSD_ne
      have hprod_eq : ∀ e : Fin P.numVars →₀ ℕ,
          ∏ j : Fin P.numVars, (α j) ^ (e j) = (2 : ℤ) ^ (W e) := by
        intro e
        dsimp only [α, W]
        simp_rw [← pow_mul, mul_comm (2 ^ _) (e _)]
        rw [Finset.prod_pow_eq_pow_sum]
      simp_rw [hprod_eq]
      rw [← Finset.add_sum_erase _ _ heMax_mem]
      -- Every `e ∈ SD.erase eMax` satisfies `W e + 2 ^ step ≤ W eMax`.
      have hW_dvd : ∀ e, 2 ^ step ∣ W e := fun e => Finset.dvd_sum fun j _ =>
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by
          have : 1 ≤ j.1 + 1 := Nat.succ_pos _
          nlinarith)) _
      have hgap : ∀ e ∈ SD.erase eMax, W e + 2 ^ step ≤ W eMax := by
        intro e he
        have he_mem := Finset.mem_of_mem_erase he
        have hne : e ≠ eMax := Finset.ne_of_mem_erase he
        have hle := heMax_ge e he_mem
        have hW_ne : W e ≠ W eMax := fun hWeq => hne <|
          kronecker_weight_injective
            (fun j => by
              have h1 : e j ≤ e.sum (fun _ m => m) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              exact h1.trans ((MvPolynomial.le_totalDegree (Finset.mem_filter.mp he_mem).1).trans
                hdeg_le))
            (fun j => by
              have h1 : eMax j ≤ eMax.sum (fun _ m => m) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              exact h1.trans ((MvPolynomial.le_totalDegree (Finset.mem_filter.mp heMax_mem).1).trans
                hdeg_le))
            hWeq
        obtain ⟨q₁, hq₁⟩ := hW_dvd e
        obtain ⟨q₂, hq₂⟩ := hW_dvd eMax
        have hW_lt : W e < W eMax := lt_of_le_of_ne hle hW_ne
        have hstep_pos : 0 < 2 ^ step := by positivity
        have : q₁ < q₂ := by nlinarith
        nlinarith
      -- Bound the sum over `SD.erase eMax` strictly below `2 ^ W eMax`.
      have htail_lt : |∑ e ∈ SD.erase eMax, f.coeff e * (2 : ℤ) ^ (W e)| < (2 : ℤ) ^ (W eMax) := by
        have hstep1 : |∑ e ∈ SD.erase eMax, f.coeff e * (2 : ℤ) ^ (W e)| ≤
            ∑ e ∈ SD.erase eMax, |f.coeff e| * (2 : ℤ) ^ (W e) := by
          calc |∑ e ∈ SD.erase eMax, f.coeff e * (2 : ℤ) ^ (W e)|
              ≤ ∑ e ∈ SD.erase eMax, |f.coeff e * (2 : ℤ) ^ (W e)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ e ∈ SD.erase eMax, |f.coeff e| * (2 : ℤ) ^ (W e) := by
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) _)]
        have hstep2 : ∑ e ∈ SD.erase eMax, |f.coeff e| * (2 : ℤ) ^ (W e) ≤
            (∑ e ∈ SD.erase eMax, |f.coeff e|) * (2 : ℤ) ^ (W eMax - 2 ^ step) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun e he => ?_
          have hg := hgap e he
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)
        have hsum_le : ∑ e ∈ SD.erase eMax, |f.coeff e| ≤ (2 : ℤ) ^ (2 ^ s) := by
          have hsub : SD.erase eMax ⊆ f.support := fun e he =>
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).1
          calc ∑ e ∈ SD.erase eMax, |f.coeff e|
              ≤ ∑ e ∈ f.support, |f.coeff e| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
            _ = (mvCoeffNorm1 f : ℤ) := by
                unfold mvCoeffNorm1; push_cast; simp
            _ ≤ (2 : ℤ) ^ (2 ^ s) := by exact_mod_cast hnorm_le
        by_cases hemp : SD.erase eMax = ∅
        · rw [hemp, Finset.sum_empty, abs_zero]; exact pow_pos (by norm_num : (0 : ℤ) < 2) _
        · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hW_ge' : 2 ^ step ≤ W eMax := by have := hgap e₀ he₀; omega
          have hpow_lt :
              (2 : ℤ) ^ (2 ^ s) * (2 : ℤ) ^ (W eMax - 2 ^ step) < (2 : ℤ) ^ (W eMax) := by
            rw [← pow_add]
            exact pow_lt_pow_right₀ (by norm_num) (by
              have : 2 ^ s < 2 ^ step := Nat.pow_lt_pow_right (by norm_num) (by omega)
              omega)
          calc |∑ e ∈ SD.erase eMax, f.coeff e * (2 : ℤ) ^ (W e)|
              ≤ (∑ e ∈ SD.erase eMax, |f.coeff e|) * (2 : ℤ) ^ (W eMax - 2 ^ step) :=
                hstep1.trans hstep2
            _ ≤ (2 : ℤ) ^ (2 ^ s) * (2 : ℤ) ^ (W eMax - 2 ^ step) :=
                mul_le_mul_of_nonneg_right hsum_le (pow_nonneg (by norm_num) _)
            _ < (2 : ℤ) ^ (W eMax) := hpow_lt
      have hlead_ne : f.coeff eMax ≠ 0 :=
        MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp heMax_mem).1
      have hlead_ge : (2 : ℤ) ^ (W eMax) ≤ |f.coeff eMax * (2 : ℤ) ^ (W eMax)| := by
        rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) _)]
        have h1 : (1 : ℤ) ≤ |f.coeff eMax| := by
          have := abs_pos.mpr hlead_ne; omega
        nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (W eMax)]
      intro hzero
      have heq_neg : f.coeff eMax * (2 : ℤ) ^ (W eMax) =
          -(∑ e ∈ SD.erase eMax, f.coeff e * (2 : ℤ) ^ (W e)) := by linarith
      have habs := congrArg abs heq_neg
      rw [abs_neg] at habs
      linarith

/-- **Observation (`obs:mdegslptodegslp`, Appendix C)**: `MDegSLP ≤_P DegSLP`. -/
theorem mDegSLP_reduces_degSLP :
    PolyTimeReducible (encPair encMvSLP encNat) (encPair encPolySLP encNat) MDegSLP DegSLP := by
  have hcomp : ComputableInPolyTime mvSLPToPolySLP encMvSLP encPolySLP := by
    have hn : ComputableInPolyTime MvSLP.numVars encMvSLP encUnary := by fun_prop
    have hgs : ComputableInPolyTime MvSLP.gates encMvSLP (encList encSLPGate) := by fun_prop
    have hs : ComputableInPolyTime (fun P : MvSLP => P.size) encMvSLP encUnary :=
      (ComputableInPolyTime.length encSLPGate).comp hgs
    have hstep : ComputableInPolyTime (fun P : MvSLP => P.size + 2) encMvSLP encUnary :=
      ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 2)
    have hkMax : ComputableInPolyTime (fun P : MvSLP => P.numVars * (P.size + 2))
        encMvSLP encUnary :=
      ComputableInPolyTime.unary_mul' hn hstep
    have hsqChain : ComputableInPolyTime
        (fun P : MvSLP => SLPGate.mk .add 0 0 ::
          (List.range (P.numVars * (P.size + 2))).map (fun t => SLPGate.mk .mul (2 + t) (2 + t)))
        encMvSLP (encList encSLPGate) := by
      have hgate : ComputableInPolyTime (fun t : ℕ => SLPGate.mk .mul (2 + t) (2 + t))
          encUnary encSLPGate := by
        have ht := (ComputableInPolyTime.const 2).binary_add' ComputableInPolyTime.unary_to_binary
        exact computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) ht ht
      exact ComputableInPolyTime.cons' (ComputableInPolyTime.const (SLPGate.mk .add 0 0))
        ((ComputableInPolyTime.map hgate).comp (ComputableInPolyTime.range.comp hkMax))
    have hstepBin : ComputableInPolyTime (fun P : MvSLP => P.size + 2) encMvSLP encNat :=
      ComputableInPolyTime.unary_to_binary.comp hstep
    have hvarGates : ComputableInPolyTime
        (fun P : MvSLP => (List.range P.numVars).map
          (fun j => SLPGate.mk .mul 1 (2 + (j + 1) * (P.size + 2))))
        encMvSLP (encList encSLPGate) := by
      have hfg : ComputableInPolyTime
          (fun q : ℕ × ℕ => SLPGate.mk .mul 1 (2 + (q.2 + 1) * q.1))
          (encPair encNat encUnary) encSLPGate := by
        have hst :
            ComputableInPolyTime (fun q : ℕ × ℕ => q.1) (encPair encNat encUnary) encNat := by
          fun_prop
        have hj : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + 1)
            (encPair encNat encUnary) encNat :=
          (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).binary_add'
            (ComputableInPolyTime.const 1)
        have hrhs := (ComputableInPolyTime.const 2).binary_add'
          (ComputableInPolyTime.binary_mul.comp (hj.prod hst))
        exact computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
          (ComputableInPolyTime.const 1) hrhs
      exact ComputableInPolyTime.mapWith hfg hstepBin (ComputableInPolyTime.range.comp hn)
    have hbase : ComputableInPolyTime (fun P : MvSLP => 3 + P.numVars * (P.size + 2))
        encMvSLP encNat :=
      (ComputableInPolyTime.const 3).binary_add' (ComputableInPolyTime.unary_to_binary.comp hkMax)
    have htransGates : ComputableInPolyTime
        (fun P : MvSLP => P.gates.map fun g =>
          SLPGate.mk g.op
            (if g.lhs = 0 then 0 else (3 + P.numVars * (P.size + 2)) + (g.lhs - 1))
            (if g.rhs = 0 then 0 else (3 + P.numVars * (P.size + 2)) + (g.rhs - 1)))
        encMvSLP (encList encSLPGate) := by
      have hfg : ComputableInPolyTime
          (fun q : ℕ × SLPGate =>
            SLPGate.mk q.2.op (if q.2.lhs = 0 then 0 else q.1 + (q.2.lhs - 1))
              (if q.2.rhs = 0 then 0 else q.1 + (q.2.rhs - 1)))
          (encPair encNat encSLPGate) encSLPGate := by
        have hb : ComputableInPolyTime (fun q : ℕ × SLPGate => q.1)
            (encPair encNat encSLPGate) encNat := by fun_prop
        have hop : ComputableInPolyTime (fun q : ℕ × SLPGate => q.2.op)
            (encPair encNat encSLPGate) encSLPOp := by fun_prop
        have hl : ComputableInPolyTime (fun q : ℕ × SLPGate => q.2.lhs)
            (encPair encNat encSLPGate) encNat := by fun_prop
        have hr : ComputableInPolyTime (fun q : ℕ × SLPGate => q.2.rhs)
            (encPair encNat encSLPGate) encNat := by fun_prop
        have hcl : ComputableInPolyTime (fun q : ℕ × SLPGate => decide (q.2.lhs = 0))
            (encPair encNat encSLPGate) encBool :=
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hl)).of_enc_eq
            fun q => congrArg encBool (by cases h : q.2.lhs <;> simp [h])
        have hcr : ComputableInPolyTime (fun q : ℕ × SLPGate => decide (q.2.rhs = 0))
            (encPair encNat encSLPGate) encBool :=
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hr)).of_enc_eq
            fun q => congrArg encBool (by cases h : q.2.rhs <;> simp [h])
        have hl' : ComputableInPolyTime
            (fun q : ℕ × SLPGate => if q.2.lhs = 0 then 0 else q.1 + (q.2.lhs - 1))
            (encPair encNat encSLPGate) encNat :=
          (ComputableInPolyTime.ite hcl (ComputableInPolyTime.const 0)
            (hb.binary_add' (hl.binary_sub' (ComputableInPolyTime.const 1)))).of_enc_eq fun q =>
              congrArg encNat (by by_cases h : q.2.lhs = 0 <;> simp [h])
        have hr' : ComputableInPolyTime
            (fun q : ℕ × SLPGate => if q.2.rhs = 0 then 0 else q.1 + (q.2.rhs - 1))
            (encPair encNat encSLPGate) encNat :=
          (ComputableInPolyTime.ite hcr (ComputableInPolyTime.const 0)
            (hb.binary_add' (hr.binary_sub' (ComputableInPolyTime.const 1)))).of_enc_eq fun q =>
              congrArg encNat (by by_cases h : q.2.rhs = 0 <;> simp [h])
        exact computableInPolyTime_slpGate_mk hop hl' hr'
      exact ComputableInPolyTime.mapWith hfg hbase hgs
    have houtReg : ComputableInPolyTime
        (fun P : MvSLP =>
          if P.gates.length = 0 then
            (if P.numVars = 0 then 0 else (3 + P.numVars * (P.size + 2)) + (P.numVars - 1))
          else (3 + P.numVars * (P.size + 2)) + P.numVars + P.gates.length - 1)
        encMvSLP encNat := by
      have hnBin := ComputableInPolyTime.unary_to_binary.comp hn
      have hsBin := ComputableInPolyTime.unary_to_binary.comp hs
      have hcs0 : ComputableInPolyTime (fun P : MvSLP => decide (P.gates.length = 0))
          encMvSLP encBool :=
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hsBin)).of_enc_eq
          fun P => congrArg encBool (by cases h : P.gates.length <;> simp [MvSLP.size_eq_length, h])
      have hcn0 : ComputableInPolyTime (fun P : MvSLP => decide (P.numVars = 0))
          encMvSLP encBool :=
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_pos.comp hnBin)).of_enc_eq
          fun P => congrArg encBool (by cases h : P.numVars <;> simp [h])
      exact (ComputableInPolyTime.ite hcs0
        (ComputableInPolyTime.ite hcn0 (ComputableInPolyTime.const 0)
          (hbase.binary_add' (hnBin.binary_sub' (ComputableInPolyTime.const 1))))
        (((hbase.binary_add' hnBin).binary_add' hsBin).binary_sub'
          (ComputableInPolyTime.const 1))).of_enc_eq fun P => congrArg encNat (by
            by_cases h1 : P.gates.length = 0 <;> by_cases h2 : P.numVars = 0 <;>
              simp [MvSLP.size_eq_length, h1, h2])
    have hlast := ComputableInPolyTime.cons'
      (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
        (ComputableInPolyTime.const 0) houtReg)
      (ComputableInPolyTime.const [])
    have h12 := (ComputableInPolyTime.listAppend encSLPGate).comp (hsqChain.prod hvarGates)
    have h123 := (ComputableInPolyTime.listAppend encSLPGate).comp (h12.prod htransGates)
    have hall := (ComputableInPolyTime.listAppend encSLPGate).comp (h123.prod hlast)
    exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall
  refine ⟨fun p => (mvSLPToPolySLP p.1, p.2),
    (hcomp.comp (ComputableInPolyTime.fst encMvSLP encNat)).prod
      (ComputableInPolyTime.snd encMvSLP encNat), fun ⟨P, d⟩ => ?_⟩
  change P.eval.totalDegree ≤ d ↔ (mvSLPToPolySLP P).eval.natDegree ≤ d
  rw [natDegree_mvSLPToPolySLP]

/-- **Observation (`obs:mdegslptodegslp`, Appendix C)**:
`MDegSLP` and `DegSLP` are equivalent under deterministic polynomial-time many-one reductions. -/
theorem mDegSLP_equiv_degSLP :
    PolyTimeReducible (encPair encMvSLP encNat) (encPair encPolySLP encNat) MDegSLP DegSLP ∧
      PolyTimeReducible (encPair encPolySLP encNat) (encPair encMvSLP encNat) DegSLP MDegSLP :=
  ⟨mDegSLP_reduces_degSLP, degSLP_reduces_mDegSLP⟩

end Papers.arxiv_2403_00115
