module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15979.AntimirovBound
public import Papers.arxiv_2411_15979.AntimirovPrimrec
public import Papers.arxiv_2411_15979.BinaryEncoding
public import Papers.arxiv_2411_15979.MachineRepresentability

import all Papers.arxiv_2411_15979.BinaryEncoding
import all Papers.arxiv_2411_15979.TwoCounterMachine

/-!
# Computable Pre-Kleene Completeness for Two-Counter Machines

This module completes the formalization of Section 3 and Section 5.3 of `arXiv:2411.15979v1`
under standard Lean axioms:

* Bounded-output finite-automaton representability step and star iteration bounds
  (`representable_step_of_finiteAutomaton`, `representable_star_finite_with_bound`) carrying an
  explicit residue term `allTrace X.double * ρe * e∗` whenever `A.states` is bounded by `ρe`.
* Computable syntactic encoding of two-counter transition terms (`diagExpr`, `encodeInstrExpr`,
  `machineTransitionExpr`) and explicit computable residue term `machineResidueExpr qs M`.
* Shared `ℕ`-indexed transition and residue expressions (`liftMachineDouble`,
  `transitionExprOfInstrs`, `residueExprNat`), primitive recursiveness (`primrec₂_residueExprNat`),
  functorial lifting (`residueExprNat_eq_map`), and `Encodable.encode` preservation under lifting
  `Fin (k + 1)` symbols to `ℕ` (`encode_regExpr_map_liftMachineDouble`).
* `completeness_halt_expr`, `completeness_halt_of_fintype`, and `completeness_halt`
  (`\label{thm:completeness}`, `main.tex:813–819, 1675–1689`): computable and arbitrary-`Fintype`
  uniform pre-KA completeness over all configurations `s ≤ allConfigs Q` reaching `haltTrace true`.
* `completeness_diag_counterexample`: compiling counterexample showing that interpreting `s`
  diagonally (`diagT (ofS s)`, i.e. omitting the `_r` subscript in `main.tex:818, 1684`) fails
  already on a 1-step halting machine.

## Main declarations

* `Papers.arxiv_2411_15979.diagExpr`,
  `Papers.arxiv_2411_15979.encodeInstrExpr`,
  `Papers.arxiv_2411_15979.machineTransitionExpr`,
  `Papers.arxiv_2411_15979.machineSymList`,
  `Papers.arxiv_2411_15979.machineDoubleSymList`,
  `Papers.arxiv_2411_15979.allTraceExpr`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.machineResidueExpr`: computable regular-expression
  constructors for transition relations and uniform residues.
* `Papers.arxiv_2411_15979.liftMachineDouble`,
  `Papers.arxiv_2411_15979.transitionExprOfInstrs`,
  `Papers.arxiv_2411_15979.residueExprNat`,
  `Papers.arxiv_2411_15979.primrec₂_residueExprNat`,
  `Papers.arxiv_2411_15979.residueExprNat_eq_map`,
  `Papers.arxiv_2411_15979.encode_regExpr_map_liftMachineDouble`: shared `ℕ`-indexed transition
  and residue expressions, primitive recursiveness, and `Fin`-lifting code preservation.
* `Papers.arxiv_2411_15979.TwoCounterMachine.completeness_halt_expr`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.completeness_halt_of_fintype`,
  `Papers.arxiv_2411_15979.TwoCounterMachine.completeness_halt`: computable and existential
  pre-KA completeness.
* `Papers.arxiv_2411_15979.completeness_diag_counterexample`: erratum witness for the omitted
  `_r` subscript in `\label{thm:completeness}`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (`\label{thm:completeness}`, `main.tex:813–819`) and Section
  5.3 (`\label{sec:finalizing}`, `main.tex:1672–1689`).
-/

public section

namespace Papers.arxiv_2411_15979

open scoped Computability

universe u

/-! ### Finite-Automaton Parameterized Representability Bound -/

section BoundTransport

private theorem finset_sum_mul_right'' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (f : ι → α) (b : α) :
    (∑ i ∈ s, f i) * b = ∑ i ∈ s, f i * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_mul, ih, Finset.sum_insert hi]

private theorem finset_mul_sum_left'' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (a : α) (f : ι → α) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, mul_add, ih, Finset.sum_insert hi]

private theorem representable_step_of_finiteAutomaton {X : CommSet.{u}} [Fintype X]
    [DecidableEq X] [Fintype X.double]
    {L : FreePreKA X} {e ρe : FreePreKA X.double}
    (hL_left : projLeftT e ≤ L) (hpf : IsPrefixFree L) (hbo : HasBoundedOutput e)
    (A : FiniteAutomaton X.double) (heA : e ∈ A.states) (hρe : ∀ a ∈ A.states, a ≤ ρe)
    (Λ : Finset (TraceMonoid X)) (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite)
    (hΛ : finsetSumOfS Λ ≤ L) :
    inrT (finsetSumOfS Λ) * e ≤
      diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
        diagT (allTrace X) * neqTerm X * (allTrace X.double * ρe) := by
  classical
  obtain ⟨k, hk_fanout, hexp⟩ := expansion_of_boundedOutput A heA hbo
  have h1_le_ρe : (1 : FreePreKA X.double) ≤ ρe := hρe 1 A.one_mem
  let ρ : FreePreKA X.double := allTrace X.double * ρe
  let ε : FreePreKA X.double := diagT (allTrace X) * neqTerm X * ρ
  have hsingle : ∀ (s : TraceMonoid X), FreePreKA.ofS s ≤ L →
      ∀ (hfin_s : (nextTraces e ({s} : Set (TraceMonoid X))).Finite),
        inrT (FreePreKA.ofS s) * e ≤
          diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) + ε := by
    intro s hsL hfin_s
    let n : ℕ := TraceMonoid.wordLength s
    let p : ℕ := (k + 1) * (n + 1)
    obtain ⟨res, hres_mem, hdecomp⟩ := hexp (p + 1)
    let S₁ := (traceFinsetLeLt e (p + 1)).filter (fun s' ↦ projLeftS s' = s)
    let S₂ := (traceFinsetLeLt e (p + 1)).filter (fun s' ↦ ¬ projLeftS s' = s)
    let S₃ := (traceFinsetExact X.double (p + 1)).filter
      (fun s' ↦ TraceMonoid.wordLength (projRightS s') ≤
        (TraceMonoid.wordLength (projLeftS s') + 1) * k)
    have hgoal1 : inrT (FreePreKA.ofS s) * ∑ s' ∈ S₁, FreePreKA.ofS s' =
        diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) := by
      have hbij : (∑ s' ∈ S₁, FreePreKA.ofS s') =
          ∑ t ∈ hfin_s.toFinset, inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS t) := by
        refine Finset.sum_bij (fun s' _ ↦ projRightS s') ?_ ?_ ?_ ?_
        · intro s' hs'
          rw [Finset.mem_filter, mem_traceFinsetLeLt] at hs'
          rw [Set.Finite.mem_toFinset, mem_nextTraces]
          refine ⟨s, Set.mem_singleton s, relates_iff.mpr ?_⟩
          rw [← hs'.2, inlS_projLeftS_mul_inrS_projRightS]; exact hs'.1.1
        · intro s₁ hs₁ s₂ hs₂ hpr
          rw [Finset.mem_filter] at hs₁ hs₂
          rw [← inlS_projLeftS_mul_inrS_projRightS s₁, ← inlS_projLeftS_mul_inrS_projRightS s₂,
            hs₁.2, hs₂.2, hpr]
        · intro t ht
          rw [Set.Finite.mem_toFinset, mem_nextTraces] at ht
          obtain ⟨s₀, hs₀, hrel⟩ := ht; rw [Set.mem_singleton_iff] at hs₀; rw [hs₀] at hrel
          refine ⟨inlS s * inrS t, ?_, by simp⟩
          rw [Finset.mem_filter, mem_traceFinsetLeLt]
          have hle : FreePreKA.ofS (inlS s * inrS t) ≤ e := relates_iff.mp hrel
          have hbd := hk_fanout (inlS s * inrS t) hle
          simp only [map_mul, projRightS_inlS, projRightS_inrS, one_mul,
            projLeftS_inlS, projLeftS_inrS, mul_one] at hbd
          refine ⟨⟨hle, ?_⟩, by simp⟩
          rw [TraceMonoid.wordLength_mul, wordLength_inlS, wordLength_inrS]
          have hp_eq : p = (n + 1) * k + n + 1 := by
            dsimp only [p]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k (n + 1)]; omega
          dsimp only [n] at hp_eq hbd; omega
        · intro s' hs'
          rw [Finset.mem_filter] at hs'
          rw [inlT_ofS, inrT_ofS, ← map_mul, ← hs'.2, inlS_projLeftS_mul_inrS_projRightS]
      rw [hbij, finset_mul_sum_left'']
      calc
        ∑ t ∈ hfin_s.toFinset,
            inrT (FreePreKA.ofS s) * (inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS t))
          = ∑ t ∈ hfin_s.toFinset,
              (inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS s)) * inrT (FreePreKA.ofS t) :=
              Finset.sum_congr rfl fun t _ ↦ by rw [← mul_assoc, ← inlT_ofS_mul_inrT_ofS_comm]
        _ = (inlT (FreePreKA.ofS s) * inrT (FreePreKA.ofS s)) *
              ∑ t ∈ hfin_s.toFinset, inrT (FreePreKA.ofS t) :=
            (finset_mul_sum_left'' _ _ _).symm
        _ = diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) := by
              rw [diagT_ofS, diagS_eq_inlS_mul_inrS, map_mul, ← inlT_ofS, ← inrT_ofS,
                inrT_finsetSumOfS]
    have hgoal2 : inrT (FreePreKA.ofS s) * ∑ s' ∈ S₂, FreePreKA.ofS s' ≤ ε := by
      rw [finset_mul_sum_left'']
      refine finset_sum_le_iff.mpr fun s' hs' ↦ ?_
      rw [Finset.mem_filter, mem_traceFinsetLeLt] at hs'
      have hpl_le : FreePreKA.ofS (projLeftS s') ≤ L := by
        simpa only [projLeftT_ofS] using (projLeftT.mono hs'.1.1).trans hL_left
      have hnp₁ : ¬ IsTracePrefix s (projLeftS s') :=
        fun hp ↦ hs'.2 (isPrefixFree_iff.mp hpf s (projLeftS s') hsL hpl_le hp).symm
      have hnp₂ : ¬ IsTracePrefix (projLeftS s') s :=
        fun hp ↦ hs'.2 (isPrefixFree_iff.mp hpf (projLeftS s') s hpl_le hsL hp)
      have hsplit : FreePreKA.ofS s' =
          inlT (FreePreKA.ofS (projLeftS s')) * FreePreKA.ofS (inrS (projRightS s')) := by
        rw [inlT_ofS, ← map_mul, inlS_projLeftS_mul_inrS_projRightS]
      calc
        inrT (FreePreKA.ofS s) * FreePreKA.ofS s'
          = inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
              FreePreKA.ofS (inrS (projRightS s')) * 1 := by rw [hsplit, ← mul_assoc, mul_one]
        _ ≤ inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
              allTrace X.double * ρe :=
              mul_le_mul' (mul_right_mono (ofS_le_allTrace _)) h1_le_ρe
        _ ≤ diagT (allTrace X) * neqTerm X * allTrace X.double * ρe :=
              mul_left_mono (mismatch_le hnp₁ hnp₂)
        _ = ε := mul_assoc _ _ _
    have hgoal3 : inrT (FreePreKA.ofS s) * ∑ s' ∈ S₃, FreePreKA.ofS s' * res s' ≤ ε := by
      rw [finset_mul_sum_left'']
      refine finset_sum_le_iff.mpr fun s' hs' ↦ ?_
      have hs'_mem := hs'
      rw [Finset.mem_filter, mem_traceFinsetExact] at hs'
      by_cases hres0 : res s' = 0
      · rw [hres0, mul_zero, mul_zero]; exact bot_le
      · obtain ⟨s'', hs''⟩ := exists_ofS_le_of_ne_zero hres0
        have hlen_gt : n < TraceMonoid.wordLength (projLeftS s') := by
          by_contra hle
          have hle' : TraceMonoid.wordLength (projLeftS s') ≤ n := Nat.le_of_not_lt hle
          have hsum := wordLength_eq_add_proj s'
          have h1 : TraceMonoid.wordLength s' ≤
              (TraceMonoid.wordLength (projLeftS s') + 1) * (k + 1) := by
            have := hs'.2; rw [Nat.mul_add, Nat.mul_one]; omega
          have h2 := Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right hle' 1)
          have hp_comm : (n + 1) * (k + 1) = p := Nat.mul_comm (n + 1) (k + 1)
          omega
        have hs's''_le : FreePreKA.ofS (s' * s'') ≤ e := by
          calc
            FreePreKA.ofS (s' * s'') = FreePreKA.ofS s' * FreePreKA.ofS s'' := map_mul _ _ _
            _ ≤ FreePreKA.ofS s' * res s' := mul_right_mono hs''
            _ ≤ ∑ t ∈ S₃, FreePreKA.ofS t * res t :=
                le_finset_sum_of_mem (f := fun t ↦ FreePreKA.ofS t * res t) hs'_mem
            _ ≤ (∑ t ∈ traceFinsetLeLt e (p + 1), FreePreKA.ofS t) +
                  ∑ t ∈ S₃, FreePreKA.ofS t * res t := le_add_self
            _ = e := hdecomp.symm
        have hpl_le : FreePreKA.ofS (projLeftS (s' * s'')) ≤ L := by
          simpa only [projLeftT_ofS] using (projLeftT.mono hs's''_le).trans hL_left
        have hnp₁ : ¬ IsTracePrefix s (projLeftS s') := by
          intro hp
          obtain ⟨t, ht⟩ := isTracePrefix_iff.mp hp
          have hp' : IsTracePrefix s (projLeftS (s' * s'')) :=
            isTracePrefix_iff.mpr ⟨t * projLeftS s'', by rw [map_mul, ← mul_assoc, ht]⟩
          have heq := isPrefixFree_iff.mp hpf s (projLeftS (s' * s'')) hsL hpl_le hp'
          have hl := congrArg TraceMonoid.wordLength heq
          rw [map_mul, TraceMonoid.wordLength_mul] at hl; dsimp only [n] at hlen_gt; omega
        have hnp₂ : ¬ IsTracePrefix (projLeftS s') s := fun hp ↦ by
          have hl := hp.wordLength_le; dsimp only [n] at hlen_gt; omega
        have hsplit : FreePreKA.ofS s' =
            inlT (FreePreKA.ofS (projLeftS s')) * FreePreKA.ofS (inrS (projRightS s')) := by
          rw [inlT_ofS, ← map_mul, inlS_projLeftS_mul_inrS_projRightS]
        calc
          inrT (FreePreKA.ofS s) * (FreePreKA.ofS s' * res s')
            = inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
                FreePreKA.ofS (inrS (projRightS s')) * res s' := by
                rw [hsplit, ← mul_assoc, ← mul_assoc]
          _ ≤ inrT (FreePreKA.ofS s) * inlT (FreePreKA.ofS (projLeftS s')) *
                allTrace X.double * ρe :=
                mul_le_mul' (mul_right_mono (ofS_le_allTrace _)) (hρe _ (hres_mem s'))
          _ ≤ diagT (allTrace X) * neqTerm X * allTrace X.double * ρe :=
                mul_left_mono (mismatch_le hnp₁ hnp₂)
          _ = ε := mul_assoc _ _ _
    have hsplit_e : e =
        ((∑ s' ∈ S₁, FreePreKA.ofS s') + ∑ s' ∈ S₂, FreePreKA.ofS s') +
          ∑ s' ∈ S₃, FreePreKA.ofS s' * res s' := by
      rw [hdecomp, Finset.sum_filter_add_sum_filter_not]
    calc
      inrT (FreePreKA.ofS s) * e
        = (inrT (FreePreKA.ofS s) * ∑ s' ∈ S₁, FreePreKA.ofS s') +
            (inrT (FreePreKA.ofS s) * ∑ s' ∈ S₂, FreePreKA.ofS s') +
            (inrT (FreePreKA.ofS s) * ∑ s' ∈ S₃, FreePreKA.ofS s' * res s') := by
            rw [hsplit_e, mul_add, mul_add]
      _ ≤ diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) + ε + ε :=
            add_le_add (add_le_add hgoal1.le hgoal2) hgoal3
      _ = diagT (FreePreKA.ofS s) * inrT (finsetSumOfS hfin_s.toFinset) + ε := by
            rw [add_assoc, add_idem]
  rw [inrT_finsetSumOfS, finset_sum_mul_right'']
  refine finset_sum_le_iff.mpr fun s hs ↦ ?_
  have hsL : FreePreKA.ofS s ≤ L := finsetSumOfS_le_iff.mp hΛ s hs
  have hfin_s := hbo.finite_nextTraces (Set.finite_singleton s)
  refine (hsingle s hsL hfin_s).trans (add_le_add ?_ le_rfl)
  refine mul_le_mul' (diagT.mono ?_) (inrT.mono (finsetSumOfS_mono ?_))
  · rw [finsetSumOfS_def]; exact le_finset_sum_of_mem hs
  · intro t ht; rw [Set.Finite.mem_toFinset] at ht ⊢
    exact nextTraces_mono e (Set.singleton_subset_iff.mpr hs) ht

private theorem representable_star_finite_with_bound {X : CommSet.{u}} [Fintype X] [DecidableEq X]
    {L : FreePreKA X} {e ρ' : FreePreKA X.double}
    (hleft : projLeftT e ≤ L) (hright : projRightT e ≤ L)
    (hfin_all : ∀ Λ : Finset (TraceMonoid X), (nextTraces e (Λ : Set (TraceMonoid X))).Finite)
    (hstep : ∀ (Λ : Finset (TraceMonoid X))
      (hfin : (nextTraces e (Λ : Set (TraceMonoid X))).Finite), finsetSumOfS Λ ≤ L →
        inrT (finsetSumOfS Λ) * e ≤
          diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
            diagT (allTrace X) * neqTerm X * ρ') :
    ∀ (n : ℕ) (Λ : Finset (TraceMonoid X))
      (hfinLt : (nextTracesLt e n (Λ : Set (TraceMonoid X))).Finite),
      finsetSumOfS Λ ≤ L → nextTracesIter e n (Λ : Set (TraceMonoid X)) = ∅ →
        inrT (finsetSumOfS Λ) * e∗ ≤
          diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
            diagT (allTrace X) * neqTerm X * (ρ' * e∗) := by
  classical
  have hrep : RepresentableRel L e :=
    representableRel_iff.mpr ⟨hleft, hright, hfin_all, ρ', hstep⟩
  have hind : ∀ (n : ℕ) (Λ : Finset (TraceMonoid X))
      (hfinLt : (nextTracesLt e n (Λ : Set (TraceMonoid X))).Finite)
      (hfinN : (nextTracesIter e n (Λ : Set (TraceMonoid X))).Finite),
      finsetSumOfS Λ ≤ L →
        inrT (finsetSumOfS Λ) * e∗ ≤
          diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
            diagT (allTrace X) * inrT (finsetSumOfS hfinN.toFinset) * e∗ +
            diagT (allTrace X) * neqTerm X * (ρ' * e∗) := by
    let ε : FreePreKA X.double := diagT (allTrace X) * neqTerm X * (ρ' * e∗)
    intro n
    induction n with
    | zero =>
        intro Λ hfinLt hfinN _
        have heqN : hfinN.toFinset = Λ := by ext s; simp
        rw [heqN]
        calc
          inrT (finsetSumOfS Λ) * e∗
            = 1 * inrT (finsetSumOfS Λ) * e∗ := by rw [one_mul]
          _ ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) * e∗ :=
              mul_left_mono (mul_left_mono (one_le_diagT_allTrace X))
          _ ≤ diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
                diagT (allTrace X) * inrT (finsetSumOfS Λ) * e∗ := le_add_self
          _ ≤ diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
                diagT (allTrace X) * inrT (finsetSumOfS Λ) * e∗ + ε := le_self_add
    | succ n ih =>
        intro Λ hfinLt hfinN hΛ
        have hfin1 := hfin_all Λ
        let Λ' : Finset (TraceMonoid X) := hfin1.toFinset
        have hΛ'_coe : (Λ' : Set (TraceMonoid X)) = nextTraces e (Λ : Set (TraceMonoid X)) :=
          Set.Finite.coe_toFinset hfin1
        have hfinLt' := hrep.finite_nextTracesLt n Λ'.finite_toSet
        have hfinN' := hrep.finite_nextTracesIter n Λ'.finite_toSet
        have heqN : hfinN'.toFinset = hfinN.toFinset := by
          ext s; simp only [Set.Finite.mem_toFinset, hΛ'_coe, nextTracesIter_succ_left]
        have heqLt : hfinLt.toFinset = Λ ∪ hfinLt'.toFinset := by
          ext s; simp only [Set.Finite.mem_toFinset, Finset.mem_union, nextTracesLt_succ,
            Set.mem_union, Finset.mem_coe, hΛ'_coe]
        have hih := ih Λ' hfinLt' hfinN' (hrep.nextTraces_le Λ hfin1)
        have hstep_mul : inrT (finsetSumOfS Λ) * e * e∗ ≤
            diagT (finsetSumOfS Λ) * (inrT (finsetSumOfS Λ') * e∗) + ε := by
          calc
            inrT (finsetSumOfS Λ) * e * e∗
              ≤ (diagT (finsetSumOfS Λ) * inrT (finsetSumOfS Λ') +
                  diagT (allTrace X) * neqTerm X * ρ') * e∗ := mul_left_mono (hstep Λ hfin1 hΛ)
            _ = diagT (finsetSumOfS Λ) * (inrT (finsetSumOfS Λ') * e∗) + ε := by
                rw [add_mul, mul_assoc, mul_assoc]
        have habs₁ :
            diagT (finsetSumOfS Λ) * (diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset)) ≤
              diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) := by
          rw [← mul_assoc]; exact mul_left_mono (finsetSumOfS_mul_diagT_allTrace_le Λ)
        have habs₂ :
            diagT (finsetSumOfS Λ) *
                (diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗) ≤
              diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗ := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_left_mono (mul_left_mono (finsetSumOfS_mul_diagT_allTrace_le Λ))
        have habs₃ : diagT (finsetSumOfS Λ) * ε ≤ ε := by
          dsimp only [ε]
          calc
            diagT (finsetSumOfS Λ) * (diagT (allTrace X) * neqTerm X * (ρ' * e∗))
              = (diagT (finsetSumOfS Λ) * diagT (allTrace X)) * neqTerm X * (ρ' * e∗) := by
                  simp only [mul_assoc]
            _ ≤ diagT (allTrace X) * neqTerm X * (ρ' * e∗) :=
                  mul_left_mono (mul_left_mono (finsetSumOfS_mul_diagT_allTrace_le Λ))
        have hfirst : inrT (finsetSumOfS Λ) ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) := by
          calc
            inrT (finsetSumOfS Λ) = 1 * inrT (finsetSumOfS Λ) := (one_mul _).symm
            _ ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) :=
                mul_left_mono (one_le_diagT_allTrace X)
        have hlt_sum : diagT (allTrace X) * inrT (finsetSumOfS Λ) +
              diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) =
            diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) := by
          rw [heqLt, finsetSumOfS_union, map_add, mul_add]
        calc
          inrT (finsetSumOfS Λ) * e∗
            = inrT (finsetSumOfS Λ) * (1 + e * e∗) := by nth_rw 1 [preKstar_eq_one_add_mul e]
          _ = inrT (finsetSumOfS Λ) + inrT (finsetSumOfS Λ) * e * e∗ := by
              rw [mul_add, mul_one, mul_assoc]
          _ ≤ inrT (finsetSumOfS Λ) +
                (diagT (finsetSumOfS Λ) * (inrT (finsetSumOfS Λ') * e∗) + ε) :=
              add_le_add le_rfl hstep_mul
          _ ≤ inrT (finsetSumOfS Λ) +
                (diagT (finsetSumOfS Λ) *
                  (diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) +
                    diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗ + ε) + ε) :=
              add_le_add le_rfl (add_le_add (mul_right_mono hih) le_rfl)
          _ = inrT (finsetSumOfS Λ) +
                ((diagT (finsetSumOfS Λ) *
                    (diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset)) +
                  diagT (finsetSumOfS Λ) *
                    (diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗)) +
                  (diagT (finsetSumOfS Λ) * ε + ε)) := by rw [mul_add, mul_add, add_assoc]
          _ ≤ diagT (allTrace X) * inrT (finsetSumOfS Λ) +
                ((diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset) +
                  diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗) + (ε + ε)) :=
              add_le_add hfirst (add_le_add (add_le_add habs₁ habs₂) (add_le_add habs₃ le_rfl))
          _ = (diagT (allTrace X) * inrT (finsetSumOfS Λ) +
                diagT (allTrace X) * inrT (finsetSumOfS hfinLt'.toFinset)) +
                diagT (allTrace X) * inrT (finsetSumOfS hfinN'.toFinset) * e∗ + ε := by
              rw [add_idem, ← add_assoc, ← add_assoc]
          _ = diagT (allTrace X) * inrT (finsetSumOfS hfinLt.toFinset) +
                diagT (allTrace X) * inrT (finsetSumOfS hfinN.toFinset) * e∗ + ε := by
              rw [hlt_sum, heqN]
  intro n Λ hfinLt hΛ hempty
  have hfinN : (nextTracesIter e n (Λ : Set (TraceMonoid X))).Finite := by
    rw [hempty]; exact Set.finite_empty
  have hbound := hind n Λ hfinLt hfinN hΛ
  have hemptyFin : hfinN.toFinset = ∅ := by ext s; simp [hempty]
  rw [hemptyFin, finsetSumOfS_empty, map_zero, mul_zero, zero_mul, add_zero] at hbound
  exact hbound

end BoundTransport

/-! ### Computable Transition Expressions and Pre-KA Completeness (`thm:completeness`) -/

section Completeness

/-- Syntactic diagonal pair `x_l x_r` over `X.double`. -/
def diagExpr {X : CommSet.{u}} (x : X) : RegularExpression X.double.carrier :=
  .char (Sum.inl x : X.double.carrier) * .char (Sum.inr x : X.double.carrier)

theorem diagExpr_def {X : CommSet.{u}} (x : X) :
    diagExpr x = .char (Sum.inl x : X.double.carrier) * .char (Sum.inr x : X.double.carrier) := by
  rfl

/-- Syntactic encoding of a two-counter instruction `i` as a `RegularExpression`. -/
def encodeInstrExpr {Q : Type u} :
    TwoCounterInstr Q → RegularExpression (machineCommSet Q).double.carrier
  | .inc .one q =>
      .char (Sum.inr .symA) * (diagExpr (X := machineCommSet Q) .symA).star *
        (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q))
  | .jzdec .one q₁ q₂ =>
      (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q₁)) +
        .char (Sum.inl .symA) * (diagExpr (X := machineCommSet Q) .symA).star *
          (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q₂))
  | .inc .two q =>
      (diagExpr (X := machineCommSet Q) .symA).star * .char (Sum.inr .symB) *
        (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q))
  | .jzdec .two q₁ q₂ =>
      (diagExpr (X := machineCommSet Q) .symA).star * .char (Sum.inr (.state q₁)) +
        (diagExpr (X := machineCommSet Q) .symA).star * .char (Sum.inl .symB) *
          (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q₂))
  | .halt x => .char (Sum.inr (.haltSym x))

theorem encodeInstrExpr_inc_one {Q : Type u} (q : Q) :
    encodeInstrExpr (.inc .one q) =
      .char (Sum.inr .symA) * (diagExpr (X := machineCommSet Q) .symA).star *
        (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q)) := by
  rfl

theorem encodeInstrExpr_jzdec_one {Q : Type u} (q₁ q₂ : Q) :
    encodeInstrExpr (.jzdec .one q₁ q₂) =
      (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q₁)) +
        .char (Sum.inl .symA) * (diagExpr (X := machineCommSet Q) .symA).star *
          (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q₂)) := by
  rfl

theorem encodeInstrExpr_inc_two {Q : Type u} (q : Q) :
    encodeInstrExpr (.inc .two q) =
      (diagExpr (X := machineCommSet Q) .symA).star * .char (Sum.inr .symB) *
        (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q)) := by
  rfl

theorem encodeInstrExpr_jzdec_two {Q : Type u} (q₁ q₂ : Q) :
    encodeInstrExpr (.jzdec .two q₁ q₂) =
      (diagExpr (X := machineCommSet Q) .symA).star * .char (Sum.inr (.state q₁)) +
        (diagExpr (X := machineCommSet Q) .symA).star * .char (Sum.inl .symB) *
          (diagExpr (X := machineCommSet Q) .symB).star * .char (Sum.inr (.state q₂)) := by
  rfl

theorem encodeInstrExpr_halt {Q : Type u} (x : Bool) :
    encodeInstrExpr (Q := Q) (.halt x) = .char (Sum.inr (.haltSym x)) := by rfl

/-- Computable `RegularExpression` encoding `M.transitionRel` from a control-state listing `qs`.
-/
def machineTransitionExpr {Q : Type u} (qs : List Q) (M : TwoCounterMachine Q) :
    RegularExpression (machineCommSet Q).double.carrier :=
  sumRegExpr (qs.map fun q ↦ encodeInstrExpr (M.instr q) * .char (Sum.inl (.state q)))

theorem machineTransitionExpr_def {Q : Type u} (qs : List Q) (M : TwoCounterMachine Q) :
    machineTransitionExpr qs M =
      sumRegExpr (qs.map fun q ↦ encodeInstrExpr (M.instr q) * .char (Sum.inl (.state q))) := by
  rfl

/-- Computable list of `MachineSym Q` symbols generated from a control-state listing `qs`. -/
def machineSymList {Q : Type u} (qs : List Q) : List (MachineSym Q) :=
  qs.map .state ++ [.symA, .symB, .haltSym false, .haltSym true]

theorem machineSymList_def {Q : Type u} (qs : List Q) :
    machineSymList qs = qs.map .state ++ [.symA, .symB, .haltSym false, .haltSym true] := by rfl

/-- Computable list of doubled alphabet symbols `(machineCommSet Q).double` from `qs`. -/
def machineDoubleSymList {Q : Type u} (qs : List Q) : List (machineCommSet Q).double.carrier :=
  (machineSymList qs).map Sum.inl ++ (machineSymList qs).map Sum.inr

theorem machineDoubleSymList_def {Q : Type u} (qs : List Q) :
    machineDoubleSymList qs =
      (machineSymList qs).map Sum.inl ++ (machineSymList qs).map Sum.inr := by rfl

/-- Computable universal `RegularExpression` `(∑ x ∈ syms, x)∗`. -/
def allTraceExpr {X : Type*} (syms : List X) : RegularExpression X :=
  (sumRegExpr (syms.map .char)).star

theorem allTraceExpr_def {X : Type*} (syms : List X) :
    allTraceExpr syms = (sumRegExpr (syms.map .char)).star := by rfl

namespace TwoCounterMachine

/-- Explicit computable `RegularExpression` witness `ρ` for `thm:completeness` (`main.tex:815,
921`), parameterized by a control-state listing `qs` (`List.finRange (k + 1)` for `Fin (k + 1)`).
-/
def machineResidueExpr {Q : Type u} (qs : List Q) (M : TwoCounterMachine Q) :
    RegularExpression (machineCommSet Q).double.carrier :=
  allTraceExpr (machineDoubleSymList qs) * antimirovBound (machineTransitionExpr qs M) *
    (machineTransitionExpr qs M).star

theorem machineResidueExpr_def {Q : Type u} (qs : List Q) (M : TwoCounterMachine Q) :
    machineResidueExpr qs M =
      allTraceExpr (machineDoubleSymList qs) * antimirovBound (machineTransitionExpr qs M) *
        (machineTransitionExpr qs M).star := by rfl

end TwoCounterMachine

private theorem mk_char_inl_machine {Q : Type u} (sym : MachineSym Q) :
    FreePreKA.mk (X := (machineCommSet Q).double) (.char (Sum.inl sym)) =
      inlT (FreePreKA.of (X := machineCommSet Q) sym) :=
  (FreePreKA.mk_char (X := (machineCommSet Q).double) (Sum.inl sym)).trans
    (inlT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym).symm

private theorem mk_char_inr_machine {Q : Type u} (sym : MachineSym Q) :
    FreePreKA.mk (X := (machineCommSet Q).double) (.char (Sum.inr sym)) =
      inrT (FreePreKA.of (X := machineCommSet Q) sym) :=
  (FreePreKA.mk_char (X := (machineCommSet Q).double) (Sum.inr sym)).trans
    (inrT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym).symm

private theorem mk_diagExpr_machine {Q : Type u} (sym : MachineSym Q) :
    FreePreKA.mk (diagExpr (X := machineCommSet Q) sym) =
      diagT (FreePreKA.of (X := machineCommSet Q) sym) := by
  let s : (machineCommSet Q).carrier := sym
  change FreePreKA.mk (diagExpr (X := machineCommSet Q) s) =
    diagT (FreePreKA.of (X := machineCommSet Q) s)
  rw [diagExpr_def, FreePreKA.mk_mul, mk_char_inl_machine, mk_char_inr_machine, diagT_of]

private theorem properStarExpr_diagExpr {Q : Type u} (sym : MachineSym Q) :
    ProperStarExpr ((diagExpr (X := machineCommSet Q) sym).star) := by
  let s : (machineCommSet Q).carrier := sym
  change ProperStarExpr ((diagExpr (X := machineCommSet Q) s).star)
  rw [properStarExpr_star_iff, diagExpr_def, properStarExpr_comp_iff]
  refine ⟨⟨properStarExpr_char (X := (machineCommSet Q).double) _,
    properStarExpr_char (X := (machineCommSet Q).double) _⟩, ?_⟩
  let sl : ((machineCommSet Q).oplus (machineCommSet Q)).carrier := Sum.inl sym
  let sr : ((machineCommSet Q).oplus (machineCommSet Q)).carrier := Sum.inr sym
  rw [← diagExpr_def, mk_diagExpr_machine, diagT_of (X := machineCommSet Q) sym,
    inlT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym,
    inrT_of (X := machineCommSet Q) (Y := machineCommSet Q) sym]
  change nullHom (FreePreKA.of (X := (machineCommSet Q).double) sl *
    FreePreKA.of (X := (machineCommSet Q).double) sr) = false
  rw [nullHom_mul_eq_and, nullHom_of, nullHom_of, Bool.false_and]

private theorem mk_encodeInstrExpr {Q : Type u} (i : TwoCounterInstr Q) :
    FreePreKA.mk (encodeInstrExpr i) = TwoCounterMachine.encodeInstr i := by
  cases i with
  | inc r q =>
      cases r
      · rw [encodeInstrExpr_inc_one, TwoCounterMachine.encodeInstr_inc_one, termA_def, termB_def,
          FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul,
          FreePreKA.mk_star, FreePreKA.mk_star,
          mk_char_inr_machine, mk_char_inr_machine, mk_diagExpr_machine, mk_diagExpr_machine]
      · rw [encodeInstrExpr_inc_two, TwoCounterMachine.encodeInstr_inc_two, termA_def, termB_def,
          FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul,
          FreePreKA.mk_star, FreePreKA.mk_star,
          mk_char_inr_machine, mk_char_inr_machine, mk_diagExpr_machine, mk_diagExpr_machine]
  | jzdec r q₁ q₂ =>
      cases r
      · rw [encodeInstrExpr_jzdec_one, TwoCounterMachine.encodeInstr_jzdec_one,
          termA_def, termB_def,
          FreePreKA.mk_add, FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul,
          FreePreKA.mk_star, FreePreKA.mk_star, mk_char_inl_machine, mk_char_inr_machine,
          mk_char_inr_machine, mk_diagExpr_machine, mk_diagExpr_machine]
      · rw [encodeInstrExpr_jzdec_two, TwoCounterMachine.encodeInstr_jzdec_two,
          termA_def, termB_def,
          FreePreKA.mk_add, FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul,
          FreePreKA.mk_star, FreePreKA.mk_star, mk_char_inl_machine, mk_char_inr_machine,
          mk_char_inr_machine, mk_diagExpr_machine, mk_diagExpr_machine]
  | halt x =>
      rw [encodeInstrExpr_halt, TwoCounterMachine.encodeInstr_halt, mk_char_inr_machine]

private theorem properStarExpr_encodeInstrExpr {Q : Type u} (i : TwoCounterInstr Q) :
    ProperStarExpr (encodeInstrExpr i) := by
  have hc : ∀ x : (machineCommSet Q).double.carrier, ProperStarExpr (RegularExpression.char x) :=
    fun x ↦ properStarExpr_char (X := (machineCommSet Q).double) x
  cases i with
  | inc r q =>
      cases r
      · rw [encodeInstrExpr_inc_one, properStarExpr_comp_iff, properStarExpr_comp_iff,
          properStarExpr_comp_iff]
        exact ⟨⟨⟨hc _, properStarExpr_diagExpr _⟩, properStarExpr_diagExpr _⟩, hc _⟩
      · rw [encodeInstrExpr_inc_two, properStarExpr_comp_iff, properStarExpr_comp_iff,
          properStarExpr_comp_iff]
        exact ⟨⟨⟨properStarExpr_diagExpr _, hc _⟩, properStarExpr_diagExpr _⟩, hc _⟩
  | jzdec r q₁ q₂ =>
      cases r
      · rw [encodeInstrExpr_jzdec_one, properStarExpr_plus_iff, properStarExpr_comp_iff,
          properStarExpr_comp_iff, properStarExpr_comp_iff, properStarExpr_comp_iff]
        exact ⟨⟨properStarExpr_diagExpr _, hc _⟩,
          ⟨⟨⟨hc _, properStarExpr_diagExpr _⟩, properStarExpr_diagExpr _⟩, hc _⟩⟩
      · rw [encodeInstrExpr_jzdec_two, properStarExpr_plus_iff, properStarExpr_comp_iff,
          properStarExpr_comp_iff, properStarExpr_comp_iff, properStarExpr_comp_iff]
        exact ⟨⟨properStarExpr_diagExpr _, hc _⟩,
          ⟨⟨⟨properStarExpr_diagExpr _, hc _⟩, properStarExpr_diagExpr _⟩, hc _⟩⟩
  | halt x => rw [encodeInstrExpr_halt]; exact hc _

theorem mk_machineTransitionExpr {Q : Type u} [Fintype Q] (M : TwoCounterMachine Q)
    {qs : List Q} (hqs : ∀ q : Q, q ∈ qs) :
    FreePreKA.mk (machineTransitionExpr qs M) = M.transitionRel := by
  rw [machineTransitionExpr_def, TwoCounterMachine.transitionRel_def]
  refine le_antisymm ?_ ?_
  · rw [mk_sumRegExpr_le_iff]
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    rw [FreePreKA.mk_mul, mk_encodeInstrExpr, mk_char_inl_machine]
    exact le_finset_sum_of_mem
      (f := fun j : Q ↦ TwoCounterMachine.encodeInstr (M.instr j) *
        inlT (FreePreKA.of (X := machineCommSet Q) (MachineSym.state j)))
      (Finset.mem_univ q)
  · refine finset_sum_le_iff.mpr fun q _ ↦ ?_
    rw [← mk_encodeInstrExpr (M.instr q), ← mk_char_inl_machine (.state q), ← FreePreKA.mk_mul]
    exact mk_le_sumRegExpr_of_mem (List.mem_map.mpr ⟨q, hqs q, rfl⟩)

private theorem properStarExpr_machineTransitionExpr {Q : Type u} (qs : List Q)
    (M : TwoCounterMachine Q) :
    ProperStarExpr (machineTransitionExpr qs M) := by
  rw [machineTransitionExpr_def]
  refine sumRegExpr_properStarExpr fun r hr ↦ ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
  exact (properStarExpr_comp_iff _ _).mpr
    ⟨properStarExpr_encodeInstrExpr (M.instr q), properStarExpr_char _⟩

theorem mk_allTraceExpr_of_mem {X : CommSet.{u}} [Fintype X] {syms : List X.carrier}
    (hsyms : ∀ x : X.carrier, x ∈ syms) :
    FreePreKA.mk (allTraceExpr syms) = allTrace X := by
  rw [allTraceExpr_def, allTrace_def, allCharTerm_def, FreePreKA.mk_star]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [mk_sumRegExpr_le_iff]
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    rw [FreePreKA.mk_char]
    exact le_finset_sum_of_mem (Finset.mem_univ x)
  · refine finset_sum_le_iff.mpr fun x _ ↦ ?_
    rw [← FreePreKA.mk_char]
    exact mk_le_sumRegExpr_of_mem (List.mem_map.mpr ⟨x, hsyms x, rfl⟩)

theorem mk_machineResidueExpr {Q : Type u} [Fintype Q] [Fintype (machineCommSet Q).double]
    (M : TwoCounterMachine Q) {qs : List Q} (hqs : ∀ q : Q, q ∈ qs) :
    FreePreKA.mk (TwoCounterMachine.machineResidueExpr qs M) =
      allTrace (machineCommSet Q).double *
        FreePreKA.mk (antimirovBound (machineTransitionExpr qs M)) *
        (M.transitionRel)∗ := by
  have hsyms : ∀ x : (machineCommSet Q).double.carrier, x ∈ machineDoubleSymList qs := by
    have hmem_sym : ∀ sym : MachineSym Q, sym ∈ machineSymList qs := fun sym ↦ by
      cases sym with
      | state q =>
          rw [machineSymList_def]; exact List.mem_append_left _ (List.mem_map_of_mem (hqs q))
      | symA => simp [machineSymList_def]
      | symB => simp [machineSymList_def]
      | haltSym x => cases x <;> simp [machineSymList_def]
    intro x; rw [machineDoubleSymList_def]
    rcases x with sym | sym
    · exact List.mem_append_left _ (List.mem_map_of_mem (hmem_sym sym))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hmem_sym sym))
  rw [TwoCounterMachine.machineResidueExpr_def, FreePreKA.mk_mul, FreePreKA.mk_mul,
    FreePreKA.mk_star, mk_allTraceExpr_of_mem hsyms, mk_machineTransitionExpr M hqs]

private theorem nextTracesIter_eq_empty_of_reflTransGen_halt {Q : Type u} [Fintype Q]
    (M : TwoCounterMachine Q) {s : TraceMonoid (machineCommSet Q)}
    (hreach : Relation.ReflTransGen (Relates M.transitionRel) s (haltTrace true)) :
    ∃ n : ℕ, nextTracesIter M.transitionRel (n + 1) {s} = ∅ ∧
      ∀ t ∈ nextTracesLt M.transitionRel (n + 1) {s},
        t ∈ langHom (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true)) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
      refine ⟨0, ?_, ?_⟩
      · ext t
        simp only [nextTracesIter_succ, nextTracesIter_zero, mem_nextTraces,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro a rfl; exact M.not_relates_haltTrace true t
      · intro t ht
        rw [nextTracesLt_succ, nextTracesLt_zero, Set.union_empty, Set.mem_singleton_iff] at ht
        rw [ht, map_add, RegMonoidLang.mem_add]
        exact Or.inr ((mem_langHom_of_machine (.haltSym true)).mpr (haltTrace_def true))
  | @head a b hab _ ih =>
      obtain ⟨n, hempty, hlt⟩ := ih
      have hnext : nextTraces M.transitionRel {a} = {b} := by
        ext t; simp only [mem_nextTraces, Set.mem_singleton_iff]
        exact ⟨fun ⟨a', ha', hrel⟩ ↦ M.transitionRel_deterministic hrel (ha' ▸ hab),
          fun h ↦ ⟨a, rfl, h ▸ hab⟩⟩
      refine ⟨n + 1, ?_, ?_⟩
      · rw [nextTracesIter_succ_left, hnext]; exact hempty
      · intro t ht
        rw [nextTracesLt_succ, hnext] at ht
        rcases ht with rfl | ht'
        · rw [map_add, RegMonoidLang.mem_add]
          exact Or.inl (ofS_le_iff_mem_langHom.mp (by
            simpa using (projLeftT.mono (relates_iff.mp hab)).trans
              M.transitionRel_projLeft_le_runningConfigs))
        · exact hlt t ht'

namespace TwoCounterMachine

/-- **Explicit computable completeness (`thm:completeness`, `main.tex:813–819, 1675–1689`)**:
for any control-state listing `qs` covering `Q`, `FreePreKA.mk (machineResidueExpr qs M)` is a
uniform pre-KA residue valid for every halting configuration `s ≤ allConfigs Q`. -/
theorem completeness_halt_expr {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q)] [DecidableEq (machineCommSet Q)]
    (M : TwoCounterMachine Q) (qs : List Q) (hqs : ∀ q : Q, q ∈ qs)
    {s : TraceMonoid (machineCommSet Q)} (hs : FreePreKA.ofS s ≤ allConfigs Q)
    (hreach : Relation.ReflTransGen (Relates M.transitionRel) s (haltTrace true)) :
    inrT (FreePreKA.ofS s) * (M.transitionRel)∗ ≤
      diagT (allTrace (machineCommSet Q)) *
          inrT (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true)) +
        diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
          FreePreKA.mk (machineResidueExpr qs M) := by
  classical
  have hfinSym : Finite (MachineSym Q) := Finite.of_equiv _ (machineSymEquiv Q).symm
  let _ : Fintype (machineCommSet Q).double.carrier :=
    Fintype.ofFinite (MachineSym Q ⊕ MachineSym Q)
  obtain ⟨A, heA, hbound⟩ := exists_finiteAutomaton_le_antimirovBound
    (machineTransitionExpr qs M) (properStarExpr_machineTransitionExpr qs M)
  rw [mk_machineTransitionExpr M hqs] at heA
  have hrep : RepresentableRel (allConfigs Q) M.transitionRel := M.transitionRel_representable
  have hstep : ∀ (Λ : Finset (TraceMonoid (machineCommSet Q)))
      (hfin : (nextTraces M.transitionRel (Λ : Set (TraceMonoid (machineCommSet Q)))).Finite),
      finsetSumOfS Λ ≤ allConfigs Q →
        inrT (finsetSumOfS Λ) * M.transitionRel ≤
          diagT (finsetSumOfS Λ) * inrT (finsetSumOfS hfin.toFinset) +
            diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
              (allTrace (machineCommSet Q).double *
                FreePreKA.mk (antimirovBound (machineTransitionExpr qs M))) :=
    fun Λ hfin hΛ ↦ representable_step_of_finiteAutomaton
      M.transitionRel_projLeft_le allConfigs_isPrefixFree
      M.transitionRel_hasBoundedOutput A heA hbound Λ hfin hΛ
  have hstar := representable_star_finite_with_bound M.transitionRel_projLeft_le
    M.transitionRel_projRight_le (fun Λ ↦ M.transitionRel_hasBoundedOutput.finite_nextTraces
      Λ.finite_toSet) hstep
  obtain ⟨n, hempty, hlt⟩ := nextTracesIter_eq_empty_of_reflTransGen_halt M hreach
  let Λ₀ : Finset (TraceMonoid (machineCommSet Q)) := {s}
  have hfinLt :
      (nextTracesLt M.transitionRel (n + 1) (Λ₀ : Set (TraceMonoid (machineCommSet Q)))).Finite :=
    hrep.finite_nextTracesLt (n + 1) Λ₀.finite_toSet
  have hΛ₀_le : finsetSumOfS Λ₀ ≤ allConfigs Q := by simpa [Λ₀] using hs
  have hΛ₀_empty : nextTracesIter M.transitionRel (n + 1)
      (Λ₀ : Set (TraceMonoid (machineCommSet Q))) = ∅ := by simpa [Λ₀] using hempty
  have hbound_s := hstar (n + 1) Λ₀ hfinLt hΛ₀_le hΛ₀_empty
  have hlt_le : finsetSumOfS hfinLt.toFinset ≤
      runningConfigs Q + FreePreKA.of (MachineSym.haltSym true) :=
    finsetSumOfS_le_iff.mpr fun t ht ↦ ofS_le_iff_mem_langHom.mpr
      (hlt t (by simpa [Λ₀] using (Set.Finite.mem_toFinset hfinLt).mp ht))
  calc
    inrT (FreePreKA.ofS s) * (M.transitionRel)∗
      = inrT (finsetSumOfS Λ₀) * (M.transitionRel)∗ := by simp [Λ₀]
    _ ≤ diagT (allTrace (machineCommSet Q)) * inrT (finsetSumOfS hfinLt.toFinset) +
          diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
            (allTrace (machineCommSet Q).double *
              FreePreKA.mk (antimirovBound (machineTransitionExpr qs M)) *
              (M.transitionRel)∗) := hbound_s
    _ ≤ diagT (allTrace (machineCommSet Q)) *
            inrT (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true)) +
          diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
            FreePreKA.mk (machineResidueExpr qs M) := by
          rw [mk_machineResidueExpr M hqs]
          exact add_le_add (mul_right_mono (inrT.mono hlt_le)) le_rfl

/-- **Completeness (`thm:completeness`, `main.tex:813–819, 1675–1689`)**: for every two-counter
machine `M`, there exists a uniform residue `ρ : FreePreKA (machineCommSet Q).double` validating
the pre-KA inequality for all configurations `s ≤ allConfigs Q` halting with `true`. -/
theorem completeness_halt_of_fintype {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q)] [DecidableEq (machineCommSet Q)]
    (M : TwoCounterMachine Q) :
    ∃ ρ : FreePreKA (machineCommSet Q).double,
      ∀ {s : TraceMonoid (machineCommSet Q)},
        FreePreKA.ofS s ≤ allConfigs Q →
        Relation.ReflTransGen (Relates M.transitionRel) s (haltTrace true) →
          inrT (FreePreKA.ofS s) * (M.transitionRel)∗ ≤
            diagT (allTrace (machineCommSet Q)) *
                inrT (runningConfigs Q + FreePreKA.of (MachineSym.haltSym true)) +
              diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) * ρ := by
  classical
  exact ⟨FreePreKA.mk (machineResidueExpr (Finset.univ : Finset Q).toList M),
    fun hs hreach ↦ completeness_halt_expr M (Finset.univ : Finset Q).toList
      (fun q ↦ Finset.mem_toList.mpr (Finset.mem_univ q)) hs hreach⟩

end TwoCounterMachine

end Completeness

/-! ### Erratum Witness: Omitted `_r` Subscript in `thm:completeness` -/

section ErratumDiag

/-- **Erratum witness (omitted `_r` subscript in `thm:completeness`, `main.tex:818, 1684`)**:
interpreting the initial configuration `s` diagonally (`diagT (ofS s)`) fails completeness even
for a 1-step halting machine on `Unit`. -/
theorem completeness_diag_counterexample :
    let M : TwoCounterMachine Unit := { init := (), instr := fun _ ↦ .halt true }
    let s : TraceMonoid (machineCommSet Unit) := configTrace 0 0 ()
    FreePreKA.ofS s ≤ allConfigs Unit ∧
      Relation.ReflTransGen (Relates M.transitionRel) s (haltTrace true) ∧
      ∀ ρ : FreePreKA (machineCommSet Unit).double,
        ¬ (diagT (FreePreKA.ofS s) * (M.transitionRel)∗ ≤
          diagT (@allTrace (machineCommSet Unit) machineCommSetUnitFintype) *
              inrT (runningConfigs Unit +
                FreePreKA.of (X := machineCommSet Unit) (MachineSym.haltSym true)) +
            diagT (@allTrace (machineCommSet Unit) machineCommSetUnitFintype) *
              @neqTerm (machineCommSet Unit) machineCommSetUnitFintype machineCommSetUnitDecEq *
              ρ) := by
  let _ := machineCommSetUnitFintype
  let _ := machineCommSetUnitDecEq
  dsimp only
  refine ⟨ofS_configTrace_le_allConfigs 0 0 (), Relation.ReflTransGen.single ?_, fun ρ hle ↦ ?_⟩
  · exact (TwoCounterMachine.transitionRel_step_iff _ _ _).mpr
      ⟨(), 0, 0, rfl, by simp [TwoCounterMachine.evalInstrFun_halt], fun _ _ ↦ ⟨rfl, rfl⟩⟩
  · have hdiag_le : FreePreKA.ofS (diagS (configTrace 0 0 ())) ≤
        diagT (allTrace (machineCommSet Unit)) *
            inrT (runningConfigs Unit +
              FreePreKA.of (X := machineCommSet Unit) (MachineSym.haltSym true)) +
          diagT (allTrace (machineCommSet Unit)) * neqTerm (machineCommSet Unit) * ρ := by
      calc
        FreePreKA.ofS (diagS (configTrace 0 0 ()))
          = diagT (FreePreKA.ofS (configTrace 0 0 ())) * 1 := by rw [diagT_ofS, mul_one]
        _ ≤ diagT (FreePreKA.ofS (configTrace 0 0 ())) * _ := mul_right_mono (one_le_preKstar _)
        _ ≤ _ := hle
    have hmem := ofS_le_iff_mem_langHom.mp hdiag_le
    rw [map_add (langHom (X := (machineCommSet Unit).double))] at hmem
    rcases RegMonoidLang.mem_add.mp hmem with hgood | hmismatch
    · rw [map_mul, langHom_diagT, langHom_inrT, RegMonoidLang.mem_mul] at hgood
      obtain ⟨d, hd, r, hr, hdr⟩ := hgood
      change d ∈ ((diagL (langHom (allTrace (machineCommSet Unit))) :
        RegLang (machineCommSet Unit).double) : Set _) at hd
      change r ∈ ((inrL (langHom (runningConfigs Unit +
        FreePreKA.of (X := machineCommSet Unit) (MachineSym.haltSym true))) :
        RegLang (machineCommSet Unit).double) : Set _) at hr
      rw [coe_diagL] at hd; rw [coe_inrL] at hr
      obtain ⟨w, _, rfl⟩ := hd; obtain ⟨v, hv, rfl⟩ := hr
      have hl := congrArg projLeftS hdr; have hr' := congrArg projRightS hdr
      simp only [map_mul, projLeftS_diagS, projLeftS_inrS, mul_one, projRightS_diagS,
        projRightS_inrS] at hl hr'
      have hlen : TraceMonoid.wordLength v = 0 := by
        have hwl := congrArg TraceMonoid.wordLength (hr'.trans hl.symm)
        rw [TraceMonoid.wordLength_mul] at hwl; omega
      have hv1 : v = 1 := TraceMonoid.wordLength_eq_zero_iff.mp hlen
      rw [hv1] at hv
      have hsum : nullHom (∑ q : Unit,
          FreePreKA.of (X := machineCommSet Unit) (MachineSym.state q)) = false := by
        rw [preKleeneHom_map_finset_sum]
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        exact nullHom_of (X := machineCommSet Unit) (MachineSym.state ())
      let hs1 : (machineCommSet Unit).carrier := MachineSym.haltSym true
      have hnull : nullHom (runningConfigs Unit +
          FreePreKA.of (X := machineCommSet Unit) hs1) = false := by
        rw [nullHom_add_eq_or, runningConfigs_def, nullHom_mul_eq_and, nullHom_mul_eq_and,
          hsum, Bool.and_false, nullHom_of, Bool.false_or]
      exact not_mem_one_langHom_of_nullHom_false hnull hv
    · exact not_mem_mismatch_of_isTracePrefix (machineCommSet_isDiscrete Unit)
        (isTracePrefix_iff.mpr ⟨1, by rw [mul_one, projLeftS_diagS, projRightS_diagS]⟩)
        ρ hmismatch

end ErratumDiag

open Encodable
open scoped Computability Papers.arxiv_2411_15979

/-! ### Computable `ℕ`-Indexed Completeness Terms and Code Preservation -/

section ComputableCompleteness

/-- Lift double machine alphabet symbols from `Fin (k + 1)` to `ℕ`. -/
@[expose] def liftMachineDouble {k : ℕ} :
    (machineCommSet (Fin (k + 1))).double.carrier → (machineCommSet ℕ).double.carrier :=
  Sum.map (MachineSym.map Fin.val) (MachineSym.map Fin.val)

private abbrev mInl {Q : Type*} (s : MachineSym Q) : (machineCommSet Q).double.carrier :=
  (Sum.inl (s : (machineCommSet Q).carrier) : (machineCommSet Q).double.carrier)

private abbrev mInr {Q : Type*} (s : MachineSym Q) : (machineCommSet Q).double.carrier :=
  (Sum.inr (s : (machineCommSet Q).carrier) : (machineCommSet Q).double.carrier)

/-- Computable transition regular expression built from an instruction list over `ℕ`. -/
def transitionExprOfInstrs (instrs : List (TwoCounterInstr ℕ)) :
    RegularExpression (machineCommSet ℕ).double.carrier :=
  sumRegExpr ((List.range instrs.length).map fun i ↦
    match instrs[i]? with
    | some instr =>
        encodeInstrExpr instr *
          RegularExpression.char (α := (machineCommSet ℕ).double.carrier) (Sum.inl (.state i))
    | none => 0)

/-- Definitional unfolding lemma for `transitionExprOfInstrs`. -/
theorem transitionExprOfInstrs_def (instrs : List (TwoCounterInstr ℕ)) :
    transitionExprOfInstrs instrs =
      sumRegExpr ((List.range instrs.length).map fun i ↦
        match instrs[i]? with
        | some instr =>
            encodeInstrExpr instr *
              RegularExpression.char (α := (machineCommSet ℕ).double.carrier)
                (Sum.inl (.state i))
        | none => 0) := by rfl

/-- Computable residue regular expression over `(machineCommSet ℕ).double` for `(k, instrs)`. -/
def residueExprNat (k : ℕ) (instrs : List (TwoCounterInstr ℕ)) :
    RegularExpression (machineCommSet ℕ).double.carrier :=
  let tr := transitionExprOfInstrs instrs
  allTraceExpr (machineDoubleSymList (List.range (k + 1))) * antimirovBound tr * tr.star

/-- Definitional unfolding lemma for `residueExprNat`. -/
theorem residueExprNat_def (k : ℕ) (instrs : List (TwoCounterInstr ℕ)) :
    residueExprNat k instrs =
      allTraceExpr (machineDoubleSymList (List.range (k + 1))) *
        antimirovBound (transitionExprOfInstrs instrs) *
        (transitionExprOfInstrs instrs).star := by
  rfl

theorem primrec_machineSymState : Primrec (MachineSym.state : ℕ → MachineSym ℕ) :=
  ((Primrec.of_equiv_symm (β := MachineSym ℕ)).comp
    (Primrec.sumInl : Primrec fun q : ℕ ↦ (Sum.inl q : ℕ ⊕ Unit ⊕ Unit ⊕ Bool))).of_eq fun _ ↦ rfl

theorem primrec_encodeInstrExprNat : Primrec (encodeInstrExpr (Q := ℕ)) := by
  let R := RegularExpression (machineCommSet ℕ).double.carrier
  have hStateInr : Primrec fun q : ℕ ↦ (RegularExpression.char (Sum.inr (.state q)) : R) :=
    primrec_regExpr_char.comp (Primrec.sumInr.comp primrec_machineSymState)
  have hInc : Primrec fun p : CounterId × ℕ ↦ encodeInstrExpr (.inc p.1 p.2) := by
    let c1 : R :=
      RegularExpression.char (mInr .symA) * (diagExpr (X := machineCommSet ℕ) .symA).star *
        (diagExpr (X := machineCommSet ℕ) .symB).star
    let c2 : R := (diagExpr (X := machineCommSet ℕ) .symA).star *
      RegularExpression.char (mInr .symB) * (diagExpr (X := machineCommSet ℕ) .symB).star
    refine (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const CounterId.one))
      (primrec₂_regExpr_comp.comp (Primrec.const c1) (hStateInr.comp Primrec.snd))
      (primrec₂_regExpr_comp.comp (Primrec.const c2) (hStateInr.comp Primrec.snd))).of_eq
      fun ⟨r, q⟩ ↦ by cases r <;> simp [c1, c2, encodeInstrExpr_inc_one, encodeInstrExpr_inc_two]
  have hJzdec : Primrec fun p : CounterId × ℕ × ℕ ↦ encodeInstrExpr (.jzdec p.1 p.2.1 p.2.2) := by
    have hq1 : Primrec fun p : CounterId × ℕ × ℕ ↦
        (RegularExpression.char (Sum.inr (.state p.2.1)) : R) :=
      hStateInr.comp (Primrec.fst.comp Primrec.snd)
    have hq2 : Primrec fun p : CounterId × ℕ × ℕ ↦
        (RegularExpression.char (Sum.inr (.state p.2.2)) : R) :=
      hStateInr.comp (Primrec.snd.comp Primrec.snd)
    let c1a : R := (diagExpr (X := machineCommSet ℕ) .symB).star
    let c1b : R :=
      RegularExpression.char (mInl .symA) * (diagExpr (X := machineCommSet ℕ) .symA).star *
        (diagExpr (X := machineCommSet ℕ) .symB).star
    let c2a : R := (diagExpr (X := machineCommSet ℕ) .symA).star
    let c2b : R := (diagExpr (X := machineCommSet ℕ) .symA).star *
      RegularExpression.char (mInl .symB) * (diagExpr (X := machineCommSet ℕ) .symB).star
    have hb1 := primrec₂_regExpr_plus.comp
      (primrec₂_regExpr_comp.comp (Primrec.const c1a) hq1)
      (primrec₂_regExpr_comp.comp (Primrec.const c1b) hq2)
    have hb2 := primrec₂_regExpr_plus.comp
      (primrec₂_regExpr_comp.comp (Primrec.const c2a) hq1)
      (primrec₂_regExpr_comp.comp (Primrec.const c2b) hq2)
    refine (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const CounterId.one))
      hb1 hb2).of_eq fun ⟨r, q₁, q₂⟩ ↦ by
        cases r <;> simp [c1a, c1b, c2a, c2b, encodeInstrExpr_jzdec_one, encodeInstrExpr_jzdec_two]
  have hHalt : Primrec fun x : Bool ↦ encodeInstrExpr (Q := ℕ) (.halt x) := by
    let ct : R := RegularExpression.char (Sum.inr (.haltSym true))
    let cf : R := RegularExpression.char (Sum.inr (.haltSym false))
    exact (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const true))
      (Primrec.const ct) (Primrec.const cf)).of_eq fun x ↦ by
        cases x <;> simp [ct, cf, encodeInstrExpr_halt]
  have hrhs : Primrec fun v : (CounterId × ℕ × ℕ) ⊕ Bool ↦
      Sum.casesOn (motive := fun _ ↦ R) v
        (fun p ↦ encodeInstrExpr (.jzdec p.1 p.2.1 p.2.2))
        (fun x ↦ encodeInstrExpr (Q := ℕ) (.halt x)) :=
    Primrec.sumCasesOn Primrec.id
      (Primrec₂.mk <| hJzdec.comp Primrec.snd) (Primrec₂.mk <| hHalt.comp Primrec.snd)
  have hInc2 : Primrec₂ fun (_ : TwoCounterInstr ℕ) (p : CounterId × ℕ) ↦
      encodeInstrExpr (.inc p.1 p.2) := Primrec₂.mk <| hInc.comp Primrec.snd
  have hrhs2 : Primrec₂ fun (_ : TwoCounterInstr ℕ) (v : (CounterId × ℕ × ℕ) ⊕ Bool) ↦
      Sum.casesOn (motive := fun _ ↦ R) v
        (fun p ↦ encodeInstrExpr (.jzdec p.1 p.2.1 p.2.2))
        (fun x ↦ encodeInstrExpr (Q := ℕ) (.halt x)) :=
    Primrec₂.mk <| hrhs.comp Primrec.snd
  exact (Primrec.sumCasesOn (Primrec.of_equiv (β := TwoCounterInstr ℕ)) hInc2 hrhs2).of_eq
    fun i ↦ by cases i <;> rfl

theorem primrec_transitionExprOfInstrs : Primrec transitionExprOfInstrs := by
  let R := RegularExpression (machineCommSet ℕ).double.carrier
  have hsome : Primrec₂ fun (p : List (TwoCounterInstr ℕ) × ℕ) (instr : TwoCounterInstr ℕ) ↦
      (encodeInstrExpr instr *
        RegularExpression.char (α := (machineCommSet ℕ).double.carrier)
          (Sum.inl (.state p.2)) : R) :=
    Primrec₂.mk <| primrec₂_regExpr_comp.comp (primrec_encodeInstrExprNat.comp Primrec.snd)
      (primrec_regExpr_char.comp
        (Primrec.sumInl.comp (primrec_machineSymState.comp (Primrec.snd.comp Primrec.fst))))
  have hstep : Primrec₂ fun (instrs : List (TwoCounterInstr ℕ)) (i : ℕ) ↦
      match instrs[i]? with
      | some instr => encodeInstrExpr instr *
          RegularExpression.char (α := (machineCommSet ℕ).double.carrier) (Sum.inl (.state i))
      | none => (0 : R) :=
    Primrec₂.mk <|
      (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.const (0 : R)) hsome).of_eq fun ⟨instrs, i⟩ ↦ by cases instrs[i]? <;> rfl
  exact primrec_sumRegExpr.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) hstep)

theorem primrec_machineSymListNat : Primrec (machineSymList (Q := ℕ)) :=
  (Primrec.list_append.comp
    (Primrec.list_map Primrec.id
      (Primrec₂.mk <| (primrec_machineSymState.comp Primrec.snd :
        Primrec fun p : List ℕ × ℕ ↦ MachineSym.state p.2)))
    (Primrec.const ([MachineSym.symA, MachineSym.symB,
      MachineSym.haltSym false, MachineSym.haltSym true] : List (MachineSym ℕ)))).of_eq
    fun qs ↦ (machineSymList_def qs).symm

theorem primrec_machineDoubleSymListNat : Primrec (machineDoubleSymList (Q := ℕ)) :=
  (Primrec.list_append.comp
    (Primrec.list_map primrec_machineSymListNat
      (Primrec₂.mk <| (Primrec.sumInl.comp Primrec.snd :
        Primrec fun p : List ℕ × MachineSym ℕ ↦ (Sum.inl p.2 : (machineCommSet ℕ).double.carrier))))
    (Primrec.list_map primrec_machineSymListNat
      (Primrec₂.mk <| (Primrec.sumInr.comp Primrec.snd :
        Primrec fun p : List ℕ × MachineSym ℕ ↦
          (Sum.inr p.2 : (machineCommSet ℕ).double.carrier))))).of_eq
    fun qs ↦ (machineDoubleSymList_def qs).symm

theorem primrec₂_residueExprNat : Primrec₂ residueExprNat := by
  refine Primrec₂.mk ?_
  have hqs : Primrec fun p : ℕ × List (TwoCounterInstr ℕ) ↦ List.range (p.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)
  have hchar : Primrec₂ fun (_ : ℕ × List (TwoCounterInstr ℕ))
      (x : (machineCommSet ℕ).double.carrier) ↦ RegularExpression.char x :=
    Primrec₂.mk <| primrec_regExpr_char.comp Primrec.snd
  have hall : Primrec fun p : ℕ × List (TwoCounterInstr ℕ) ↦
      allTraceExpr (machineDoubleSymList (List.range (p.1 + 1))) :=
    (primrec_regExpr_star.comp (primrec_sumRegExpr.comp
      (Primrec.list_map (primrec_machineDoubleSymListNat.comp hqs) hchar))).of_eq
      fun p ↦ (allTraceExpr_def _).symm
  have htr : Primrec fun p : ℕ × List (TwoCounterInstr ℕ) ↦ transitionExprOfInstrs p.2 :=
    primrec_transitionExprOfInstrs.comp Primrec.snd
  exact primrec₂_regExpr_comp.comp
    (primrec₂_regExpr_comp.comp hall (primrec_antimirovBound.comp htr))
    (primrec_regExpr_star.comp htr)

theorem list_map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

theorem diagExpr_map {X Y : CommSet} (f : X.carrier → Y.carrier) (s : X.carrier) :
    (diagExpr (X := X) s).map (Sum.map f f) = diagExpr (X := Y) (f s) := by
  rw [diagExpr_def, diagExpr_def]; rfl

theorem encodeInstrExpr_map {Q Q' : Type*} (f : Q → Q') (i : TwoCounterInstr Q) :
    encodeInstrExpr (i.map f) =
      (encodeInstrExpr i).map (Sum.map (MachineSym.map f) (MachineSym.map f)) := by
  let R' := RegularExpression (machineCommSet Q').double.carrier
  have hA : (diagExpr (X := machineCommSet Q') .symA : R') =
      (diagExpr (X := machineCommSet Q) .symA).map
        (Sum.map (MachineSym.map f) (MachineSym.map f)) :=
    (diagExpr_map (X := machineCommSet Q) (Y := machineCommSet Q') (MachineSym.map f) .symA).symm
  have hB : (diagExpr (X := machineCommSet Q') .symB : R') =
      (diagExpr (X := machineCommSet Q) .symB).map
        (Sum.map (MachineSym.map f) (MachineSym.map f)) :=
    (diagExpr_map (X := machineCommSet Q) (Y := machineCommSet Q') (MachineSym.map f) .symB).symm
  cases i with
  | inc r q =>
      cases r
      · rw [TwoCounterInstr.map_inc, encodeInstrExpr_inc_one, encodeInstrExpr_inc_one]
        exact congrArg₂ (fun a b : R' ↦
          RegularExpression.char (mInr .symA) * a.star * b.star *
            RegularExpression.char (mInr (.state (f q)))) hA hB
      · rw [TwoCounterInstr.map_inc, encodeInstrExpr_inc_two, encodeInstrExpr_inc_two]
        exact congrArg₂ (fun a b : R' ↦
          a.star * RegularExpression.char (mInr .symB) * b.star *
            RegularExpression.char (mInr (.state (f q)))) hA hB
  | jzdec r q₁ q₂ =>
      cases r
      · rw [TwoCounterInstr.map_jzdec, encodeInstrExpr_jzdec_one, encodeInstrExpr_jzdec_one]
        exact congrArg₂ (fun a b : R' ↦
          b.star * RegularExpression.char (mInr (.state (f q₁))) +
            RegularExpression.char (mInl .symA) * a.star * b.star *
              RegularExpression.char (mInr (.state (f q₂)))) hA hB
      · rw [TwoCounterInstr.map_jzdec, encodeInstrExpr_jzdec_two, encodeInstrExpr_jzdec_two]
        exact congrArg₂ (fun a b : R' ↦
          a.star * RegularExpression.char (mInr (.state (f q₁))) +
            a.star * RegularExpression.char (mInl .symB) * b.star *
              RegularExpression.char (mInr (.state (f q₂)))) hA hB
  | halt x =>
      rw [TwoCounterInstr.map_halt, encodeInstrExpr_halt, encodeInstrExpr_halt]; rfl

theorem transitionExprOfInstrs_rawTuple (M : FinTwoCounterMachine) :
    transitionExprOfInstrs M.rawTuple.2.2 =
      (machineTransitionExpr (List.finRange (M.numStates + 1)) M.machine).map
        liftMachineDouble := by
  rw [transitionExprOfInstrs_def, machineTransitionExpr_def, ← sumRegExpr_map]
  congr 1
  have hlen : M.rawTuple.2.2.length = M.numStates + 1 := by
    rw [FinTwoCounterMachine.rawTuple_def]; exact List.length_ofFn
  rw [hlen, ← list_map_val_finRange, List.map_map, List.map_map]
  refine List.map_congr_left fun q _ ↦ ?_
  have hlist : M.rawTuple.2.2 =
      List.ofFn fun i : Fin (M.numStates + 1) ↦ (M.machine.instr i).map Fin.val :=
    congrArg (fun p ↦ p.2.2) (FinTwoCounterMachine.rawTuple_def M)
  have hget : M.rawTuple.2.2[q.1]? = some ((M.machine.instr q).map Fin.val) := by
    rw [hlist, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact q.2), List.getElem_ofFn]
  simp only [Function.comp_apply, hget, encodeInstrExpr_map, regExpr_map_mul]
  rfl

theorem machineSymList_map {Q Q' : Type*} (f : Q → Q') (qs : List Q) :
    machineSymList (qs.map f) = (machineSymList qs).map (MachineSym.map f) := by
  simp [machineSymList_def, List.map_append, List.map_map]

theorem machineDoubleSymList_map {Q Q' : Type*} (f : Q → Q') (qs : List Q) :
    machineDoubleSymList (qs.map f) =
      (machineDoubleSymList qs).map (Sum.map (MachineSym.map f) (MachineSym.map f)) := by
  rw [machineDoubleSymList_def, machineDoubleSymList_def, machineSymList_map]
  change ((machineSymList qs).map (MachineSym.map f)).map Sum.inl ++
      ((machineSymList qs).map (MachineSym.map f)).map Sum.inr =
    ((machineSymList qs).map Sum.inl ++ (machineSymList qs).map Sum.inr).map
      (Sum.map (MachineSym.map f) (MachineSym.map f))
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  rfl

theorem residueExprNat_eq_map (M : FinTwoCounterMachine) :
    residueExprNat M.rawTuple.1 M.rawTuple.2.2 =
      (TwoCounterMachine.machineResidueExpr (List.finRange (M.numStates + 1)) M.machine).map
        liftMachineDouble := by
  have hk : M.rawTuple.1 = M.numStates := by rw [FinTwoCounterMachine.rawTuple_def]
  rw [residueExprNat_def, TwoCounterMachine.machineResidueExpr_def, hk,
    transitionExprOfInstrs_rawTuple, regExpr_map_mul, regExpr_map_mul, regExpr_map_star,
    antimirovBound_map]
  congr 2
  rw [allTraceExpr_def, allTraceExpr_def, regExpr_map_star, ← sumRegExpr_map,
    ← list_map_val_finRange, machineDoubleSymList_map]
  congr 2
  change List.map RegularExpression.char
      (List.map liftMachineDouble (machineDoubleSymList (List.finRange (M.numStates + 1)))) =
    List.map (RegularExpression.map liftMachineDouble)
      (List.map RegularExpression.char (machineDoubleSymList (List.finRange (M.numStates + 1))))
  rw [List.map_map, List.map_map]
  rfl

private def RegTok.map {α β : Type*} (f : α → β) : RegTok α → RegTok β
  | .zero => .zero
  | .epsilon => .epsilon
  | .char a => .char (f a)
  | .plus => .plus
  | .comp => .comp
  | .star => .star

private theorem toRPN_add {α : Type*} (p q : RegularExpression α) :
    RegTok.toRPN (p + q) = RegTok.toRPN p ++ RegTok.toRPN q ++ [.plus] := rfl

private theorem toRPN_mul {α : Type*} (p q : RegularExpression α) :
    RegTok.toRPN (p * q) = RegTok.toRPN p ++ RegTok.toRPN q ++ [.comp] := rfl

private theorem toRPN_star {α : Type*} (p : RegularExpression α) :
    RegTok.toRPN p.star = RegTok.toRPN p ++ [.star] := rfl

private theorem toRPN_regExpr_map {α β : Type*} (f : α → β) (r : RegularExpression α) :
    RegTok.toRPN (r.map f) = (RegTok.toRPN r).map (RegTok.map f) := by
  induction r with
  | zero | epsilon | char _ => rfl
  | plus p q ihp ihq =>
      rw [RegularExpression.plus_def, regExpr_map_add, toRPN_add (p.map f) (q.map f),
        toRPN_add p q, List.map_append, List.map_append, List.map_singleton, ihp, ihq]; rfl
  | comp p q ihp ihq =>
      rw [RegularExpression.comp_def, regExpr_map_mul, toRPN_mul (p.map f) (q.map f),
        toRPN_mul p q, List.map_append, List.map_append, List.map_singleton, ihp, ihq]; rfl
  | star p ihp =>
      rw [regExpr_map_star, toRPN_star (p.map f), toRPN_star p, List.map_append,
        List.map_singleton, ihp]; rfl

private theorem encode_regTokMap {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : ∀ a, Encodable.encode (f a) = Encodable.encode a) (t : RegTok α) :
    Encodable.encode (RegTok.map f t) = Encodable.encode t := by
  cases t with
  | zero | epsilon | plus | comp | star => rfl
  | char a =>
      have hL : Encodable.encode (RegTok.map f (.char a)) =
          Encodable.encode (.inr (.inr (.inl (f a))) : Unit ⊕ Unit ⊕ β ⊕ Unit ⊕ Unit ⊕ Unit) :=
        Encodable.encode_ofEquiv (regTokEquiv β) (.char (f a))
      have hR : Encodable.encode (.char a : RegTok α) =
          Encodable.encode (.inr (.inr (.inl a)) : Unit ⊕ Unit ⊕ α ⊕ Unit ⊕ Unit ⊕ Unit) :=
        Encodable.encode_ofEquiv (regTokEquiv α) (.char a)
      rw [hL, hR]; simp only [Encodable.encode_inr, Encodable.encode_inl, hf]

private theorem encode_list_map {α β : Type*} [Encodable α] [Encodable β]
    {f : α → β} (hf : ∀ a, Encodable.encode (f a) = Encodable.encode a) (l : List α) :
    Encodable.encode (l.map f) = Encodable.encode l := by
  induction l with
  | nil => rw [List.map_nil, Encodable.encode_list_nil, Encodable.encode_list_nil]
  | cons a l ih =>
      rw [List.map_cons, Encodable.encode_list_cons, Encodable.encode_list_cons, hf, ih]

private theorem encode_regExpr_map {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : ∀ a, Encodable.encode (f a) = Encodable.encode a)
    (r : RegularExpression α) :
    Encodable.encode (r.map f) = Encodable.encode r := by
  have hL : Encodable.encode (r.map f) = Encodable.encode (RegTok.toRPN (r.map f)) :=
    (Encodable.encode_ofEquiv (regExprEquivRPN β) (r.map f)).trans
      (Encodable.Subtype.encode_eq (regExprEquivRPN β (r.map f)))
  have hR : Encodable.encode r = Encodable.encode (RegTok.toRPN r) :=
    (Encodable.encode_ofEquiv (regExprEquivRPN α) r).trans
      (Encodable.Subtype.encode_eq (regExprEquivRPN α r))
  rw [hL, hR, toRPN_regExpr_map]
  exact encode_list_map (encode_regTokMap hf) (RegTok.toRPN r)

private theorem encode_fin_eq_val {n : ℕ} (q : Fin n) :
    Encodable.encode q = q.val :=
  (Encodable.encode_ofEquiv Fin.equivSubtype q).trans
    ((Encodable.Subtype.encode_eq (Fin.equivSubtype q)).trans
      (Encodable.encode_nat q.val))

private theorem encode_machineSym_map_val {k : ℕ} (s : MachineSym (Fin (k + 1))) :
    Encodable.encode (s.map Fin.val) = Encodable.encode s := by
  cases s with
  | state q =>
      rw [MachineSym.map_state]
      have hL : Encodable.encode (MachineSym.state q.val) = 2 * q.val := rfl
      have hR : Encodable.encode (MachineSym.state q) = 2 * Encodable.encode q := rfl
      rw [hL, hR, encode_fin_eq_val]
  | symA | symB | haltSym _ => rfl

private theorem encode_liftMachineDouble {k : ℕ}
    (x : (machineCommSet (Fin (k + 1))).double.carrier) :
    Encodable.encode (liftMachineDouble x) = Encodable.encode x := by
  cases x with
  | inl s =>
      exact (Encodable.encode_inl (α := MachineSym ℕ) (β := MachineSym ℕ) (s.map Fin.val)).trans
        ((congrArg (2 * ·) (encode_machineSym_map_val s)).trans
          (Encodable.encode_inl (α := MachineSym (Fin (k + 1)))
            (β := MachineSym (Fin (k + 1))) s).symm)
  | inr s =>
      exact (Encodable.encode_inr (α := MachineSym ℕ) (β := MachineSym ℕ) (s.map Fin.val)).trans
        ((congrArg (fun n ↦ 2 * n + 1) (encode_machineSym_map_val s)).trans
          (Encodable.encode_inr (α := MachineSym (Fin (k + 1)))
            (β := MachineSym (Fin (k + 1))) s).symm)

/-- Lifting a double-alphabet regular expression from `Fin (k + 1)` to `ℕ` preserves its
`Encodable.encode` natural-number code. -/
theorem encode_regExpr_map_liftMachineDouble {k : ℕ}
    (r : RegularExpression (machineCommSet (Fin (k + 1))).double.carrier) :
    Encodable.encode (r.map liftMachineDouble) = Encodable.encode r :=
  encode_regExpr_map encode_liftMachineDouble r

end ComputableCompleteness

namespace TwoCounterMachine

/-- **Completeness (`thm:completeness`, `main.tex:813–819, 1675–1689`)**: there exist
computable (in fact primitive-recursive) syntax-tree and natural-number code functions
`rhoExpr` and `rhoCode` taking any finite two-counter machine `M : FinTwoCounterMachine` to
a uniform residue term `r` (independent of `s ≤ allConfigs`, hence also computable from
`(M, s)`) validating the pre-KA inequality for every halting configuration
`s ≤ allConfigs`. -/
theorem completeness_halt :
    ∃ (rhoExpr : FinTwoCounterMachine →
        RegularExpression (machineCommSet ℕ).double.carrier)
      (rhoCode : FinTwoCounterMachine → ℕ),
      Computable rhoExpr ∧ Computable rhoCode ∧
      ∀ (M : FinTwoCounterMachine),
        ∃ r : RegularExpression (machineCommSet (Fin (M.numStates + 1))).double.carrier,
          rhoExpr M = r.map liftMachineDouble ∧
          Encodable.decode₂
            (RegularExpression (machineCommSet (Fin (M.numStates + 1))).double.carrier)
            (rhoCode M) = some r ∧
          ∀ {s : TraceMonoid (machineCommSet (Fin (M.numStates + 1)))},
            FreePreKA.ofS s ≤ allConfigs (Fin (M.numStates + 1)) →
            Relation.ReflTransGen (Relates M.machine.transitionRel) s (haltTrace true) →
              inrT (FreePreKA.ofS s) * (M.machine.transitionRel)∗ ≤
                diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
                    inrT (runningConfigs (Fin (M.numStates + 1)) +
                      FreePreKA.of (MachineSym.haltSym true)) +
                  diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
                    neqTerm (machineCommSet (Fin (M.numStates + 1))) *
                    FreePreKA.mk r := by
  have hraw : Primrec FinTwoCounterMachine.rawTuple := primrec_finTwoCounterMachine_rawTuple
  have hrho : Primrec fun M : FinTwoCounterMachine ↦ residueExprNat M.rawTuple.1 M.rawTuple.2.2 :=
    primrec₂_residueExprNat.comp (Primrec.fst.comp hraw) (Primrec.snd.comp (Primrec.snd.comp hraw))
  refine ⟨fun M ↦ residueExprNat M.rawTuple.1 M.rawTuple.2.2,
    fun M ↦ Encodable.encode (residueExprNat M.rawTuple.1 M.rawTuple.2.2),
    hrho.to_comp, (Primrec.encode.comp hrho).to_comp, fun M ↦ ?_⟩
  refine ⟨machineResidueExpr (List.finRange (M.numStates + 1)) M.machine,
    residueExprNat_eq_map M, ?_, fun hs hreach ↦ ?_⟩
  · dsimp only
    rw [residueExprNat_eq_map M, encode_regExpr_map_liftMachineDouble, Encodable.decode₂_encode]
  · exact completeness_halt_expr M.machine (List.finRange (M.numStates + 1))
      (fun q ↦ List.mem_finRange q) hs hreach

end TwoCounterMachine

end Papers.arxiv_2411_15979
