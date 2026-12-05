module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Papers.arxiv_2411_02602.SpectralAndGap
public import Papers.arxiv_2411_02602.AvgAcceptAndHardness
public import Papers.arxiv_2411_02602.MarriottWatrous
public import Papers.arxiv_2411_02602.Theorem1BQP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Memoized-Oracle Coupling and Amplified Quantum Sampler for Theorem 1 (`BPP^A ⊆ BQP`)

This module supplies the probabilistic oracle coupling and Marriott–Watrous amplified quantum
sampler used to prove the reverse inclusion `BPP^A ⊆ BQP` of Theorem 1 of Rhodes, Slezak,
Chowdhury, and Subaşı (`arXiv:2411.02602`, Section 2, `main.tex:202-204`, `304-334`):

1. **Pure `PMF` memoized-oracle coupling** (`memOracle`, `condValidSampler`, `completeTableFrom`,
   `prob_memOracle_ge_of_admissible`): if a randomized oracle sampler answers every query of length
   `≤ T` validly with probability `≥ 1 - δ`, then executing a `T`-step probabilistic oracle Turing
   machine with the memoized sampler achieves acceptance probability within `T * δ` of its
   worst-case acceptance probability over deterministic admissible oracles.
2. **Marriott–Watrous amplified quantum sampler** (`ampRounds`, `ampThresh`, `ampAvgCircuit`,
   `sampleCount`, `sampleEstimate`, `quantumSampler`): using `strongAmplify` + `avgCircuit` and
   `S = 192 (T + 1)^3` independent Bernoulli samples (with exact integer rounding when
   `2^w < 2 (T + 1)` and denominator-`2(precDen+1)` rounding otherwise), produces a valid
   `ValidSharpBQPApprox` reply with probability `≥ 1 - 1 / (12 (T + 1))`.

## Main definitions

* `Papers.arxiv_2411_02602.ValidReq`, `Papers.arxiv_2411_02602.memOracle`,
  `Papers.arxiv_2411_02602.detWordOracle`, `Papers.arxiv_2411_02602.runFiniteOracle`
* `Papers.arxiv_2411_02602.ampRounds`, `Papers.arxiv_2411_02602.ampThresh`,
  `Papers.arxiv_2411_02602.ampAvgCircuit`, `Papers.arxiv_2411_02602.sampleCount`,
  `Papers.arxiv_2411_02602.sampleEstimate`, `Papers.arxiv_2411_02602.quantumSampler`

## Main results

* `Papers.arxiv_2411_02602.prob_memOracle_ge_of_admissible`
* `Papers.arxiv_2411_02602.quantumSampler_valid_prob_ge`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapeMachine
open Finset

/-! ### Part 1: Pure `PMF` memoized-oracle coupling -/

section MemoCoupling

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≤ 1 := by
  calc μ.toOuterMeasure E
      ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]

/-- Word-level validity predicate: `reply` is valid for `req` whenever `req` encodes a valid
approximation query `(x_q, precDen)`. Malformed requests impose no constraint. -/
def ValidReq (V : UniformVerifierFamily) (c s : ℕ → ℚ) (req reply : List Bool) : Prop :=
  ∀ q : List Bool × ℕ, encApproxQuery q = req → ValidSharpBQPApprox V c s q reply

theorem validReq_encApproxQuery {V : UniformVerifierFamily} {c s : ℕ → ℚ}
    {q : List Bool × ℕ} {reply : List Bool} :
    ValidReq V c s (encApproxQuery q) reply ↔ ValidSharpBQPApprox V c s q reply := by
  constructor
  · intro h; exact h q rfl
  · intro h q' hq'; rwa [encApproxQuery.injective hq']

/-- Every approximation query admits a valid reply whenever `s ≤ c`. -/
theorem exists_validSharpBQPApprox (V : UniformVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (q : List Bool × ℕ) :
    ∃ reply : List Bool, ValidSharpBQPApprox V c s q reply := by
  set y := countEigenvaluesGe (V.acceptOp q.1) (V.isPositive_acceptOp q.1).isSymmetric
      (c q.1.length)
  refine ⟨encRat (y : ℚ), (validSharpBQPApprox_iff V c s q (encRat (y : ℚ))).mpr ?_⟩
  refine ⟨(y : ℚ), rfl, ?_, (isAdditiveApprox_iff).mpr ?_⟩
  · simp only [Rat.den_natCast]; omega
  · refine ⟨y, (mem_sharpBQPInterval).mpr ⟨le_rfl, ?_⟩, ?_⟩
    · exact countEigenvaluesGe_anti (V.acceptOp q.1) (V.isPositive_acceptOp q.1).isSymmetric
        (le_of_lt (hgap.lt q.1.length))
    · simp only [Rat.cast_natCast, sub_self, abs_zero]
      positivity

theorem exists_validReq (V : UniformVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (req : List Bool) :
    ∃ reply : List Bool, ValidReq V c s req reply := by
  classical
  by_cases h : ∃ q : List Bool × ℕ, encApproxQuery q = req
  · obtain ⟨q, rfl⟩ := h
    obtain ⟨r, hr⟩ := exists_validSharpBQPApprox V hgap q
    exact ⟨r, validReq_encApproxQuery.mpr hr⟩
  · exact ⟨[], fun q hq => absurd ⟨q, hq⟩ h⟩

/-- Memoized stateful oracle wrapping a stateless reply sampler: repeats cached replies on
repeated queries, and samples + caches on fresh queries. -/
noncomputable def memOracle (sampler : List Bool → PMF (List Bool)) :
    Unit × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  fun q memo =>
    match memo.lookup q.2 with
    | some reply => PMF.pure (reply, memo)
    | none => (sampler q.2).map fun reply => (reply, (q.2, reply) :: memo)

theorem memOracle_of_lookup_some (sampler : List Bool → PMF (List Bool))
    {q : Unit × List Bool} {memo : List (List Bool × List Bool)} {r : List Bool}
    (h : memo.lookup q.2 = some r) :
    memOracle sampler q memo = PMF.pure (r, memo) := by
  simp [memOracle, h]

theorem memOracle_of_lookup_none (sampler : List Bool → PMF (List Bool))
    {q : Unit × List Bool} {memo : List (List Bool × List Bool)}
    (h : memo.lookup q.2 = none) :
    memOracle sampler q memo = (sampler q.2).map fun r => (r, (q.2, r) :: memo) := by
  simp [memOracle, h]

/-- Deterministic lookup-backed oracle wrapped as a stateless `StateT Unit PMF` oracle. -/
noncomputable def detWordOracle (O : Unit × List Bool → List Bool) :
    Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun q s => PMF.pure (O q, s)

theorem detWordOracle_eq (O : Unit × List Bool → List Bool) :
    detWordOracle O = fun q => StateT.pure (O q) := by
  rfl

private noncomputable def mkPMF {α : Type*} (f : α → ENNReal) (h : HasSum f 1) : PMF α :=
  ⟨f, h⟩

private theorem mkPMF_apply {α : Type*} (f : α → ENNReal) (h : HasSum f 1) (a : α) :
    mkPMF f h a = f a := rfl

/-- Condition `sampler req` on `ValidReq V c s req` (falling back to a valid witness if the valid
event has zero mass). -/
noncomputable def condValidSampler (V : UniformVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (sampler : List Bool → PMF (List Bool))
    (req : List Bool) : PMF (List Bool) := by
  classical
  let p : ENNReal := (sampler req).toOuterMeasure {r | ValidReq V c s req r}
  exact if hp : p = 0 then
    PMF.pure (Classical.choose (exists_validReq V hgap req))
  else
    mkPMF (fun r => if ValidReq V c s req r then sampler req r / p else 0) (by
      have hp_ne_top : p ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one (sampler req) _)
      have htsum : ∑' r, (if ValidReq V c s req r then sampler req r / p else 0) = 1 := by
        have hEq : (fun r => if ValidReq V c s req r then sampler req r / p else 0) =
            fun r => ({r | ValidReq V c s req r}).indicator (sampler req) r * p⁻¹ := by
          funext r; by_cases hr : ValidReq V c s req r <;> simp [hr, div_eq_mul_inv]
        rw [hEq, ENNReal.tsum_mul_right]
        have hsum_eq : ∑' r, ({r | ValidReq V c s req r}).indicator (sampler req) r = p := by
          simp [p, PMF.toOuterMeasure_apply]
        rw [hsum_eq, ← div_eq_mul_inv]
        exact ENNReal.div_self hp hp_ne_top
      rw [← htsum]
      exact CompleteLattice.summable.hasSum)

theorem condValidSampler_support_valid (V : UniformVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (sampler : List Bool → PMF (List Bool))
    (req reply : List Bool) (hmem : reply ∈ (condValidSampler V hgap sampler req).support) :
    ValidReq V c s req reply := by
  classical
  have hne : condValidSampler V hgap sampler req reply ≠ 0 :=
    (PMF.mem_support_iff (condValidSampler V hgap sampler req) reply).mp hmem
  unfold condValidSampler at hne
  dsimp only at hne
  split_ifs at hne with hp
  · have hEq : reply = Classical.choose (exists_validReq V hgap req) := by
      by_contra h
      exact hne (by simp [PMF.pure_apply, h])
    subst hEq
    exact Classical.choose_spec (exists_validReq V hgap req)
  · rw [mkPMF_apply] at hne
    by_contra hnv
    exact hne (ite_eq_right hnv)

/-- One-step coupling inequality in `ℝ≥0∞`: if `sampler req` hits `ValidReq` with failure mass
at most `δ`, then for any `[0, 1]`-valued continuation `h`, `E_{cond}[h] ≤ E_{sampler}[h] + δ`. -/
theorem tsum_condValidSampler_le (V : UniformVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (sampler : List Bool → PMF (List Bool))
    (req : List Bool) {δ : ENNReal}
    (hbad : (sampler req).toOuterMeasure {r | ¬ ValidReq V c s req r} ≤ δ)
    (h : List Bool → ENNReal) (hh : ∀ r, h r ≤ 1) :
    ∑' r, condValidSampler V hgap sampler req r * h r ≤
      (∑' r, sampler req r * h r) + δ := by
  classical
  set G : Set (List Bool) := {r | ValidReq V c s req r}
  set p : ENNReal := (sampler req).toOuterMeasure G
  set q : ENNReal := (sampler req).toOuterMeasure Gᶜ
  have hpq : p + q = 1 := by
    have h1 : ∀ r, G.indicator (sampler req) r + Gᶜ.indicator (sampler req) r = sampler req r := by
      intro r; by_cases hr : r ∈ G <;> simp [hr]
    calc p + q = (∑' r, G.indicator (sampler req) r) + ∑' r, Gᶜ.indicator (sampler req) r := by
          simp [p, q, PMF.toOuterMeasure_apply]
      _ = ∑' r, (G.indicator (sampler req) r + Gᶜ.indicator (sampler req) r) :=
          tsum_add.symm
      _ = ∑' r, sampler req r := by simp_rw [h1]
      _ = 1 := PMF.tsum_coe _
  have hqδ : q ≤ δ := hbad
  have hsum_le1 : ∑' r, condValidSampler V hgap sampler req r * h r ≤ 1 := by
    calc ∑' r, condValidSampler V hgap sampler req r * h r
        ≤ ∑' r, condValidSampler V hgap sampler req r * 1 :=
          tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hh r) zero_le
      _ = 1 := by simp [PMF.tsum_coe]
  by_cases hp : p = 0
  · have h1δ : 1 ≤ δ := by rw [← hpq, hp, zero_add]; exact hqδ
    exact hsum_le1.trans (h1δ.trans le_add_self)
  · have hp_ne_top : p ≠ ⊤ := by
      have : p ≤ 1 := by rw [← hpq]; exact le_self_add
      exact ne_top_of_le_ne_top ENNReal.one_ne_top this
    have hp_mul : p * ∑' r, condValidSampler V hgap sampler req r * h r ≤
        ∑' r, sampler req r * h r := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun r => ?_
      have hval : condValidSampler V hgap sampler req r =
          if ValidReq V c s req r then sampler req r / p else 0 := by
        unfold condValidSampler
        dsimp only
        rw [dite_eq_right hp, mkPMF_apply]
      rw [hval]
      split_ifs with hr
      · rw [← mul_assoc, ENNReal.mul_div_cancel hp hp_ne_top]
      · simp
    calc ∑' r, condValidSampler V hgap sampler req r * h r
        = (p + q) * ∑' r, condValidSampler V hgap sampler req r * h r := by rw [hpq, one_mul]
      _ = p * (∑' r, condValidSampler V hgap sampler req r * h r) +
          q * (∑' r, condValidSampler V hgap sampler req r * h r) := add_mul _ _ _
      _ ≤ (∑' r, sampler req r * h r) + q * 1 :=
          add_le_add hp_mul (mul_le_mul_of_nonneg_left hsum_le1 zero_le)
      _ = (∑' r, sampler req r * h r) + q := by rw [mul_one]
      _ ≤ (∑' r, sampler req r * h r) + δ := add_le_add le_rfl hqδ

/-- Finite-config fair-coin oracle run using `MultiTapeMachine.finiteStep`. -/
noncomputable def runFiniteOracle {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (fuel : ℕ)
    (cfg : FiniteConfig k Bool Control Unit) :
    WordOracleComp Unit (FiniteConfig k Bool Control Unit) :=
  OracleComp.iterate fuel
    (machine.finiteStep
      (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op word =>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word)))
    cfg

theorem runFiniteOracle_zero {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (cfg : FiniteConfig k Bool Control Unit) :
    runFiniteOracle machine 0 cfg = pure cfg :=
  OracleComp.iterate_zero _ _

theorem runFiniteOracle_output_eq_runOracle {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (fuel : ℕ) (input : List Bool) :
    (fun cfg => cfg.tapes.output) <$>
      runFiniteOracle machine fuel (FiniteConfig.init machine.initial input) =
    machine.runOracle fuel input := by
  exact MultiTapeMachine.finiteRunFrom_init machine
    (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word =>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word))
    fuel input

theorem length_channel_step_le {k : ℕ} {Control : Type}
    (cfg : FiniteConfig k Bool Control Unit) (action : Turing.Action k Bool Control)
    (symbol : Unit → Option Bool) (move : Unit → SignType) :
    ((cfg.step action symbol move).channels ()).1.length ≤ (cfg.channels ()).1.length + 1 := by
  simp only [FiniteConfig.step]
  cases symbol () <;> simp

private theorem length_channel_receive_eq {k : ℕ} {Control : Type}
    (cfg : FiniteConfig k Bool Control Unit) (next : Control) (ans : List Bool) :
    ((cfg.receive () next ans).channels ()).1.length = 0 := by
  simp [FiniteConfig.receive]

/-- Helper expanding one step of `runFiniteOracle` under any stateful oracle. -/
theorem runWith_runFiniteOracle_succ {k : ℕ} {Control State : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (fuel : ℕ) (cfg : FiniteConfig k Bool Control Unit) (s : State) :
    ProbOracleComp.runWith oracle (runFiniteOracle machine (fuel + 1) cfg) s =
      match cfg.tapes.state with
      | none => ProbOracleComp.runWith oracle (runFiniteOracle machine fuel cfg) s
      | some control =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          match machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
              cfg.answerSymbols b with
          | .step action symbol move =>
              ProbOracleComp.runWith oracle
                (runFiniteOracle machine fuel (cfg.step action symbol move)) s
          | .query op next =>
              (oracle (op, (cfg.channels op).1) s).bind fun rs =>
                ProbOracleComp.runWith oracle
                  (runFiniteOracle machine fuel (cfg.receive op next rs.1)) rs.2 := by
  unfold runFiniteOracle
  rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind]
  cases hs : cfg.tapes.state with
  | none =>
    simp only [MultiTapeMachine.finiteStep, hs, ProbOracleComp.runWith_pure, PMF.pure_bind]
  | some control =>
    simp only [MultiTapeMachine.finiteStep, hs, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
      PMF.bind_bind, PMF.bind_map]
    congr 1; funext b
    dsimp only [Function.comp_def, Prod.map_apply, id_eq]
    cases machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols b with
    | step action symbol move =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    | query op next =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.bind_bind]
      congr 1; funext rs
      rw [PMF.pure_bind]

/-- **Multi-step memoized-oracle coupling**: replacing `sampler` by `condValidSampler` changes
any event probability after `fuel` steps by at most `fuel * δ`. -/
theorem toOuterMeasure_memOracle_condValid_le {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (V : UniformVerifierFamily) {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s)
    (sampler : List Bool → PMF (List Bool)) {T : ℕ} {δ : ENNReal}
    (hbad : ∀ req : List Bool, req.length ≤ T →
      (sampler req).toOuterMeasure {r | ¬ ValidReq V c s req r} ≤ δ)
    (E : Set (FiniteConfig k Bool Control Unit))
    (fuel : ℕ) (cfg : FiniteConfig k Bool Control Unit)
    (memo : List (List Bool × List Bool))
    (hreq : (cfg.channels ()).1.length + fuel ≤ T) :
    ((ProbOracleComp.runWith (memOracle (condValidSampler V hgap sampler))
        (runFiniteOracle machine fuel cfg) memo).map Prod.fst).toOuterMeasure E ≤
      ((ProbOracleComp.runWith (memOracle sampler)
        (runFiniteOracle machine fuel cfg) memo).map Prod.fst).toOuterMeasure E +
        (fuel : ENNReal) * δ := by
  induction fuel generalizing cfg memo with
  | zero =>
    simp [runFiniteOracle, OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
  | succ fuel ih =>
    rw [runWith_runFiniteOracle_succ, runWith_runFiniteOracle_succ]
    cases hs : cfg.tapes.state with
    | none =>
      have hsucc : (fuel : ENNReal) ≤ ((fuel + 1 : ℕ) : ENNReal) := by
        exact_mod_cast Nat.le_succ fuel
      exact (ih cfg memo (by omega)).trans (add_le_add le_rfl (by gcongr))
    | some control =>
      simp only [PMF.map_bind, PMF.toOuterMeasure_bind_apply]
      let lhsB : Bool → ENNReal := fun b =>
        ((match machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols b with
          | .step action symbol move =>
              ProbOracleComp.runWith (memOracle (condValidSampler V hgap sampler))
                (runFiniteOracle machine fuel (cfg.step action symbol move)) memo
          | .query op next =>
              (memOracle (condValidSampler V hgap sampler) (op, (cfg.channels op).1) memo).bind
                fun rs => ProbOracleComp.runWith (memOracle (condValidSampler V hgap sampler))
                  (runFiniteOracle machine fuel (cfg.receive op next rs.1)) rs.2).map
            Prod.fst).toOuterMeasure E
      let rhsB : Bool → ENNReal := fun b =>
        ((match machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols b with
          | .step action symbol move =>
              ProbOracleComp.runWith (memOracle sampler)
                (runFiniteOracle machine fuel (cfg.step action symbol move)) memo
          | .query op next =>
              (memOracle sampler (op, (cfg.channels op).1) memo).bind fun rs =>
                ProbOracleComp.runWith (memOracle sampler)
                  (runFiniteOracle machine fuel (cfg.receive op next rs.1)) rs.2).map
            Prod.fst).toOuterMeasure E
      have hbranch (b : Bool) : lhsB b ≤ rhsB b + ((fuel + 1 : ℕ) : ENNReal) * δ := by
        dsimp only [lhsB, rhsB]
        cases hact : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols b with
        | step action symbol move =>
          have hch := length_channel_step_le cfg action symbol move
          have hsucc : (fuel : ENNReal) ≤ ((fuel + 1 : ℕ) : ENNReal) := by
            exact_mod_cast Nat.le_succ fuel
          exact (ih (cfg.step action symbol move) memo (by omega)).trans
            (add_le_add le_rfl (by gcongr))
        | query op next =>
          cases op
          dsimp only
          set req := (cfg.channels ()).1
          cases hlu : memo.lookup req with
          | some r =>
            have h1 : memOracle (condValidSampler V hgap sampler) ((), req) memo =
                PMF.pure (r, memo) := by simp [memOracle, hlu]
            have h2 : memOracle sampler ((), req) memo = PMF.pure (r, memo) := by
              simp [memOracle, hlu]
            rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
            have hch : ((cfg.receive () next r).channels ()).1.length = 0 :=
              length_channel_receive_eq cfg next r
            have hsucc : (fuel : ENNReal) ≤ ((fuel + 1 : ℕ) : ENNReal) := by
              exact_mod_cast Nat.le_succ fuel
            exact (ih (cfg.receive () next r) memo (by omega)).trans
              (add_le_add le_rfl (by gcongr))
          | none =>
            have h1 : memOracle (condValidSampler V hgap sampler) ((), req) memo =
                (condValidSampler V hgap sampler req).map fun r => (r, (req, r) :: memo) := by
              simp [memOracle, hlu]
            have h2 : memOracle sampler ((), req) memo =
                (sampler req).map fun r => (r, (req, r) :: memo) := by
              simp [memOracle, hlu]
            rw [h1, h2, PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind,
              PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
            have hreq_le : req.length ≤ T := by omega
            let fS : List Bool → ENNReal := fun r =>
              ((ProbOracleComp.runWith (memOracle sampler)
                  (runFiniteOracle machine fuel (cfg.receive () next r))
                  ((req, r) :: memo)).map Prod.fst).toOuterMeasure E
            let fC : List Bool → ENNReal := fun r =>
              ((ProbOracleComp.runWith (memOracle (condValidSampler V hgap sampler))
                  (runFiniteOracle machine fuel (cfg.receive () next r))
                  ((req, r) :: memo)).map Prod.fst).toOuterMeasure E
            have hf_le : ∀ r, fC r ≤ fS r + (fuel : ENNReal) * δ := fun r =>
              ih (cfg.receive () next r) ((req, r) :: memo) (by
                rw [length_channel_receive_eq]; omega)
            have hfS_le1 : ∀ r, fS r ≤ 1 := fun r => pmf_toOuterMeasure_le_one _ E
            have hstep1 : ∑' r, condValidSampler V hgap sampler req r * fC r ≤
                (∑' r, condValidSampler V hgap sampler req r * fS r) + (fuel : ENNReal) * δ := by
              calc ∑' r, condValidSampler V hgap sampler req r * fC r
                  ≤ ∑' r, condValidSampler V hgap sampler req r *
                      (fS r + (fuel : ENNReal) * δ) :=
                    tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hf_le r) zero_le
                _ = ∑' r, (condValidSampler V hgap sampler req r * fS r +
                      condValidSampler V hgap sampler req r * ((fuel : ENNReal) * δ)) := by
                    simp_rw [mul_add]
                _ = (∑' r, condValidSampler V hgap sampler req r * fS r) +
                      (∑' r, condValidSampler V hgap sampler req r) * ((fuel : ENNReal) * δ) := by
                    rw [tsum_add, ENNReal.tsum_mul_right]
                _ = (∑' r, condValidSampler V hgap sampler req r * fS r) +
                      (fuel : ENNReal) * δ := by rw [PMF.tsum_coe, one_mul]
            have hstep2 := tsum_condValidSampler_le V hgap sampler req (hbad req hreq_le) fS hfS_le1
            change ∑' r, condValidSampler V hgap sampler req r * fC r ≤
                (∑' r, sampler req r * fS r) + ((fuel + 1 : ℕ) : ENNReal) * δ
            calc ∑' r, condValidSampler V hgap sampler req r * fC r
                ≤ (∑' r, condValidSampler V hgap sampler req r * fS r) + (fuel : ENNReal) * δ :=
                  hstep1
              _ ≤ ((∑' r, sampler req r * fS r) + δ) + (fuel : ENNReal) * δ :=
                  add_le_add hstep2 le_rfl
              _ = (∑' r, sampler req r * fS r) + ((fuel + 1 : ℕ) : ENNReal) * δ := by
                  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl
      change ∑' b : Bool, PMF.uniformOfFintype Bool b * lhsB b ≤
          (∑' b : Bool, PMF.uniformOfFintype Bool b * rhsB b) +
            ((fuel + 1 : ℕ) : ENNReal) * δ
      calc ∑' b : Bool, PMF.uniformOfFintype Bool b * lhsB b
          ≤ ∑' b : Bool, PMF.uniformOfFintype Bool b *
              (rhsB b + ((fuel + 1 : ℕ) : ENNReal) * δ) :=
            tsum_le_tsum fun b => mul_le_mul_of_nonneg_left (hbranch b) zero_le
        _ = ∑' b : Bool, (PMF.uniformOfFintype Bool b * rhsB b +
              PMF.uniformOfFintype Bool b * (((fuel + 1 : ℕ) : ENNReal) * δ)) := by
            simp_rw [mul_add]
        _ = (∑' b : Bool, PMF.uniformOfFintype Bool b * rhsB b) +
              (∑' b : Bool, PMF.uniformOfFintype Bool b) *
                (((fuel + 1 : ℕ) : ENNReal) * δ) := by
            rw [tsum_add, ENNReal.tsum_mul_right]
        _ = (∑' b : Bool, PMF.uniformOfFintype Bool b * rhsB b) +
              ((fuel + 1 : ℕ) : ENNReal) * δ := by rw [PMF.tsum_coe, one_mul]

/-- Eager product distribution over oracle tables on a finite list of keys `ks`, respecting any
entries already fixed in `tbl`. -/
noncomputable def completeTableFrom {Key : Type} [DecidableEq Key]
    (good : Key → PMF (List Bool)) (default : Key → List Bool) :
    List Key → (Key → Option (List Bool)) → PMF (Key → List Bool)
  | [], tbl => PMF.pure (fun k => (tbl k).getD (default k))
  | k :: ks, tbl =>
    match tbl k with
    | some _ => completeTableFrom good default ks tbl
    | none => (good k).bind fun r =>
        completeTableFrom good default ks (Function.update tbl k (some r))

theorem completeTableFrom_perm {Key : Type} [DecidableEq Key]
    (good : Key → PMF (List Bool)) (default : Key → List Bool)
    {ks₁ ks₂ : List Key} (hperm : ks₁.Perm ks₂) (hnodup : ks₁.Nodup)
    (tbl : Key → Option (List Bool)) :
    completeTableFrom good default ks₁ tbl = completeTableFrom good default ks₂ tbl := by
  induction hperm generalizing tbl with
  | nil => rfl
  | cons x h ih =>
    have hnd := (List.nodup_cons.mp hnodup).2
    simp only [completeTableFrom]
    cases hx : tbl x with
    | some r => exact ih hnd tbl
    | none =>
      dsimp only
      congr 1; funext r
      exact ih hnd _
  | swap x y l =>
    have hxy : y ≠ x := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
    simp only [completeTableFrom]
    cases hy : tbl y with
    | some ry =>
      cases hx : tbl x with
      | some rx => rfl
      | none =>
        dsimp only
        congr 1; funext r
        have hupd : Function.update tbl x (some r) y = some ry := by
          rw [Function.update_of_ne hxy, hy]
        simp [hupd]
    | none =>
      cases hx : tbl x with
      | some rx =>
        dsimp only
        congr 1; funext r
        have hupd : Function.update tbl y (some r) x = some rx := by
          rw [Function.update_of_ne hxy.symm, hx]
        simp [hupd]
      | none =>
        dsimp only
        have h1 : ∀ r, Function.update tbl y (some r) x = none := fun r => by
          rw [Function.update_of_ne hxy.symm, hx]
        have h2 : ∀ r, Function.update tbl x (some r) y = none := fun r => by
          rw [Function.update_of_ne hxy, hy]
        simp only [h1, h2]
        rw [PMF.bind_comm]
        congr 1; funext rx; congr 1; funext ry
        rw [Function.update_comm hxy.symm]
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hnodup tbl).trans (ih₂ (h₁.nodup_iff.mp hnodup) tbl)

theorem completeTableFrom_lookup_some {Key : Type} [DecidableEq Key]
    (good : Key → PMF (List Bool)) (default : Key → List Bool)
    (ks : List Key) (tbl : Key → Option (List Bool)) {k : Key} {r : List Bool}
    (hk : tbl k = some r) {f : Key → List Bool}
    (hf : f ∈ (completeTableFrom good default ks tbl).support) :
    f k = r := by
  induction ks generalizing tbl with
  | nil =>
    simp only [completeTableFrom, PMF.mem_support_pure_iff] at hf
    subst hf; simp [hk]
  | cons x ks ih =>
    simp only [completeTableFrom] at hf
    cases hx : tbl x with
    | some rx =>
      rw [hx] at hf
      exact ih tbl hk hf
    | none =>
      rw [hx] at hf
      rw [PMF.mem_support_bind_iff] at hf
      obtain ⟨rx, _, hmem⟩ := hf
      have hkx : k ≠ x := by intro heq; subst heq; rw [hx] at hk; cases hk
      exact ih _ (by rw [Function.update_of_ne hkx, hk]) hmem

theorem completeTableFrom_mem_support {Key : Type} [DecidableEq Key]
    (good : Key → PMF (List Bool)) (default : Key → List Bool)
    (ks : List Key) (tbl : Key → Option (List Bool))
    {P : Key → List Bool → Prop}
    (hgood : ∀ k r, r ∈ (good k).support → P k r)
    (hdef : ∀ k, P k (default k))
    (htbl : ∀ k r, tbl k = some r → P k r)
    {f : Key → List Bool}
    (hf : f ∈ (completeTableFrom good default ks tbl).support) :
    ∀ k, P k (f k) := by
  induction ks generalizing tbl with
  | nil =>
    simp only [completeTableFrom, PMF.mem_support_pure_iff] at hf
    subst hf; intro k
    cases h : tbl k with
    | some r => simp only [h, Option.getD_some]; exact htbl k r h
    | none => simp only [h, Option.getD_none]; exact hdef k
  | cons x ks ih =>
    simp only [completeTableFrom] at hf
    cases hx : tbl x with
    | some rx =>
      rw [hx] at hf
      exact ih tbl htbl hf
    | none =>
      rw [hx] at hf
      rw [PMF.mem_support_bind_iff] at hf
      obtain ⟨rx, hrx, hmem⟩ := hf
      refine ih _ (fun k r hkr => ?_) hmem
      by_cases hkx : k = x
      · subst hkx; rw [Function.update_self] at hkr; cases hkr; exact hgood k rx hrx
      · rw [Function.update_of_ne hkx] at hkr; exact htbl k r hkr

/-- Exact lazy-vs-eager sampling equivalence: running `runFiniteOracle` against `memOracle good`
produces the exact same final-configuration distribution as eagerly sampling a full table on all
words of length `≤ T` and running against the resulting deterministic oracle. -/
theorem memOracle_eq_completeTable {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (good : List Bool → PMF (List Bool)) (default : List Bool → List Bool)
    (T : ℕ) (ks : List (List Bool)) (hnd : ks.Nodup)
    (hks : ∀ w : List Bool, w.length ≤ T → w ∈ ks)
    (fuel : ℕ) (cfg : FiniteConfig k Bool Control Unit)
    (memo : List (List Bool × List Bool))
    (hreq : (cfg.channels ()).1.length + fuel ≤ T) :
    (ProbOracleComp.runWith (memOracle good) (runFiniteOracle machine fuel cfg) memo).map Prod.fst =
      (completeTableFrom good default ks (fun w => memo.lookup w)).bind fun f =>
        (ProbOracleComp.runWith (detWordOracle (fun q => f q.2))
          (runFiniteOracle machine fuel cfg) ()).map Prod.fst := by
  induction fuel generalizing cfg memo with
  | zero =>
    simp [runFiniteOracle, OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.bind_const]
  | succ fuel ih =>
    rw [runWith_runFiniteOracle_succ]
    conv_rhs =>
      arg 2; ext f
      rw [runWith_runFiniteOracle_succ]
    cases hs : cfg.tapes.state with
    | none => exact ih cfg memo (by omega)
    | some control =>
      simp only [PMF.map_bind]
      rw [PMF.bind_comm]
      congr 1; funext b
      cases hact : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols b with
      | step action symbol move =>
        have hch := length_channel_step_le cfg action symbol move
        exact ih (cfg.step action symbol move) memo (by omega)
      | query op next =>
        cases op
        dsimp only
        set req := (cfg.channels ()).1
        have hreq_mem : req ∈ ks := hks req (by omega)
        have hdet_eval (f : List Bool → List Bool) :
            detWordOracle (fun q => f q.2) ((), req) () = PMF.pure (f req, ()) := rfl
        conv_rhs =>
          arg 2; ext f
          rw [hdet_eval f, PMF.pure_bind]
        cases hlu : memo.lookup req with
        | some r =>
          have hmem_eval : memOracle good ((), req) memo = PMF.pure (r, memo) := by
            simp [memOracle, hlu]
          rw [hmem_eval, PMF.pure_bind]
          rw [ih (cfg.receive () next r) memo (by rw [length_channel_receive_eq]; omega)]
          ext out
          simp only [PMF.bind_apply]
          refine tsum_congr fun f => ?_
          by_cases hf : completeTableFrom good default ks (fun w => memo.lookup w) f = 0
          · simp [hf]
          · have hfr : f req = r :=
              completeTableFrom_lookup_some good default ks (fun w => memo.lookup w) hlu
                ((PMF.mem_support_iff _ f).mpr hf)
            rw [hfr]
        | none =>
          have hmem_eval : memOracle good ((), req) memo =
              (good req).map fun r => (r, (req, r) :: memo) := by
            simp [memOracle, hlu]
          rw [hmem_eval, PMF.bind_map, PMF.map_bind]
          have hperm : ks.Perm (req :: ks.erase req) := List.perm_cons_erase hreq_mem
          rw [completeTableFrom_perm good default hperm hnd]
          simp only [completeTableFrom, hlu, PMF.bind_bind]
          congr 1; funext r
          have hupd : Function.update (fun w => memo.lookup w) req (some r) =
              fun w => ((req, r) :: memo).lookup w := by
            funext w
            by_cases hw : w = req
            · subst hw; simp
            · rw [Function.update_of_ne hw]
              simp [List.lookup, show (w == req) = false from beq_false_of_ne hw]
          rw [hupd]
          have hcomp : completeTableFrom good default (ks.erase req)
                (fun w => ((req, r) :: memo).lookup w) =
              completeTableFrom good default ks (fun w => ((req, r) :: memo).lookup w) := by
            rw [completeTableFrom_perm good default hperm hnd]
            simp [completeTableFrom]
          dsimp only [Function.comp_apply]
          rw [hcomp, ih (cfg.receive () next r) ((req, r) :: memo)
            (by rw [length_channel_receive_eq]; omega)]
          ext out
          simp only [PMF.bind_apply]
          refine tsum_congr fun f => ?_
          by_cases hf : completeTableFrom good default ks (fun w => ((req, r) :: memo).lookup w) f =
            0
          · simp [hf]
          · have hfr : f req = r :=
              completeTableFrom_lookup_some good default ks
                (fun w => ((req, r) :: memo).lookup w) (by simp)
                ((PMF.mem_support_iff _ f).mpr hf)
            rw [hfr]

/-- **Main memoized-oracle coupling theorem**: if `sampler` answers every request of length `≤ T`
validly with failure probability `≤ δ` (with `0 ≤ δ`), and `machine.runOracle T x` hits output
`target` with probability `≥ β` against every deterministic admissible oracle, then running
`machine.runOracle T x` against `memOracle sampler` hits `target` with probability `≥ β - T * δ`. -/
theorem prob_memOracle_ge_of_admissible {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (V : UniformVerifierFamily) {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s)
    (sampler : List Bool → PMF (List Bool)) {T : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbad : ∀ req : List Bool, req.length ≤ T →
      (sampler req).toOuterMeasure {r | ¬ ValidReq V c s req r} ≤ ENNReal.ofReal δ)
    (x target : List Bool) {β : ℝ} (hβ0 : 0 ≤ β)
    (hdet : ∀ O : Unit × List Bool → List Bool,
      AdmissibleOracle encApproxQuery (ValidSharpBQPApprox V c s) O →
      β ≤ (((ProbOracleComp.runWith (detWordOracle O) (machine.runOracle T x) ()).map
        Prod.fst) target).toReal) :
    β - (T : ℝ) * δ ≤
      (((ProbOracleComp.runWith (memOracle sampler) (machine.runOracle T x) []).map
        Prod.fst) target).toReal := by
  let E : Set (FiniteConfig k Bool Control Unit) := {cfg | cfg.tapes.output = target}
  let init : FiniteConfig k Bool Control Unit := FiniteConfig.init machine.initial x
  have hinit_ch : (init.channels ()).1.length = 0 := by
    simp [init, FiniteConfig.init]
  have hmap_eq (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool))
      (s0 : State) :
      ((ProbOracleComp.runWith oracle (machine.runOracle T x) s0).map Prod.fst) target =
      ((ProbOracleComp.runWith oracle (runFiniteOracle machine T init) s0).map
        Prod.fst).toOuterMeasure E := by
    rw [← runFiniteOracle_output_eq_runOracle, ProbOracleComp.runWith_map, PMF.map_comp]
    have hcomp : (Prod.fst ∘ Prod.map (fun cfg : FiniteConfig k Bool Control Unit =>
        cfg.tapes.output) (id : State → State)) = (fun cfg => cfg.tapes.output) ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hcouple := toOuterMeasure_memOracle_condValid_le machine V hgap sampler hbad E T init []
    (by omega)
  let allKeys : Finset (List Bool) :=
    (Finset.range (T + 1)).biUnion fun l =>
      (Finset.univ : Finset (Fin l → Bool)).image List.ofFn
  let ks := allKeys.toList
  have hnd : ks.Nodup := Finset.nodup_toList allKeys
  have hks : ∀ w : List Bool, w.length ≤ T → w ∈ ks := by
    intro w hw
    rw [Finset.mem_toList]
    refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_image.mpr ⟨fun i : Fin w.length => w[i.1], Finset.mem_univ _, ?_⟩
    exact List.ofFn_getElem
  let defaultO : List Bool → List Bool := fun req =>
    Classical.choose (exists_validReq V hgap req)
  have hdef_valid : ∀ req, ValidReq V c s req (defaultO req) := fun req =>
    Classical.choose_spec (exists_validReq V hgap req)
  have heager := memOracle_eq_completeTable machine (condValidSampler V hgap sampler) defaultO
    T ks hnd hks T init [] (by omega)
  have hβ_le : ENNReal.ofReal β ≤
      ((ProbOracleComp.runWith (memOracle (condValidSampler V hgap sampler))
        (runFiniteOracle machine T init) []).map Prod.fst).toOuterMeasure E := by
    rw [heager, PMF.toOuterMeasure_bind_apply]
    have hpt : ∀ f ∈ (completeTableFrom (condValidSampler V hgap sampler) defaultO ks
        (fun _ => none)).support,
        ENNReal.ofReal β ≤
          ((ProbOracleComp.runWith (detWordOracle (fun q => f q.2))
            (runFiniteOracle machine T init) ()).map Prod.fst).toOuterMeasure E := by
      intro f hf
      have hf_valid : ∀ req, ValidReq V c s req (f req) :=
        completeTableFrom_mem_support _ _ _ _ (condValidSampler_support_valid V hgap sampler)
          hdef_valid (fun _ _ h => by cases h) hf
      have hadm : AdmissibleOracle encApproxQuery (ValidSharpBQPApprox V c s) (fun q => f q.2) :=
        admissibleOracle_iff.mpr fun q => validReq_encApproxQuery.mp (hf_valid (encApproxQuery q))
      have hdetf := hdet (fun q => f q.2) hadm
      rw [hmap_eq Unit (detWordOracle (fun q => f q.2)) ()] at hdetf
      have hne_top :
          ((ProbOracleComp.runWith (detWordOracle (fun q => f q.2))
            (runFiniteOracle machine T init) ()).map Prod.fst).toOuterMeasure E ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ E)
      exact (ENNReal.ofReal_le_ofReal hdetf).trans (by rw [ENNReal.ofReal_toReal hne_top])
    calc ENNReal.ofReal β
        = (∑' f, completeTableFrom (condValidSampler V hgap sampler) defaultO ks
            (fun _ => none) f) * ENNReal.ofReal β := by rw [PMF.tsum_coe, one_mul]
      _ = ∑' f, completeTableFrom (condValidSampler V hgap sampler) defaultO ks
            (fun _ => none) f * ENNReal.ofReal β := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' f, completeTableFrom (condValidSampler V hgap sampler) defaultO ks
            (fun _ => none) f *
            ((ProbOracleComp.runWith (detWordOracle (fun q => f q.2))
              (runFiniteOracle machine T init) ()).map Prod.fst).toOuterMeasure E := by
          refine tsum_le_tsum fun f => ?_
          by_cases hf : completeTableFrom (condValidSampler V hgap sampler) defaultO ks
              (fun _ => none) f = 0
          · simp [hf]
          · exact mul_le_mul_of_nonneg_left (hpt f ((PMF.mem_support_iff _ f).mpr hf)) zero_le
  have hcomb : ENNReal.ofReal β ≤
      ((ProbOracleComp.runWith (memOracle sampler) (runFiniteOracle machine T init) []).map
        Prod.fst).toOuterMeasure E + (T : ENNReal) * ENNReal.ofReal δ :=
    hβ_le.trans hcouple
  rw [← hmap_eq _ (memOracle sampler) []] at hcomb
  have hrhs_ne_top :
      ((ProbOracleComp.runWith (memOracle sampler) (machine.runOracle T x) []).map
        Prod.fst) target + (T : ENNReal) * ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hrhs_ne_top hcomb
  rw [ENNReal.toReal_ofReal hβ0, ENNReal.toReal_add (PMF.apply_ne_top _ _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ0] at hreal
  linarith

end MemoCoupling

/-! ### Part 2: Marriott–Watrous amplified quantum sampler and validity bound -/

section QuantumSampler

/-- Number of Marriott–Watrous amplification rounds `L(T) = 8 (T + 1) (q_V(T) + 1)^2` achieving
amplified-eigenvalue error `η < 1 / (8 (T + 1))` uniformly for all query lengths `m ≤ T`. -/
@[expose] def ampRounds (qV : Polynomial ℕ) (T : ℕ) : ℕ :=
  8 * (T + 1) * (qV.eval T + 1) ^ 2

theorem ampRounds_eq (qV : Polynomial ℕ) (T : ℕ) :
    ampRounds qV T = 8 * (T + 1) * (qV.eval T + 1) ^ 2 := rfl

/-- Marriott–Watrous threshold `T_m = ⌊L(T) · (c(m) + s(m)) / 2⌋` for query length `m`. -/
@[expose] def ampThresh (c s : ℕ → ℚ) (qV : Polynomial ℕ) (T m : ℕ) : ℕ :=
  Int.toNat (Rat.floor ((ampRounds qV T : ℚ) * ((c m + s m) / 2)))

theorem ampThresh_eq (c s : ℕ → ℚ) (qV : Polynomial ℕ) (T m : ℕ) :
    ampThresh c s qV T m = Int.toNat (Rat.floor ((ampRounds qV T : ℚ) * ((c m + s m) / 2))) := rfl

/-- Amplified verifier family at fixed round count `ampRounds qV T` and threshold
`ampThresh c s qV T m`. -/
@[expose] def ampVerifier (V : UniformVerifierFamily) (c s : ℕ → ℚ) (qV : Polynomial ℕ)
    (T m : ℕ) : UniformVerifierFamily :=
  strongAmplify V (fun _ => ampRounds qV T) (fun _ => ampThresh c s qV T m)
    (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)

/-- EPR-pair average-acceptance circuit for `ampVerifier V c s qV T m`. -/
@[expose] def ampAvgCircuit (V : UniformVerifierFamily) (c s : ℕ → ℚ) (qV : Polynomial ℕ)
    (T m : ℕ) : UniformCircuitFamily :=
  avgCircuit (ampVerifier V c s qV T m)

theorem ampAvgCircuit_width (V : UniformVerifierFamily) (c s : ℕ → ℚ) (qV : Polynomial ℕ)
    (T m : ℕ) :
    (ampAvgCircuit V c s qV T m).width m =
      mwWidth V (fun _ => ampRounds qV T) (fun _ => ampThresh c s qV T m) m +
        V.witnessLength m := by
  rw [ampAvgCircuit, avgCircuit_width]; rfl

theorem ampAvgCircuit_gates (V : UniformVerifierFamily) (c s : ℕ → ℚ) (qV : Polynomial ℕ)
    (T m : ℕ) :
    (ampAvgCircuit V c s qV T m).gates m =
      hadamardCodes m (V.witnessLength m) ++
        eprCnotCodes m (mwWidth V (fun _ => ampRounds qV T) (fun _ => ampThresh c s qV T m) m)
          (V.witnessLength m) ++
        mwCodes V (fun _ => ampRounds qV T) (fun _ => ampThresh c s qV T m) m := by
  rw [ampAvgCircuit, avgCircuit_gates]; rfl

/-- Number of independent Bernoulli samples `S(T) = 192 (T + 1)^3` per fresh oracle query, giving
Chebyshev error `≤ 1 / (8 (T + 1))` with failure probability `≤ 1 / (12 (T + 1))`. -/
@[expose] def sampleCount (T : ℕ) : ℕ :=
  192 * (T + 1) ^ 3

theorem sampleCount_pos (T : ℕ) : 0 < sampleCount T := by
  unfold sampleCount; positivity

theorem sampleCount_eq (T : ℕ) : sampleCount T = 192 * (T + 1) ^ 3 := rfl

theorem computableInPolyTime_sampleCount :
    ComputableInPolyTime sampleCount encUnary encUnary := by
  unfold sampleCount; fun_prop

/-- Rational estimate computed from `cnt` accepting outcomes out of `S` trials: when
`2^w < 2 * (T + 1)` rounds to the nearest integer `⌊(cnt / S) * 2^w + 1/2⌋` (hitting
`sharpBQPInterval` with zero error); otherwise rounds down to denominator `2 * (precDen + 1)`. -/
@[expose] def sampleEstimate (w precDen T S cnt : ℕ) : ℚ :=
  if 2 ^ w < 2 * (T + 1) then
    (((2 * cnt * 2 ^ w + S) / (2 * S) : ℕ) : ℚ)
  else
    Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ) ((2 * (precDen + 1) : ℕ) : ℤ)

theorem sampleEstimate_eq (w precDen T S cnt : ℕ) :
    sampleEstimate w precDen T S cnt =
      if 2 ^ w < 2 * (T + 1) then
        (((2 * cnt * 2 ^ w + S) / (2 * S) : ℕ) : ℚ)
      else
        Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ)
          ((2 * (precDen + 1) : ℕ) : ℤ) := rfl

theorem sampleEstimate_den_le (w precDen T S cnt : ℕ) :
    (sampleEstimate w precDen T S cnt).den ≤ 2 * (precDen + 1) := by
  unfold sampleEstimate
  split_ifs with hsmall
  · simp only [Rat.den_natCast]; omega
  · set q := Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ)
        ((2 * (precDen + 1) : ℕ) : ℤ)
    set D : ℕ := 2 * (precDen + 1)
    set m : ℕ := (D * cnt * 2 ^ w) / S
    have hDpos : 0 < D := by dsimp only [D]; omega
    have hqmul : q * (D : ℚ) = (m : ℚ) := by
      have hqdef : q = (m : ℚ) / (D : ℚ) := by
        dsimp only [q, m, D]; rw [Rat.divInt_eq_div]; push_cast; rfl
      rw [hqdef, div_mul_cancel₀ _ (by positivity)]
    have hnum_eq : q.num * (D : ℤ) = (m : ℤ) * (q.den : ℤ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) * (D : ℚ) = (m : ℚ) := by
        rwa [← Rat.num_div_den q] at hqmul
      have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
      have h2 : (q.num : ℚ) * (D : ℚ) = (m : ℚ) * (q.den : ℚ) := by
        field_simp [hden_ne] at h1; linarith
      exact_mod_cast h2
    have hdvd_nat : q.den ∣ q.num.natAbs * D := by
      refine ⟨m, ?_⟩
      have h := congrArg Int.natAbs hnum_eq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
      linarith
    have hdvd : q.den ∣ D := (q.reduced.symm).dvd_of_dvd_mul_left hdvd_nat
    exact Nat.le_of_dvd hDpos hdvd

private theorem nat_div_eq_floor_add_half (w S cnt : ℕ) (hS : 0 < S) :
    (2 * cnt * 2 ^ w + S) / (2 * S) = ⌊((cnt : ℝ) / (S : ℝ)) * (2 : ℝ) ^ w + 1 / 2⌋₊ := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h2S : (0 : ℝ) < 2 * (S : ℝ) := by positivity
  set k := (2 * cnt * 2 ^ w + S) / (2 * S)
  symm
  refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
  · have hlo : k * (2 * S) ≤ 2 * cnt * 2 ^ w + S := Nat.div_mul_le_self _ _
    have hloR : (k : ℝ) * (2 * (S : ℝ)) ≤ 2 * (cnt : ℝ) * (2 : ℝ) ^ w + (S : ℝ) := by
      exact_mod_cast hlo
    have hrhs : (((cnt : ℝ) / (S : ℝ)) * (2 : ℝ) ^ w + 1 / 2) * (2 * (S : ℝ)) =
        2 * (cnt : ℝ) * (2 : ℝ) ^ w + (S : ℝ) := by field_simp [hSpos.ne']
    nlinarith
  · have hhi : 2 * cnt * 2 ^ w + S < (k + 1) * (2 * S) := by
      have := Nat.lt_div_mul_add (show 0 < 2 * S by omega) (a := 2 * cnt * 2 ^ w + S)
      rw [Nat.add_mul, one_mul]; exact this
    have hhiR : 2 * (cnt : ℝ) * (2 : ℝ) ^ w + (S : ℝ) < ((k : ℝ) + 1) * (2 * (S : ℝ)) := by
      have : ((2 * cnt * 2 ^ w + S : ℕ) : ℝ) < (((k + 1) * (2 * S) : ℕ) : ℝ) := by
        exact_mod_cast hhi
      push_cast at this; linarith
    have hrhs : (((cnt : ℝ) / (S : ℝ)) * (2 : ℝ) ^ w + 1 / 2) * (2 * (S : ℝ)) =
        2 * (cnt : ℝ) * (2 : ℝ) ^ w + (S : ℝ) := by field_simp [hSpos.ne']
    nlinarith

private theorem abs_divInt_sub_le (w precDen S cnt : ℕ) (hS : 0 < S) :
    |((Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ)
          ((2 * (precDen + 1) : ℕ) : ℤ) : ℚ) : ℝ) -
        ((cnt : ℝ) / (S : ℝ)) * (2 : ℝ) ^ w| ≤ 1 / (2 * ((precDen : ℝ) + 1)) := by
  set D : ℕ := 2 * (precDen + 1)
  have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp only [D]; positivity
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set num : ℕ := D * cnt * 2 ^ w
  have hcast : ((Rat.divInt ((num / S : ℕ) : ℤ) (D : ℤ) : ℚ) : ℝ) =
      ((num / S : ℕ) : ℝ) / (D : ℝ) := by
    rw [Rat.cast_divInt]; push_cast; rfl
  rw [hcast]
  have hlo : ((num / S : ℕ) : ℝ) * (S : ℝ) ≤ (num : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self num S
  have hhi : (num : ℝ) < ((num / S : ℕ) : ℝ) * (S : ℝ) + (S : ℝ) := by
    have hlt : num < (num / S + 1) * S := by
      have := Nat.lt_div_mul_add hS (a := num)
      rw [Nat.add_mul, one_mul]; exact this
    have hR : (num : ℝ) < (((num / S + 1) * S : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hR; linarith
  have hnumR : (num : ℝ) = (D : ℝ) * (cnt : ℝ) * (2 : ℝ) ^ w := by
    dsimp only [num]; push_cast; ring
  have hdiv_lo : ((num / S : ℕ) : ℝ) ≤ (D : ℝ) * ((cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) := by
    rw [hnumR] at hlo
    have : ((num / S : ℕ) : ℝ) ≤ (D : ℝ) * (cnt : ℝ) * (2 : ℝ) ^ w / (S : ℝ) :=
      (le_div_iff₀ hSpos).mpr hlo
    linarith [show (D : ℝ) * (cnt : ℝ) * (2 : ℝ) ^ w / (S : ℝ) =
      (D : ℝ) * ((cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) by ring]
  have hdiv_hi : (D : ℝ) * ((cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) < ((num / S : ℕ) : ℝ) + 1 := by
    rw [hnumR] at hhi
    have : (D : ℝ) * (cnt : ℝ) * (2 : ℝ) ^ w / (S : ℝ) < ((num / S : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ hSpos).mpr (by linarith)
    linarith [show (D : ℝ) * (cnt : ℝ) * (2 : ℝ) ^ w / (S : ℝ) =
      (D : ℝ) * ((cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) by ring]
  have hD_eq : (D : ℝ) = 2 * ((precDen : ℝ) + 1) := by dsimp only [D]; push_cast; ring
  rw [← hD_eq, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hDpos]
    have : (-(1 / (D : ℝ)) + (cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) * (D : ℝ) =
        -1 + (D : ℝ) * ((cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) := by field_simp [hDpos.ne']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hDpos]
    have : (1 / (D : ℝ) + (cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) * (D : ℝ) =
        1 + (D : ℝ) * ((cnt : ℝ) / (S : ℝ) * (2 : ℝ) ^ w) := by field_simp [hDpos.ne']
    linarith

/-- Product Bernoulli `PMF` over `Fin S → Bool` with independent success probability
`p ∈ [0, 1]`. -/
noncomputable def bernoulliTuplePMF (S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin S → Bool) :=
  PMF.ofFintype (fun y : Fin S → Bool => ∏ j : Fin S, if y j then ENNReal.ofReal p
    else ENNReal.ofReal (1 - p)) (by
      have hprod := (Fintype.prod_sum (fun (_ : Fin S) (b : Bool) =>
        if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))).symm
      rw [hprod]
      refine Finset.prod_eq_one fun j _ => ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num)

theorem bernoulliTuplePMF_toReal_apply (S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin S → Bool) :
    (bernoulliTuplePMF S p hp0 hp1 y).toReal = ∏ j : Fin S, if y j then p else 1 - p := by
  simp only [bernoulliTuplePMF, PMF.ofFintype_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases y j <;> simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

theorem acceptProb_mem_Icc_codes (W : ℕ) (G : List GateCode) (x : List Bool) :
    0 ≤ acceptProb W G x ∧ acceptProb W G x ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  set φ := Circuit.run (Circuit.ofCodes W G) (inputState W x)
  have hunit : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [Circuit.run, (Circuit.eval _).norm_map, norm_ket]
  calc acceptProb W G x = ∑ y ∈ accepting W, ‖φ.ofLp y‖ ^ 2 := rfl
    _ ≤ ∑ y : Fin W → Bool, ‖φ.ofLp y‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ‖φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq φ).symm
    _ = 1 := by rw [hunit]; norm_num

theorem acceptProb_mem_Icc (F : UniformCircuitFamily) (x : List Bool) :
    0 ≤ F.acceptProb x ∧ F.acceptProb x ≤ 1 := by
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · set φ := Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
        (inputState (F.width x.length) x)
    have hunit : ‖φ‖ = 1 := by
      dsimp only [φ]
      rw [Circuit.run, (Circuit.eval _).norm_map, norm_ket]
    calc F.acceptProb x = ∑ y ∈ accepting (F.width x.length), ‖φ.ofLp y‖ ^ 2 := rfl
      _ ≤ ∑ y : Fin (F.width x.length) → Bool, ‖φ.ofLp y‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ‖φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq φ).symm
      _ = 1 := by rw [hunit]; norm_num

/-- Decidable check whether a request bitstring `req` is of the form
`encApproxQuery (x_q, precDen)`. -/
@[expose] def isValidApproxQuery (req : List Bool) : Bool :=
  decide (encApproxQuery (unframe req, (dropFrame req).length) = req)

theorem isValidApproxQuery_eq (req : List Bool) :
    isValidApproxQuery req = decide (encApproxQuery (unframe req, (dropFrame req).length) = req) :=
  rfl

theorem isValidApproxQuery_iff (req : List Bool) :
    isValidApproxQuery req = true ↔ ∃ q : List Bool × ℕ, encApproxQuery q = req := by
  unfold isValidApproxQuery
  rw [decide_eq_true_eq]
  constructor
  · intro h; exact ⟨(unframe req, (dropFrame req).length), h⟩
  · rintro ⟨⟨xq, precDen⟩, rfl⟩
    rw [unframe_encApproxQuery, dropFrame_encApproxQuery, List.length_replicate]

theorem unframe_dropFrame_of_encApproxQuery (q : List Bool × ℕ) :
    unframe (encApproxQuery q) = q.1 ∧ (dropFrame (encApproxQuery q)).length = q.2 := by
  rw [unframe_encApproxQuery, dropFrame_encApproxQuery, List.length_replicate]
  exact ⟨rfl, rfl⟩

/-- Quantum oracle reply sampler for outer clock bound `T`: draws `S = sampleCount T` independent
accept/reject samples from `ampAvgCircuit V c s qV T x_q.length` on `x_q` and returns
`encRat (sampleEstimate (V.witnessLength x_q.length) precDen T S cnt)`. -/
noncomputable def quantumSampler (V : UniformVerifierFamily) (c s : ℕ → ℚ) (qV : Polynomial ℕ)
    (T : ℕ) (req : List Bool) : PMF (List Bool) :=
  if isValidApproxQuery req then
    let xq := unframe req
    let precDen := (dropFrame req).length
    let S := sampleCount T
    let p := (ampAvgCircuit V c s qV T xq.length).acceptProb xq
    have hp := acceptProb_mem_Icc (ampAvgCircuit V c s qV T xq.length) xq
    (bernoulliTuplePMF S p hp.1 hp.2).map fun y =>
      let cnt := (Finset.univ.filter fun j : Fin S => y j = true).card
      encRat (sampleEstimate (V.witnessLength xq.length) precDen T S cnt)
  else
    PMF.pure []

theorem quantumSampler_of_valid (V : UniformVerifierFamily) (c s : ℕ → ℚ) (qV : Polynomial ℕ)
    (T : ℕ) {req : List Bool} (h : isValidApproxQuery req = true) :
    let xq := unframe req
    let precDen := (dropFrame req).length
    let S := sampleCount T
    let p := (ampAvgCircuit V c s qV T xq.length).acceptProb xq
    let hp := acceptProb_mem_Icc (ampAvgCircuit V c s qV T xq.length) xq
    quantumSampler V c s qV T req =
      (bernoulliTuplePMF S p hp.1 hp.2).map fun y =>
        let cnt := (Finset.univ.filter fun j : Fin S => y j = true).card
        encRat (sampleEstimate (V.witnessLength xq.length) precDen T S cnt) := by
  unfold quantumSampler; rw [ite_eq_left h]

theorem quantumSampler_of_not_valid (V : UniformVerifierFamily) (c s : ℕ → ℚ) (qV : Polynomial ℕ)
    (T : ℕ) {req : List Bool} (h : ¬ isValidApproxQuery req = true) :
    quantumSampler V c s qV T req = PMF.pure [] := by
  unfold quantumSampler; rw [ite_eq_right h]

private theorem poly_eval_mono' (q : Polynomial ℕ) : Monotone (fun n => q.eval n) := by
  intro a b hab
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- **Amplified trace sandwich**: for any query `x_q` of length `m ≤ T`, the average acceptance
probability `p` of `ampAvgCircuit V c s qV T m` scaled by `2^{w(m)}` is sandwiched within
`(1 / (8 (T + 1))) * 2^{w(m)}` of `[N_{≥ c(m)}(𝒱_{x_q}), N_{≥ s(m)}(𝒱_{x_q})]`. -/
theorem ampAvgCircuit_trace_sandwich (V : UniformVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) {qV : Polynomial ℕ}
    (hqV : ∀ n : ℕ, 1 / (((qV.eval n : ℕ) : ℝ) + 1) ≤ (c n : ℝ) - (s n : ℝ))
    {T : ℕ} (xq : List Bool) (hm : xq.length ≤ T) :
    (countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric (c xq.length) : ℝ) -
        (1 / (8 * ((T : ℝ) + 1))) * (2 : ℝ) ^ V.witnessLength xq.length ≤
      (ampAvgCircuit V c s qV T xq.length).acceptProb xq *
        (2 : ℝ) ^ V.witnessLength xq.length ∧
    (ampAvgCircuit V c s qV T xq.length).acceptProb xq *
        (2 : ℝ) ^ V.witnessLength xq.length ≤
      (countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric (s xq.length)
        : ℝ) +
        (1 / (8 * ((T : ℝ) + 1))) * (2 : ℝ) ^ V.witnessLength xq.length := by
  set m := xq.length
  set L := ampRounds qV T
  set Tm := ampThresh c s qV T m
  set Vamp := ampVerifier V c s qV T m
  set δ : ℝ := ((c m : ℝ) - (s m : ℝ)) / 2
  set η : ℝ := 1 / (8 * ((T : ℝ) + 1))
  have hcs : (s m : ℝ) < (c m : ℝ) := hgap.lt m
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  have hq_mono : qV.eval m ≤ qV.eval T := poly_eval_mono' qV hm
  have hqR : ((qV.eval m : ℕ) : ℝ) ≤ ((qV.eval T : ℕ) : ℝ) := by exact_mod_cast hq_mono
  have hδ_lb : 1 / (2 * (((qV.eval T : ℕ) : ℝ) + 1)) ≤ δ := by
    have h1 := hqV m
    have h2 : 1 / (((qV.eval T : ℕ) : ℝ) + 1) ≤ 1 / (((qV.eval m : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hhalf : 1 / (2 * (((qV.eval T : ℕ) : ℝ) + 1)) =
        (1 / (((qV.eval T : ℕ) : ℝ) + 1)) / 2 := by
      have hne : (((qV.eval T : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    dsimp only [δ]
    linarith
  have hmid_nn : 0 ≤ (L : ℚ) * ((c m + s m) / 2) := by
    have hc0 : 0 ≤ c m := le_trans (hgap.nonneg_s m) (le_of_lt (by exact_mod_cast hcs))
    have hs0 : 0 ≤ s m := hgap.nonneg_s m
    positivity
  have hfl_nn : 0 ≤ Rat.floor ((L : ℚ) * ((c m + s m) / 2)) := by
    by_contra hlt
    push Not at hlt
    have hle0 : ((Rat.floor ((L : ℚ) * ((c m + s m) / 2)) : ℤ) : ℚ) + 1 ≤ 0 := by
      have : Rat.floor ((L : ℚ) * ((c m + s m) / 2)) + 1 ≤ 0 := by omega
      exact_mod_cast this
    have hlt1 := Rat.lt_floor_add_one ((L : ℚ) * ((c m + s m) / 2))
    push_cast at hlt1
    linarith
  have hTm_eq : (Tm : ℝ) = ((Rat.floor ((L : ℚ) * ((c m + s m) / 2)) : ℤ) : ℝ) := by
    dsimp only [Tm, ampThresh]
    have h1 : ((Int.toNat (Rat.floor ((L : ℚ) * ((c m + s m) / 2))) : ℕ) : ℤ) =
        Rat.floor ((L : ℚ) * ((c m + s m) / 2)) := Int.toNat_of_nonneg hfl_nn
    exact_mod_cast h1
  have hTc : (Tm : ℝ) ≤ (L : ℝ) * ((c m : ℝ) - δ) := by
    rw [hTm_eq]
    have hle : ((Rat.floor ((L : ℚ) * ((c m + s m) / 2)) : ℤ) : ℚ) ≤
        (L : ℚ) * ((c m + s m) / 2) := Rat.floor_le _
    have hR : ((Rat.floor ((L : ℚ) * ((c m + s m) / 2)) : ℤ) : ℝ) ≤
        (((L : ℚ) * ((c m + s m) / 2) : ℚ) : ℝ) := by exact_mod_cast hle
    push_cast at hR
    dsimp only [δ]; linarith
  have hTs : (L : ℝ) * ((s m : ℝ) + δ) ≤ (Tm : ℝ) + 1 := by
    rw [hTm_eq]
    have hlt : (L : ℚ) * ((c m + s m) / 2) <
        ((Rat.floor ((L : ℚ) * ((c m + s m) / 2)) : ℤ) : ℚ) + 1 := by
      simpa [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one ((L : ℚ) * ((c m + s m) / 2))
    have hR : (((L : ℚ) * ((c m + s m) / 2) : ℚ) : ℝ) <
        (((Rat.floor ((L : ℚ) * ((c m + s m) / 2)) : ℤ) : ℚ) + 1 : ℝ) := by
      exact_mod_cast hlt
    push_cast at hR
    dsimp only [δ]; linarith
  have hη_gt : Real.exp (-2 * (L : ℝ) * δ ^ 2) < η := by
    have hL_eq : (L : ℝ) = 8 * ((T : ℝ) + 1) * (((qV.eval T : ℕ) : ℝ) + 1) ^ 2 := by
      dsimp only [L, ampRounds]; push_cast; ring
    have harg : 4 * ((T : ℝ) + 1) ≤ 2 * (L : ℝ) * δ ^ 2 := by
      have hsq : (1 / (2 * (((qV.eval T : ℕ) : ℝ) + 1))) ^ 2 ≤ δ ^ 2 :=
        sq_le_sq'
          (by linarith [show (0 : ℝ) < 1 / (2 * (((qV.eval T : ℕ) : ℝ) + 1)) by positivity])
          hδ_lb
      have hLnn : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
      calc 4 * ((T : ℝ) + 1)
          = 2 * (L : ℝ) * (1 / (2 * (((qV.eval T : ℕ) : ℝ) + 1))) ^ 2 := by
              rw [hL_eq]
              have hne : (((qV.eval T : ℕ) : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]; ring
        _ ≤ 2 * (L : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_left hsq hLnn
    have hexp_ge : 1 + 4 * ((T : ℝ) + 1) + (4 * ((T : ℝ) + 1)) ^ 2 / 2 ≤
        Real.exp (2 * (L : ℝ) * δ ^ 2) := by
      have hquad : 1 + (2 * (L : ℝ) * δ ^ 2) + (2 * (L : ℝ) * δ ^ 2) ^ 2 / 2 ≤
          Real.exp (2 * (L : ℝ) * δ ^ 2) := by
        simpa [Finset.sum_range_succ, Nat.factorial] using
          Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * (L : ℝ) * δ ^ 2 by positivity) 3
      have hTnn : (0 : ℝ) ≤ 4 * ((T : ℝ) + 1) := by positivity
      have hsq : (4 * ((T : ℝ) + 1)) ^ 2 ≤ (2 * (L : ℝ) * δ ^ 2) ^ 2 := by nlinarith
      linarith
    have h8lt : 8 * ((T : ℝ) + 1) < Real.exp (2 * (L : ℝ) * δ ^ 2) := by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
      nlinarith
    rw [show -2 * (L : ℝ) * δ ^ 2 = -(2 * (L : ℝ) * δ ^ 2) by ring, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) h8lt
  have hcnt := countEigenvaluesGe_strongAmplify_bounds V (fun _ => L) (fun _ => Tm)
    (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) xq
    hδpos.le hTc hTs hη_gt
  have hle1 : ∀ ψ : Qubits (Vamp.witnessLength m), ‖ψ‖ = 1 →
      RCLike.re (inner ℂ ψ (Vamp.acceptOp xq ψ)) ≤ 1 := fun ψ hψ => by
    rw [Vamp.re_inner_acceptOp]; simpa [hψ] using Vamp.acceptProb_le xq ψ
  have hlo_tr := mul_countEigenvaluesGe_le_re_trace (Vamp.isPositive_acceptOp xq) (1 - η)
  have hhi_tr := re_trace_le_countEigenvaluesGe_add (Vamp.isPositive_acceptOp xq) hle1
    (show 0 ≤ η by positivity)
  have hdim : Module.finrank ℂ (Qubits (Vamp.witnessLength m)) = 2 ^ V.witnessLength m := by
    have hw : Vamp.witnessLength m = V.witnessLength m := rfl
    rw [hw]; simp [Qubits]
  rw [hdim, Nat.cast_pow, Nat.cast_ofNat] at hhi_tr
  have havg : (ampAvgCircuit V c s qV T m).acceptProb xq * (2 : ℝ) ^ V.witnessLength m =
      RCLike.re (LinearMap.trace ℂ _ (Vamp.acceptOp xq)) := by
    rw [ampAvgCircuit, acceptProb_avgCircuit, verifierAvgAcceptProb_eq]
    have h2w : (2 : ℝ) ^ (ampVerifier V c s qV T m).witnessLength xq.length =
        (2 : ℝ) ^ V.witnessLength m := rfl
    rw [h2w]
    exact div_mul_cancel₀ _ (by positivity)
  rw [havg]
  constructor
  · have h1 :
        (countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric (c m) : ℝ) ≤
        (countEigenvaluesGe (Vamp.acceptOp xq) (Vamp.isPositive_acceptOp xq).isSymmetric (1 - η) :
          ℝ) := by exact_mod_cast hcnt.1
    have h2 : (countEigenvaluesGe (Vamp.acceptOp xq) (Vamp.isPositive_acceptOp xq).isSymmetric
        (1 - η) : ℝ) ≤ (2 : ℝ) ^ V.witnessLength m := by
      have := countEigenvaluesGe_le_finrank (Vamp.acceptOp xq)
        (Vamp.isPositive_acceptOp xq).isSymmetric (1 - η)
      rw [hdim] at this; exact_mod_cast this
    have hη_nn : 0 ≤ η := by positivity
    have hη_le1 : η ≤ 1 := by
      dsimp only [η]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) T]
    nlinarith
  · have h1 : (countEigenvaluesGe (Vamp.acceptOp xq) (Vamp.isPositive_acceptOp xq).isSymmetric η :
        ℝ) ≤ (countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric (s m) :
          ℝ) := by exact_mod_cast hcnt.2
    linarith

/-- Binomial sum identity linking `bernoulliTuplePMF` to `Nat.choose * p^j * (1-p)^(S-j)`. -/
theorem bernoulliTuplePMF_sum_count_eq (S : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : ℕ → Prop) [DecidablePred P] :
    ((bernoulliTuplePMF S p hp0 hp1).toOuterMeasure
      {y : Fin S → Bool | P (Finset.univ.filter fun j => y j = true).card}).toReal =
    ∑ j ∈ (Finset.range (S + 1)).filter P,
      (S.choose j : ℝ) * p ^ j * (1 - p) ^ (S - j) := by
  rw [PMF.toOuterMeasure_apply]
  have hfin : ∑' y : Fin S → Bool,
      ({y : Fin S → Bool | P (Finset.univ.filter fun j => y j = true).card}).indicator
        (bernoulliTuplePMF S p hp0 hp1) y =
      ∑ y ∈ (Finset.univ : Finset (Fin S → Bool)).filter
        (fun y => P (Finset.univ.filter fun j => y j = true).card),
        bernoulliTuplePMF S p hp0 hp1 y := by
    rw [tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hP : P (Finset.univ.filter fun j => y j = true).card <;>
      simp [Set.indicator, hP]
  rw [hfin, ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ _)]
  have hterm (y : Fin S → Bool) :
      (bernoulliTuplePMF S p hp0 hp1 y).toReal =
      p ^ (Finset.univ.filter fun j => y j = true).card *
        (1 - p) ^ (S - (Finset.univ.filter fun j => y j = true).card) := by
    simp only [bernoulliTuplePMF, PMF.ofFintype_apply]
    rw [ENNReal.toReal_prod]
    have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin S)))
      (p := fun j => y j = true)
      (f := fun j => (if y j = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)).toReal)
    rw [← hsplit]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j => y j = true),
        (if y j = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)).toReal =
        p ^ (Finset.univ.filter fun j => y j = true).card := by
      calc _ = ∏ _j ∈ Finset.univ.filter (fun j => y j = true), p := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_filter.mp hj).2, ENNReal.toReal_ofReal hp0]
        _ = _ := Finset.prod_const _
    have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬ y j = true),
        (if y j = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)).toReal =
        (1 - p) ^ (S - (Finset.univ.filter fun j => y j = true).card) := by
      have hcard : (Finset.univ.filter (fun j : Fin S => ¬ y j = true)).card =
          S - (Finset.univ.filter fun j : Fin S => y j = true).card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin S)))
          (fun j => y j = true)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        omega
      calc _ = ∏ _j ∈ Finset.univ.filter (fun j => ¬ y j = true), (1 - p) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_filter.mp hj).2, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
        _ = _ := by rw [Finset.prod_const, hcard]
    rw [h1, h2]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun y : Fin S → Bool => (Finset.univ.filter fun j => y j = true).card)
    (t := (Finset.range (S + 1)).filter P)
    (fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hy ⊢
      refine ⟨?_, hy⟩
      have hle : (Finset.univ.filter fun j : Fin S => y j = true).card ≤ S := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin S)) (fun j => y j = true)
      omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hP : P j := (Finset.mem_filter.mp hj).2
  have hfilt : (Finset.univ.filter (fun y : Fin S → Bool =>
      P (Finset.univ.filter fun i => y i = true).card)).filter
      (fun y => (Finset.univ.filter fun i => y i = true).card = j) =
      Finset.univ.filter (fun y : Fin S → Bool =>
        (Finset.univ.filter fun i => y i = true).card = j) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hP, h⟩⟩
  rw [hfilt]
  have hconst : ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool =>
        (Finset.univ.filter fun i => y i = true).card = j),
        p ^ (Finset.univ.filter fun i => y i = true).card *
          (1 - p) ^ (S - (Finset.univ.filter fun i => y i = true).card) =
      ((Finset.univ.filter (fun y : Fin S → Bool =>
        (Finset.univ.filter fun i => y i = true).card = j)).card : ℝ) *
        (p ^ j * (1 - p) ^ (S - j)) := by
    calc _ = ∑ _y ∈ Finset.univ.filter (fun y : Fin S → Bool =>
            (Finset.univ.filter fun i => y i = true).card = j),
            (p ^ j * (1 - p) ^ (S - j)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, mul_assoc]
  congr 1
  have hbij : (Finset.univ.filter (fun y : Fin S → Bool =>
      (Finset.univ.filter fun i => y i = true).card = j)).card = S.choose j := by
    have hcard_p := Finset.card_powersetCard j (Finset.univ : Finset (Fin S))
    simp only [Finset.card_univ, Fintype.card_fin] at hcard_p
    rw [← hcard_p]
    refine Finset.card_bij (fun y _ => Finset.univ.filter fun i : Fin S => y i = true)
      (fun y hy => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun y₁ _ y₂ _ heq => by
        funext i
        have hi := Finset.ext_iff.mp heq i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all)
      (fun s hs => by
        refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have : Finset.univ.filter (fun i : Fin S => i ∈ s) = s := by ext i; simp
          rw [this]; exact (Finset.mem_powersetCard.mp hs).2
        · ext i; simp)
  exact_mod_cast hbij

/-- **Validity of `quantumSampler`**: for every request `req` of length `≤ T`, the failure
probability that `quantumSampler V c s qV T req` outputs an invalid reply is at most
`1 / (12 * (T + 1))`. -/
theorem quantumSampler_valid_prob_ge (V : UniformVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) {qV : Polynomial ℕ}
    (hqV : ∀ n : ℕ, 1 / (((qV.eval n : ℕ) : ℝ) + 1) ≤ (c n : ℝ) - (s n : ℝ))
    (T : ℕ) (req : List Bool) (hreq : req.length ≤ T) :
    (quantumSampler V c s qV T req).toOuterMeasure {r | ¬ ValidReq V c s req r} ≤
      ENNReal.ofReal (1 / (12 * ((T : ℝ) + 1))) := by
  unfold quantumSampler
  by_cases hval : isValidApproxQuery req = true
  · rw [ite_eq_left hval]
    obtain ⟨⟨xq, precDen⟩, hq_eq⟩ := (isValidApproxQuery_iff req).mp hval
    subst hq_eq
    have huf := unframe_dropFrame_of_encApproxQuery (xq, precDen)
    dsimp only at huf
    have hxq_len : xq.length ≤ T := by
      have h1 : xq.length ≤ (encApproxQuery (xq, precDen)).length := by
        rw [length_encApproxQuery]; omega
      omega
    have hprec_le : precDen ≤ T := by
      have h1 : precDen ≤ (encApproxQuery (xq, precDen)).length := by
        rw [length_encApproxQuery]; omega
      omega
    set S := sampleCount T
    have hSpos : 0 < S := by dsimp only [S, sampleCount]; positivity
    set p := (ampAvgCircuit V c s qV T xq.length).acceptProb xq
    have hp := acceptProb_mem_Icc (ampAvgCircuit V c s qV T xq.length) xq
    obtain ⟨hsand_lo, hsand_hi⟩ := ampAvgCircuit_trace_sandwich V hgap hqV xq hxq_len
    simp only [huf.1, huf.2, PMF.toOuterMeasure_map_apply]
    set eps : ℝ := 1 / (8 * ((T : ℝ) + 1))
    set w := V.witnessLength xq.length
    have hgood_subset :
        (fun z : Fin S → Bool =>
          encRat (sampleEstimate w precDen T S
            (Finset.univ.filter fun j => z j = true).card)) ⁻¹'
          {r | ¬ ValidReq V c s (encApproxQuery (xq, precDen)) r} ⊆
        {z : Fin S → Bool |
          eps < |((Finset.univ.filter fun j => z j = true).card : ℝ) / (S : ℝ) - p|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      by_contra hle
      push Not at hle
      apply hz
      rw [validReq_encApproxQuery, validSharpBQPApprox_iff]
      set cnt := (Finset.univ.filter fun j => z j = true).card
      refine ⟨sampleEstimate w precDen T S cnt, rfl, sampleEstimate_den_le _ _ _ _ _, ?_⟩
      rw [isAdditiveApprox_iff]
      set estS : ℝ := ((cnt : ℝ) / (S : ℝ)) * (2 : ℝ) ^ w
      set Δ : ℝ := (1 / (4 * ((T : ℝ) + 1))) * (2 : ℝ) ^ w
      have h2w : (1 : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.one_le_pow w 2 (by omega)
      have h2w_nn : (0 : ℝ) ≤ (2 : ℝ) ^ w := by positivity
      have hmid_diff : |estS - p * (2 : ℝ) ^ w| ≤ eps * (2 : ℝ) ^ w := by
        dsimp only [estS]
        rw [← sub_mul, abs_mul, abs_of_nonneg h2w_nn]
        exact mul_le_mul_of_nonneg_right hle h2w_nn
      have hmid_lo_hi := abs_sub_le_iff.mp hmid_diff
      have hΔ_eq : Δ = eps * (2 : ℝ) ^ w + (1 / (8 * ((T : ℝ) + 1))) * (2 : ℝ) ^ w := by
        have hTne : ((T : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [Δ, eps]; field_simp [hTne]; ring
      have hlo_est :
          (countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric
            (c xq.length) : ℝ) - Δ ≤ estS := by linarith
      have hhi_est :
          estS ≤ (countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric
            (s xq.length) : ℝ) + Δ := by linarith
      have hle_ab :
          countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric (c xq.length) ≤
          countEigenvaluesGe (V.acceptOp xq) (V.isPositive_acceptOp xq).isSymmetric (s xq.length) :=
        countEigenvaluesGe_anti _ _ (le_of_lt (hgap.lt xq.length))
      by_cases hsmall : 2 ^ w < 2 * (T + 1)
      · have hΔ_lt : Δ < 1 / 2 := by
          dsimp only [Δ]
          have hR : (2 : ℝ) ^ w < 2 * ((T : ℝ) + 1) := by exact_mod_cast hsmall
          have hTpos : (0 : ℝ) < 4 * ((T : ℝ) + 1) := by positivity
          rw [one_div_mul_eq_div, div_lt_iff₀ hTpos]
          linarith
        have hmem := floor_add_half_mem_Icc hΔ_lt hlo_est hhi_est
        refine ⟨⌊estS + 1 / 2⌋₊, (mem_sharpBQPInterval).mpr hmem, ?_⟩
        unfold sampleEstimate
        rw [ite_eq_left hsmall, nat_div_eq_floor_add_half w S cnt hSpos]
        have hzero : (((⌊estS + 1 / 2⌋₊ : ℕ) : ℚ) : ℝ) - (⌊estS + 1 / 2⌋₊ : ℝ) = 0 := by
          simp
        rw [hzero, abs_zero]
        positivity
      · have hΔ_ge : 1 / 2 ≤ Δ := by
          dsimp only [Δ]
          have hR : 2 * ((T : ℝ) + 1) ≤ (2 : ℝ) ^ w := by exact_mod_cast (not_lt.mp hsmall)
          have hTpos : (0 : ℝ) < 4 * ((T : ℝ) + 1) := by positivity
          rw [one_div_mul_eq_div, le_div_iff₀ hTpos]
          linarith
        obtain ⟨y, hy, hdist⟩ := exists_mem_Icc_abs_sub_le hle_ab hΔ_ge hlo_est hhi_est
        refine ⟨y, (mem_sharpBQPInterval).mpr hy, ?_⟩
        unfold sampleEstimate
        rw [ite_eq_right hsmall]
        have hround := abs_divInt_sub_le w precDen S cnt hSpos
        have hprec_inv : (1 : ℝ) / (4 * ((T : ℝ) + 1)) ≤ 1 / (4 * ((precDen : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) (by
            have : (precDen : ℝ) ≤ (T : ℝ) := by exact_mod_cast hprec_le
            linarith)
        have hround_scaled : 1 / (2 * ((precDen : ℝ) + 1)) ≤
            (1 / (2 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := by
          nlinarith [show (0 : ℝ) < 1 / (2 * ((precDen : ℝ) + 1)) by positivity]
        have h34 : (3 : ℝ) / (4 * ((precDen : ℝ) + 1)) ≤ 1 / ((precDen : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) precDen]
        have htri : |((Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ)
              ((2 * (precDen + 1) : ℕ) : ℤ) : ℚ) : ℝ) - (y : ℝ)| ≤
            |((Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ)
              ((2 * (precDen + 1) : ℕ) : ℤ) : ℚ) : ℝ) - estS| + |estS - (y : ℝ)| := by
          calc _ = |(((Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ)
                  ((2 * (precDen + 1) : ℕ) : ℤ) : ℚ) : ℝ) - estS) + (estS - (y : ℝ))| := by
                ring_nf
            _ ≤ _ := abs_add_le _ _
        calc |((Rat.divInt (((2 * (precDen + 1) * cnt * 2 ^ w) / S : ℕ) : ℤ)
                ((2 * (precDen + 1) : ℕ) : ℤ) : ℚ) : ℝ) - (y : ℝ)|
            ≤ 1 / (2 * ((precDen : ℝ) + 1)) + Δ := by linarith [htri, hround, hdist]
          _ ≤ (1 / (2 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w +
                (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := by
              have hstep : Δ ≤ (1 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w :=
                mul_le_mul_of_nonneg_right hprec_inv h2w_nn
              linarith
          _ = (3 / (4 * ((precDen : ℝ) + 1))) * (2 : ℝ) ^ w := by
              have hne : ((precDen : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]; ring
          _ ≤ (1 / ((precDen : ℝ) + 1)) * (2 : ℝ) ^ w :=
              mul_le_mul_of_nonneg_right h34 h2w_nn
    refine ((bernoulliTuplePMF S p hp.1 hp.2).toOuterMeasure.mono hgood_subset).trans ?_
    change (bernoulliTuplePMF S p hp.1 hp.2).toOuterMeasure
        {z : Fin S → Bool | eps < |((Finset.univ.filter fun j => z j = true).card : ℝ) /
          (S : ℝ) - p|} ≤ ENNReal.ofReal (1 / (12 * ((T : ℝ) + 1)))
    have hne_top : (bernoulliTuplePMF S p hp.1 hp.2).toOuterMeasure
        {z : Fin S → Bool | eps < |((Finset.univ.filter fun j => z j = true).card : ℝ) /
          (S : ℝ) - p|} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    classical
    rw [bernoulliTuplePMF_sum_count_eq S p hp.1 hp.2 (fun k => eps < |(k : ℝ) / (S : ℝ) - p|)]
    have hcheb := binomial_chebyshev_bound_quarter hSpos hp.1 hp.2 (show 0 < eps by positivity)
    refine hcheb.trans ?_
    have hS_eq : (S : ℝ) = 192 * ((T : ℝ) + 1) ^ 3 := by
      dsimp only [S, sampleCount]; push_cast; ring
    have hTne : ((T : ℝ) + 1) ≠ 0 := by positivity
    rw [hS_eq]
    dsimp only [eps]
    have heq : 1 / (4 * (192 * ((T : ℝ) + 1) ^ 3) * (1 / (8 * ((T : ℝ) + 1))) ^ 2) =
        1 / (12 * ((T : ℝ) + 1)) := by
      field_simp [hTne]; ring
    linarith
  · rw [ite_eq_right hval, PMF.toOuterMeasure_pure_apply]
    have hvalid : ValidReq V c s req [] := fun q hq => by
      exfalso; exact hval ((isValidApproxQuery_iff req).mpr ⟨q, hq⟩)
    simp [hvalid]

end QuantumSampler

end Papers.arxiv_2411_02602
