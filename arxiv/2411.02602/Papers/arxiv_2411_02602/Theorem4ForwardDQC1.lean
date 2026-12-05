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
public import Papers.arxiv_2411_02602.AffineShift
public import Papers.arxiv_2411_02602.Lemma1
public import Papers.arxiv_2411_02602.Theorem1BQP
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
public import Cslib.Foundations.Data.Nat.PolynomialBound

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4 (Forward Inclusions `DQC₁ ⊆ P^A ⊆ BPP^A`, `BPP^{DQC₁} ⊆ BPP^A`) and Uniform-Model Note

This module establishes the forward direction of Theorem 4 of Rhodes, Slezak, Chowdhury, and Subaşı
(`arXiv:2411.02602`, Section 4.1, `main.tex:443-478`), together with the reusable deterministic
oracle reduction combinator `PromiseBPPWithOracle_of_detHandler` and a rigorous demonstration of why
the `O(log |x|)`-ancilla `#BQP` oracle in Theorem 4 must use input-generated circuits `D^{(x)}`
(`main.tex:407, 443`) rather than uniform verifier circuits `V^{(n)}` (`main.tex:229`):

1. **Reusable deterministic oracle reduction (`PromiseBPPWithOracle_of_detHandler`)**: lifts any
   strict oracle PPT deterministic query simulator with polynomially bounded reply lengths to an
   inclusion `PromiseBPPWithOracle enc encQ₁ Valid₁ ⊆ PromiseBPPWithOracle enc encQ₂ Valid₂` via
   `Cslib.Probability.OpenOracleSimulation.isOraclePPTOn_run`.
2. **Log-ancilla-preserving dyadic-shift bound (`dyadicExp_log_bound`,
   `shiftAffineDQC1_dyadicExp_isLogAncilla`)**: specializes `Lemma1`'s `shiftAffineDQC1` to
   `k = dyadicExp q`, adding `O(log |x|)` pure ancillas.
3. **Theorem 4 forward inclusions**:
   * `theorem4_DQC1_subset_P_oracle`: `PromiseDQC1 ⊆ ⋃_{D log-ancilla} P^A`
   * `theorem4_DQC1_subset_BPP_oracle`: `PromiseDQC1 ⊆ ⋃_{D log-ancilla} BPP^A`
   * `theorem4_BPP_DQC1_subset_BPP_oracle`: `PromiseBPPWithDQC1 ⊆ ⋃_{D log-ancilla} BPP^A`
4. **Uniform-verifier padding phenomenon (`theorem4_literal_V_oracle_contains_BQP`)**: every
   problem in `PromiseBQP` is decided in `P^A ⊆ BPP^A` with a single query to a uniform verifier
   `V_pad` using `0` witness qubits and `0` ancilla qubits on all inputs of length `≥ 1` (at most
   `1` ancilla everywhere), confirming why `main.tex:443` switches to input-generated `D^{(x)}`.

## Main definitions

* `Papers.arxiv_2411_02602.padDQC1`
* `Papers.arxiv_2411_02602.detSimDQC1Trace`

## Main results

* `Papers.arxiv_2411_02602.PromiseBPPWithOracle_of_detHandler`
* `Papers.arxiv_2411_02602.shiftAffineDQC1_dyadicExp_isLogAncilla`
* `Papers.arxiv_2411_02602.theorem4_DQC1_subset_P_oracle`
* `Papers.arxiv_2411_02602.theorem4_DQC1_subset_BPP_oracle`
* `Papers.arxiv_2411_02602.theorem4_BPP_DQC1_subset_BPP_oracle`
* `Papers.arxiv_2411_02602.theorem4_literal_V_oracle_contains_BQP`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability GateCode
open Turing Turing.MultiTapeMachine Turing.MultiTapeTM

/-! ### Part 1: Reusable Deterministic Oracle Reduction for `PromiseBPPWithOracle` -/

section DeterministicOracleReduction

private theorem run_interpret_stateless_unit {γ : Type}
    (h : Unit × List Bool → WordOracleComp Unit (List Bool)) (prog : WordOracleComp Unit γ) :
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (fun req _ => (fun w => (w, ())) <$> h req))
      prog).run () =
    (fun a => (a, ())) <$>
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) h) prog := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, map_pure]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_query, StateT.run_bind, map_bind]
    cases q with
    | inl n =>
      rw [OracleComp.sumHandler_inl, OracleComp.sumHandler_inl]
      change (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun a => pure (a, ())) >>= _ = _
      rw [bind_assoc]
      congr 1; funext i; rw [pure_bind]; exact ih i
    | inr q =>
      rw [OracleComp.sumHandler_inr, OracleComp.sumHandler_inr]
      change ((fun w => (w, ())) <$> h q) >>= _ = _
      rw [map_eq_pure_bind, bind_assoc]
      congr 1; funext w; rw [pure_bind]; exact ih w

private theorem runWith_interpret_query_unit {β : Type} (O : Unit × List Bool → List Bool)
    (p : WordQueryComp Unit β) :
    ProbOracleComp.runWith (fun q => StateT.pure (O q))
      (OracleComp.interpret ProbOracleComp.query p) () =
      PMF.pure (OracleComp.interpret (m := Id) O p, ()) := by
  have hmap := evalWordOracleComp_interpret_query O p
  have hpair : (fun x : β × Unit => (x.1, ())) = id := by funext ⟨a, u⟩; cases u; rfl
  calc ProbOracleComp.runWith (fun q => StateT.pure (O q))
          (OracleComp.interpret ProbOracleComp.query p) ()
      = (ProbOracleComp.runWith (fun q => StateT.pure (O q))
          (OracleComp.interpret ProbOracleComp.query p) ()).map (fun x => (x.1, ())) := by
        rw [hpair, PMF.map_id]
    _ = ((ProbOracleComp.runWith (fun q => StateT.pure (O q))
          (OracleComp.interpret ProbOracleComp.query p) ()).map Prod.fst).map (fun a => (a, ())) :=
        by rw [PMF.map_comp]; rfl
    _ = (PMF.pure (OracleComp.interpret (m := Id) O p)).map (fun a => (a, ())) :=
        congrArg (PMF.map fun a => (a, ())) hmap
    _ = PMF.pure (OracleComp.interpret (m := Id) O p, ()) := PMF.pure_map _ _

/-- **Reusable deterministic oracle reduction**: any strict oracle PPT deterministic query
simulator `detSim` with polynomially bounded reply lengths that transforms admissible `Valid₂`
oracles into admissible `Valid₁` oracles witnesses
`PromiseBPPWithOracle enc encQ₁ Valid₁ ⊆ PromiseBPPWithOracle enc encQ₂ Valid₂`. -/
theorem PromiseBPPWithOracle_of_detHandler {α Q₁ Q₂ : Type}
    {enc : α ↪ List Bool} {encQ₁ : Q₁ ↪ List Bool} {encQ₂ : Q₂ ↪ List Bool}
    {Valid₁ : Q₁ → List Bool → Prop} {Valid₂ : Q₂ → List Bool → Prop}
    (detSim : List Bool → WordQueryComp Unit (List Bool))
    (hPPT : IsOraclePPTOn encBits encBits
      (fun req => OracleComp.interpret ProbOracleComp.query (detSim req)))
    {res : ℕ → ℕ} (hres : PolynomiallyBounded res)
    (hlen : ∀ req, ∀ w ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (detSim req)), w.length ≤ res req.length)
    (hval : ∀ O : Unit × List Bool → List Bool, AdmissibleOracle encQ₂ Valid₂ O →
      ∀ q : Q₁, Valid₁ q (Id.run (OracleComp.interpret (m := Id) O (detSim (encQ₁ q))))) :
    PromiseBPPWithOracle enc encQ₁ Valid₁ ⊆ PromiseBPPWithOracle enc encQ₂ Valid₂ := by
  intro Q hQ
  rw [mem_PromiseBPPWithOracle] at hQ ⊢
  obtain ⟨M, hM_ppt, hM_corr⟩ := hQ
  obtain ⟨_, k, Control, hfinC, machine, c, d, hmach⟩ := hM_ppt
  obtain ⟨cr, dr, hcr⟩ := polynomiallyBounded_iff_le.mp hres
  have hword : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlen_a : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary :=
    ComputableInPolyTime.length_bits.comp hword
  have hcount : ComputableInPolyTime (fun a : α => c * ((enc a).length + 1) ^ d) enc encUnary := by
    have hadd : ComputableInPolyTime (fun a : α => (enc a).length + 1) enc encUnary :=
      ComputableInPolyTime.unary_add' hlen_a (ComputableInPolyTime.const 1)
    have hpow : ∀ e : ℕ,
        ComputableInPolyTime (fun a : α => ((enc a).length + 1) ^ e) enc encUnary :=
      fun e => by
        induction e with
        | zero => simpa using ComputableInPolyTime.const (encIn := enc) (encOut := encUnary) 1
        | succ e ih => simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih hadd
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c) (hpow d)
  let hSim : Unit × List Bool → WordOracleComp Unit (List Bool) :=
    fun req => OracleComp.interpret ProbOracleComp.query (detSim req.2)
  let handler : α → Unit × List Bool → Unit → WordOracleComp Unit (List Bool × Unit) :=
    fun _ req _ => (fun w => (w, ())) <$> hSim req
  have hhandler : IsOraclePPTOn
      (encPair enc (encPair (encPair encUnit encBits) encUnit))
      (encPair encBits encUnit)
      (fun ⟨caller, request, state⟩ => handler caller request state) := by
    have hproj : ComputableInPolyTime
        (fun p : α × ((Unit × List Bool) × Unit) => p.2.1.2)
        (encPair enc (encPair (encPair encUnit encBits) encUnit)) encBits :=
      ((ComputableInPolyTime.snd encUnit encBits).comp
        (ComputableInPolyTime.fst (encPair encUnit encBits) encUnit)).comp
        (ComputableInPolyTime.snd enc (encPair (encPair encUnit encBits) encUnit))
    have h1 := hPPT.preprocess hproj
    have hpair : ComputableInPolyTime (fun w : List Bool => (w, ())) encBits
        (encPair encBits encUnit) :=
      ComputableInPolyTime.id'.prod (ComputableInPolyTime.const ())
    exact h1.map hpair
  let resources : ℕ → ℕ := fun n => cr * (n + 1) ^ dr
  have hresources : PolynomiallyBounded resources :=
    polynomiallyBounded_iff_le.mpr ⟨cr, dr, fun _ => le_rfl⟩
  have hrun := OpenOracleSimulation.isOraclePPTOn_run
    (input := enc) (operationEncoding := encUnit) (stateEncoding := encUnit)
    (handler := handler)
    machine hword hcount hhandler (ComputableInPolyTime.const ()) (fun _ _ => True)
    (fun _ => trivial) hresources (fun a req _ _ result hmem => by
      simp only [handler, OracleComp.support, OracleComp.supportWith_map, Set.mem_image] at hmem
      obtain ⟨w, hw, rfl⟩ := hmem
      refine ⟨trivial, ?_, by simp⟩
      have h1 : w.length ≤ res req.2.length := hlen req.2 w hw
      have h2 : res req.2.length ≤ cr * (req.2.length + 1) ^ dr := hcr req.2.length
      have h3 : cr * (req.2.length + 1) ^ dr ≤ cr * ((enc a).length + req.2.length + 1) ^ dr :=
        Nat.mul_le_mul_left cr (Nat.pow_le_pow_left (by omega) dr)
      exact h1.trans (h2.trans h3))
  have hdec : ComputableInPolyTime (fun p : List Bool × Unit => p.1.getD 0 false)
      (encPair encBits encUnit) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encUnit)
      (ComputableInPolyTime.const 0) false
  let M' : α → WordOracleComp Unit Bool := fun a =>
    (fun p : List Bool × Unit => p.1.getD 0 false) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (handler a))
        (machine.runOracle (c * ((enc a).length + 1) ^ d) (enc a))).run ()
  refine ⟨M', hrun.map hdec, fun O₂ hO₂ => ?_⟩
  let O_sim : Unit × List Bool → List Bool :=
    fun q => Id.run (OracleComp.interpret (m := Id) O₂ (detSim q.2))
  have hO_sim : AdmissibleOracle encQ₁ Valid₁ O_sim :=
    admissibleOracle_iff.mpr fun q => hval O₂ hO₂ q
  have heval (a : α) : evalWordOracleComp O₂ (M' a) = evalWordOracleComp O_sim (M a) := by
    rw [evalWordOracleComp_eq, evalWordOracleComp_eq]
    dsimp only [M', handler]
    rw [run_interpret_stateless_unit hSim, Functor.map_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_interpret_sumHandler]
    have horacle_eq :
        (fun q => ProbOracleComp.runWith (fun q' => StateT.pure (σ := Unit) (O₂ q')) (hSim q)) =
        (fun q => StateT.pure (σ := Unit) (O_sim q)) := by
      funext q u
      cases u
      exact runWith_interpret_query_unit O₂ (detSim q.2)
    rw [horacle_eq, ← hmach a Unit (fun q => StateT.pure (O_sim q)) (),
      ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
    congr 1
  obtain ⟨hyes, hno⟩ := hM_corr O_sim hO_sim
  exact ⟨fun a ha => by rw [heval a]; exact hyes a ha,
         fun a ha => by rw [heval a]; exact hno a ha⟩

end DeterministicOracleReduction

/-! ### Part 2: `InputGeneratedCircuitFamily` Operator Bounds & Dyadic-Shift Log-Ancilla Lemma -/

section InputGeneratedBounds

theorem inputGenerated_acceptMap_apply (D : InputGeneratedCircuitFamily) (x : List Bool)
    (ψ : Qubits (D.witnessLength x)) :
    D.acceptMap x ψ =
      restrictOutcomes (accepting (D.width x))
        (Circuit.eval (Circuit.ofCodes (D.width x) (D.gates x))
          (embedState (D.witnessQubits x) (fun _ => false) ψ)) :=
  D.acceptMap_eq x ψ

theorem inputGenerated_inner_acceptOp (D : InputGeneratedCircuitFamily) (x : List Bool)
    (ψk ψi : Qubits (D.witnessLength x)) :
    inner ℂ ψk (D.acceptOp x ψi) = inner ℂ (D.acceptMap x ψk) (D.acceptMap x ψi) :=
  D.inner_acceptOp x ψk ψi

theorem inputGenerated_re_inner_acceptOp_le_one (D : InputGeneratedCircuitFamily) (x : List Bool)
    (ψ : Qubits (D.witnessLength x)) (hψ : ‖ψ‖ = 1) :
    RCLike.re (inner ℂ ψ (D.acceptOp x ψ)) ≤ 1 := by
  rw [D.re_inner_acceptOp, D.acceptMap_eq, norm_restrictOutcomes_sq]
  set φ := Circuit.eval (Circuit.ofCodes (D.width x) (D.gates x))
    (embedState (D.witnessQubits x) (fun _ => false) ψ)
  have hunit : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [(Circuit.eval _).norm_map, (embedState _ _).norm_map, hψ]
  calc measureProb φ (accepting (D.width x))
      = ∑ y ∈ accepting (D.width x), ‖φ.ofLp y‖ ^ 2 := rfl
    _ ≤ ∑ y : Fin (D.width x) → Bool, ‖φ.ofLp y‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ‖φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq φ).symm
    _ = 1 := by rw [hunit]; norm_num

theorem inputGenerated_normTrace_mem_Icc (D : InputGeneratedCircuitFamily) (x : List Bool) :
    0 ≤ D.normTrace x ∧ D.normTrace x ≤ 1 := by
  rw [InputGeneratedCircuitFamily.normTrace_eq]
  have hpos := D.isPositive_acceptOp x
  have hS := hpos.isSymmetric
  have hsum : RCLike.re (LinearMap.trace ℂ _ (D.acceptOp x)) = ∑ i, hS.eigenvalues rfl i := by
    simpa using hS.re_trace_pow_eq_sum_eigenvalues rfl 1
  rw [hsum]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => hpos.nonneg_eigenvalues rfl i) (by positivity)
  · rw [div_le_one (by positivity)]
    calc ∑ i, hS.eigenvalues rfl i
        ≤ ∑ _i : Fin (Module.finrank ℂ (Qubits (D.witnessLength x))), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hS.eigenvalues_eq_re_inner rfl i]
          exact inputGenerated_re_inner_acceptOp_le_one D x _
            ((hS.eigenvectorBasis rfl).norm_eq_one i)
      _ = (2 : ℝ) ^ D.witnessLength x := by simp [Qubits]

/-- Logarithmic bound `dyadicExp q n ≤ C * (Nat.log 2 (n + 1) + 1)` for every polynomial `q`. -/
theorem dyadicExp_log_bound (q : Polynomial ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, dyadicExp q n ≤ C * (Nat.log 2 (n + 1) + 1) := by
  let S : ℕ := q.sum fun _ c => c
  let deg : ℕ := q.natDegree
  refine ⟨16 * S + 16 + deg, fun n => ?_⟩
  set L : ℕ := Nat.log 2 (n + 1) + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hn_lt : n + 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 1)
  have hq_le : q.eval n ≤ S * (n + 1) ^ deg := by
    rw [Polynomial.eval_eq_sum]
    dsimp only [S, Polynomial.sum]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ deg := Polynomial.le_natDegree_of_mem_supp i hi
    have hpow : n ^ i ≤ (n + 1) ^ deg :=
      (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) hi_le)
    exact Nat.mul_le_mul_left _ hpow
  have harg : 2 ^ dyadicExp q n ≤ 2 ^ ((16 * S + 16 + deg) * L) := by
    have h1 : 16 * (q.eval n + 1) ≤ (16 * S + 16) * (n + 1) ^ deg := by
      have hpow1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : 16 * S + 16 ≤ 2 ^ (16 * S + 16) := Nat.lt_two_pow_self.le
    have h3 : (n + 1) ^ deg ≤ (2 ^ L) ^ deg := Nat.pow_le_pow_left hn_lt.le deg
    have h4 : (2 ^ L) ^ deg = 2 ^ (deg * L) := by rw [← pow_mul, mul_comm]
    have h5 : 16 * S + 16 + deg * L ≤ (16 * S + 16 + deg) * L := by
      rw [Nat.add_mul]
      have : 16 * S + 16 ≤ (16 * S + 16) * L := Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc 2 ^ dyadicExp q n
        ≤ 16 * (q.eval n + 1) := two_pow_dyadicExp_le q n
      _ ≤ (16 * S + 16) * (n + 1) ^ deg := h1
      _ ≤ 2 ^ (16 * S + 16) * (2 ^ L) ^ deg := Nat.mul_le_mul h2 h3
      _ = 2 ^ (16 * S + 16 + deg * L) := by rw [h4, ← pow_add]
      _ ≤ 2 ^ ((16 * S + 16 + deg) * L) := Nat.pow_le_pow_right (by omega) h5
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp harg

/-- `shiftAffineDQC1 D (dyadicExp q) _` preserves the `O(log |z|)` ancilla bound `IsLogAncilla`. -/
theorem shiftAffineDQC1_dyadicExp_isLogAncilla {D : InputGeneratedCircuitFamily}
    (hlog : D.IsLogAncilla) (q : Polynomial ℕ) :
    (shiftAffineDQC1 D (dyadicExp q) (computableInPolyTime_dyadicExp q)).IsLogAncilla :=
  shiftAffineDQC1_isLogAncilla D (computableInPolyTime_dyadicExp q) hlog (dyadicExp_log_bound q)

end InputGeneratedBounds

/-! ### Part 3: Theorem 4 Forward Inclusions (`DQC₁ ⊆ P^A ⊆ BPP^A`, `BPP^{DQC₁} ⊆ BPP^A`) -/

section Theorem4Forward

private theorem shiftAffineDQC1_valid_spec (D : InputGeneratedCircuitFamily) (q : Polynomial ℕ)
    (x : List Bool) (i : ℕ) (hi : i ∈ Finset.Icc 1 (2 ^ dyadicExp q x.length - 1))
    (reply : List Bool)
    (hv : ValidLogAncillaApprox
      (shiftAffineDQC1 D (dyadicExp q) (computableInPolyTime_dyadicExp q))
      (fun _ => (1 / 2 : ℚ)) (shiftAffineGapS q)
      (shiftAffineInput (dyadicExp q) x i, 2 ^ dyadicExp q x.length - 1) reply) :
    ∃ est : ℚ,
      reply = encRat est ∧
      (encRat est).length ≤ 2 * D.witnessLength x + 3 * (2 ^ dyadicExp q x.length - 1) + 16 ∧
      ∃ y : ℕ,
        countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric
          (((2 ^ dyadicExp q x.length - i : ℕ) : ℝ) / ((2 ^ dyadicExp q x.length : ℕ) : ℝ)) ≤ y ∧
        y ≤ countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric
          (((2 ^ dyadicExp q x.length - i : ℕ) : ℝ) / ((2 ^ dyadicExp q x.length : ℕ) : ℝ) -
            1 / (4 * ((2 ^ dyadicExp q x.length : ℕ) : ℝ))) ∧
        |(est : ℝ) - (y : ℝ)| ≤
          (1 / ((2 ^ dyadicExp q x.length : ℕ) : ℝ)) * (2 : ℝ) ^ D.witnessLength x := by
  let k := dyadicExp q
  have hk := computableInPolyTime_dyadicExp q
  have hmono := dyadicExp_monotone q
  let D' := shiftAffineDQC1 D k hk
  have hlen := length_encRat_validLogAncillaApprox_le hv
  rw [shiftAffineDQC1_witnessLength D hk hmono x i] at hlen
  rw [validLogAncillaApprox_iff] at hv
  obtain ⟨est, rfl, _, y, hy, hdist⟩ := hv
  rw [InputGeneratedCircuitFamily.mem_sharpBQPInterval] at hy
  rw [shiftAffineDQC1_witnessLength D hk hmono x i] at hdist
  set M := 2 ^ k x.length
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hi_lt : i < M := by simp only [Finset.mem_Icc] at hi; omega
  have hMcast : (2 : ℝ) ^ dyadicExp q x.length = (M : ℝ) := by dsimp only [M, k]; push_cast; rfl
  have hshift_c : countEigenvaluesGe (D'.acceptOp (shiftAffineInput k x i))
      (D'.isPositive_acceptOp _).isSymmetric ((1 / 2 : ℚ) : ℝ) =
      countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric
        (((M - i : ℕ) : ℝ) / (M : ℝ)) := by
    have hEq := countEigenvaluesGe_shiftAffineDQC1 D hk hmono x hi_lt
      (((M - i : ℕ) : ℝ) / (M : ℝ))
    have hval : (1 / 2 : ℝ) * (((M - i : ℕ) : ℝ) / (M : ℝ)) +
        (i : ℝ) / (2 * (2 : ℝ) ^ dyadicExp q x.length) = ((1 / 2 : ℚ) : ℝ) := by
      have hsub : ((M - i : ℕ) : ℝ) = (M : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      rw [hsub, hMcast]; push_cast; field_simp [hMpos.ne']; ring
    dsimp only at hEq; rw [hval] at hEq; exact hEq
  have hshift_s : countEigenvaluesGe (D'.acceptOp (shiftAffineInput k x i))
      (D'.isPositive_acceptOp _).isSymmetric (shiftAffineGapS q (shiftAffineInput k x i).length) =
      countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric
        (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) := by
    have hEq := countEigenvaluesGe_shiftAffineDQC1 D hk hmono x hi_lt
      (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ)))
    have hval : (1 / 2 : ℝ) * (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) +
        (i : ℝ) / (2 * (2 : ℝ) ^ dyadicExp q x.length) =
        (shiftAffineGapS q (shiftAffineInput k x i).length : ℝ) := by
      rw [length_shiftAffineInput, shiftAffineGapS_apply]
      have hsub : ((M - i : ℕ) : ℝ) = (M : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      rw [hsub]; push_cast; rw [hMcast]; field_simp [hMpos.ne']; ring
    dsimp only at hEq; rw [hval] at hEq; exact hEq
  rw [hshift_c, hshift_s] at hy
  have hprec_cast : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hM1
  rw [hprec_cast] at hdist
  exact ⟨est, rfl, hlen, y, hy.1, hy.2, hdist⟩

/-- **Theorem 4 forward (`DQC₁ ⊆ ⋃ P^A`, `main.tex:443-478`)**: every promise problem in
`PromiseDQC1 enc` is decided in deterministic polynomial time with an additive-error counting
oracle for a log-ancilla input-generated circuit family `D'`. -/
theorem theorem4_DQC1_subset_P_oracle {α : Type} {enc : α ↪ List Bool} :
    PromiseDQC1 enc ⊆
      ⋃ (D : InputGeneratedCircuitFamily) (_ : D.IsLogAncilla) (c : ℕ → ℚ) (s : ℕ → ℚ)
        (_ : HasInversePolyGap c s),
        PromisePWithOracle enc encApproxQuery (ValidLogAncillaApprox D c s) := by
  intro Q hQ
  rw [mem_PromiseDQC1] at hQ
  obtain ⟨c, s, D, hgap, hlog, hdec⟩ := hQ
  obtain ⟨q, hq⟩ := hgap.exists_gap
  let D' := shiftAffineDQC1 D (dyadicExp q) (computableInPolyTime_dyadicExp q)
  simp only [Set.mem_iUnion]
  refine ⟨D', shiftAffineDQC1_dyadicExp_isLogAncilla hlog q, fun _ => (1 / 2 : ℚ),
    shiftAffineGapS q, hasInversePolyGap_shiftAffine q, ?_⟩
  exact telescopingDecisionProg_mem_PromisePWithOracle hgap hq
    D.witnessLength D.computableInPolyTime_witnessLength
    D.acceptOp D.isPositive_acceptOp
    (fun x ψ hψ => inputGenerated_re_inner_acceptOp_le_one D x ψ hψ)
    (fun a => ⟨fun ha => by simpa [InputGeneratedCircuitFamily.normTrace_eq] using (hdec a).1 ha,
      fun ha => by simpa [InputGeneratedCircuitFamily.normTrace_eq] using (hdec a).2 ha⟩)
    (fun x i hi reply hv => shiftAffineDQC1_valid_spec D q x i hi reply hv)

/-- **Theorem 4 forward (`DQC₁ ⊆ ⋃ BPP^A`)**: immediate corollary via `P^A ⊆ BPP^A`. -/
theorem theorem4_DQC1_subset_BPP_oracle {α : Type} {enc : α ↪ List Bool} :
    PromiseDQC1 enc ⊆
      ⋃ (D : InputGeneratedCircuitFamily) (_ : D.IsLogAncilla) (c : ℕ → ℚ) (s : ℕ → ℚ)
        (_ : HasInversePolyGap c s),
        PromiseBPPWithOracle enc encApproxQuery (ValidLogAncillaApprox D c s) := by
  intro Q hQ
  have hP := theorem4_DQC1_subset_P_oracle hQ
  simp only [Set.mem_iUnion] at hP ⊢
  obtain ⟨D, hlog, c, s, hgap, hmem⟩ := hP
  exact ⟨D, hlog, c, s, hgap, PromisePWithOracle_subset_PromiseBPPWithOracle hmem⟩

/-- Unframed wrapper `padDQC1 D`: runs `D` on `unframe z` so a framed precision query
`encApproxQuery (x, precDen)` preserves `D.normTrace x` while exposing `precDen ≤ z.length`. -/
@[expose] def padDQC1 (D : InputGeneratedCircuitFamily) : InputGeneratedCircuitFamily where
  width z := D.width (unframe z)
  witnessLength z := D.witnessLength (unframe z)
  gates z := D.gates (unframe z)
  computableInPolyTime_width := D.computableInPolyTime_width.comp ComputableInPolyTime.unframe
  computableInPolyTime_witnessLength :=
    D.computableInPolyTime_witnessLength.comp ComputableInPolyTime.unframe
  computableInPolyTime_gates := D.computableInPolyTime_gates.comp ComputableInPolyTime.unframe
  witnessLength_le_width z := D.witnessLength_le_width (unframe z)
  width_pos z := D.width_pos (unframe z)
  wellFormed z := D.wellFormed (unframe z)

theorem padDQC1_isLogAncilla {D : InputGeneratedCircuitFamily} (hlog : D.IsLogAncilla) :
    (padDQC1 D).IsLogAncilla := by
  rw [InputGeneratedCircuitFamily.isLogAncilla_iff] at hlog ⊢
  obtain ⟨C, hC⟩ := hlog
  refine ⟨C, fun z => (hC (unframe z)).trans (Nat.mul_le_mul_left C ?_)⟩
  have h1 := length_unframe_le z
  have h2 := Nat.log_mono_right (b := 2) (show (unframe z).length + 1 ≤ z.length + 1 by omega)
  omega

private theorem padDQC1_acceptOp (D : InputGeneratedCircuitFamily) (z : List Bool) :
    (padDQC1 D).acceptOp z = D.acceptOp (unframe z) := by
  have hmap (ψ : Qubits (D.witnessLength (unframe z))) :
      (padDQC1 D).acceptMap z ψ = D.acceptMap (unframe z) ψ :=
    ((padDQC1 D).acceptMap_eq z ψ).trans (D.acceptMap_eq (unframe z) ψ).symm
  refine LinearMap.ext fun ψi => ext_inner_left ℂ fun ψk => ?_
  exact ((padDQC1 D).inner_acceptOp z ψk ψi).trans
    ((congrArg₂ (inner ℂ) (hmap ψk) (hmap ψi)).trans
      (D.inner_acceptOp (unframe z) ψk ψi).symm)

/-- Deterministic polynomial-time oracle simulator turning an additive-error counting oracle for
`shiftAffineDQC1 (padDQC1 D) (dyadicExp (X + 1))` into a `ValidDQC1Trace D` normalized-trace
oracle. -/
@[expose] noncomputable def detSimDQC1Trace (D : InputGeneratedCircuitFamily) (req : List Bool) :
    WordQueryComp Unit (List Bool) :=
  do
    let est ← telescopingTraceProg (dyadicExp (Polynomial.X + 1)) (padDQC1 D).witnessLength req
    let precDen := (dropFrame req).length
    let scale : ℕ := 2 * (precDen + 1)
    let raw : ℤ := Rat.floor ((scale : ℚ) * est)
    let clamped : ℤ := if raw < 0 then 0 else if (scale : ℤ) < raw then (scale : ℤ) else raw
    pure (encRat (Rat.divInt clamped (scale : ℤ)))

private theorem den_divInt_le (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (Rat.divInt a (b : ℤ)).den ≤ b := by
  set q := Rat.divInt a (b : ℤ)
  have hq : (q : ℚ) = (a : ℚ) / (b : ℚ) := by simp [q, Rat.divInt_eq_div]
  have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).trans hq
    have h2 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hb0, hd0] at h1; linarith
    exact_mod_cast h2
  have hdvd : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
  have hnat : q.den ∣ q.num.natAbs * b := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul] using h1
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  exact Nat.le_of_dvd hb (hcop.dvd_of_dvd_mul_left hnat)

/-- **Theorem 4 forward (`BPP^{DQC₁} ⊆ ⋃ BPP^A`)**: every problem in `PromiseBPPWithDQC1 enc` is
decided in `PromiseBPPWithOracle` relative to an additive-error counting oracle for a log-ancilla
input-generated circuit family `D'`. -/
theorem theorem4_BPP_DQC1_subset_BPP_oracle {α : Type} {enc : α ↪ List Bool} :
    PromiseBPPWithDQC1 enc ⊆
      ⋃ (D : InputGeneratedCircuitFamily) (_ : D.IsLogAncilla) (c : ℕ → ℚ) (s : ℕ → ℚ)
        (_ : HasInversePolyGap c s),
        PromiseBPPWithOracle enc encApproxQuery (ValidLogAncillaApprox D c s) := by
  intro Q hQ
  rw [mem_PromiseBPPWithDQC1] at hQ
  obtain ⟨D, hlog, hQB⟩ := hQ
  let qP : Polynomial ℕ := Polynomial.X + 1
  let Dpad := padDQC1 D
  let D' := shiftAffineDQC1 Dpad (dyadicExp qP) (computableInPolyTime_dyadicExp qP)
  simp only [Set.mem_iUnion]
  refine ⟨D', shiftAffineDQC1_dyadicExp_isLogAncilla (padDQC1_isLogAncilla hlog) qP,
    fun _ => (1 / 2 : ℚ), shiftAffineGapS qP, hasInversePolyGap_shiftAffine qP, ?_⟩
  have htrace_ppt : IsOraclePPTOn encBits encRat
      (fun req => OracleComp.interpret ProbOracleComp.query
        (telescopingTraceProg (dyadicExp qP) Dpad.witnessLength req)) :=
    isOraclePPTOn_telescopingTraceProg (computableInPolyTime_dyadicExp qP)
      (computableInPolyTime_two_pow_dyadicExp qP) Dpad.computableInPolyTime_witnessLength
  have hpost : ComputableInPolyTime
      (fun p : List Bool × ℚ =>
        let precDen := (dropFrame p.1).length
        let scale : ℕ := 2 * (precDen + 1)
        let raw : ℤ := Rat.floor ((scale : ℚ) * p.2)
        let clamped : ℤ := if raw < 0 then 0 else if (scale : ℤ) < raw then (scale : ℤ) else raw
        encRat (Rat.divInt clamped (scale : ℤ)))
      (encPair encBits encRat) encBits := by
    have hp1 := ComputableInPolyTime.fst encBits encRat
    have hp2 := ComputableInPolyTime.snd encBits encRat
    have hprec : ComputableInPolyTime (fun p : List Bool × ℚ => (dropFrame p.1).length)
        (encPair encBits encRat) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.dropFrame.comp hp1)
    have hscale : ComputableInPolyTime (fun p : List Bool × ℚ => 2 * ((dropFrame p.1).length + 1))
        (encPair encBits encRat) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' hprec (ComputableInPolyTime.const 1))
    have hscale_bin := ComputableInPolyTime.unary_to_binary.comp hscale
    have hscale_Q := ComputableInPolyTime.rat_natCast.comp hscale_bin
    have hscale_Z := ComputableInPolyTime.intBin_natCast.comp hscale_bin
    have hraw : ComputableInPolyTime
        (fun p : List Bool × ℚ => Rat.floor (((2 * ((dropFrame p.1).length + 1) : ℕ) : ℚ) * p.2))
        (encPair encBits encRat) encIntBin :=
      ComputableInPolyTime.rat_floor' (ComputableInPolyTime.rat_mul' hscale_Q hp2)
    have hlt0 := ComputableInPolyTime.intBin_lt' hraw (ComputableInPolyTime.const (0 : ℤ))
    have hltS := ComputableInPolyTime.intBin_lt' hscale_Z hraw
    have hclamp : ComputableInPolyTime
        (fun p : List Bool × ℚ =>
          let scale : ℕ := 2 * ((dropFrame p.1).length + 1)
          let raw : ℤ := Rat.floor ((scale : ℚ) * p.2)
          if raw < 0 then (0 : ℤ) else if (scale : ℤ) < raw then (scale : ℤ) else raw)
        (encPair encBits encRat) encIntBin := by
      simpa only [decide_eq_true_eq, Function.comp_def] using
        ComputableInPolyTime.ite hlt0 (ComputableInPolyTime.const (0 : ℤ))
          (ComputableInPolyTime.ite hltS hscale_Z hraw)
    have hrat := ComputableInPolyTime.rat_divInt' hclamp hscale_Z
    exact ComputableInPolyTime.encoding_comp (output := encRat) hrat
  have hsim_ppt : IsOraclePPTOn encBits encBits
      (fun req => OracleComp.interpret ProbOracleComp.query (detSimDQC1Trace D req)) := by
    have hmap := htrace_ppt.map_with
      (f := fun (req : List Bool) (est : ℚ) =>
        let precDen := (dropFrame req).length
        let scale : ℕ := 2 * (precDen + 1)
        let raw : ℤ := Rat.floor ((scale : ℚ) * est)
        let clamped : ℤ := if raw < 0 then 0 else if (scale : ℤ) < raw then (scale : ℤ) else raw
        encRat (Rat.divInt clamped (scale : ℤ))) hpost
    convert hmap using 1
    funext req
    simp only [detSimDQC1Trace, qP, Dpad, OracleComp.interpret_bind, OracleComp.interpret_pure,
      map_eq_bind_pure_comp, Function.comp_def]
  have hres_poly : PolynomiallyBounded (fun n => 3 * n + 16) :=
    polynomiallyBounded_iff_le.mpr ⟨16, 1, fun n => by simp; omega⟩
  refine PromiseBPPWithOracle_of_detHandler (detSimDQC1Trace D) hsim_ppt hres_poly
    (fun req w hw => ?_) (fun O hO ⟨x, precDen⟩ => ?_) hQB
  · simp only [detSimDQC1Trace, OracleComp.support, OracleComp.interpret_bind,
      OracleComp.interpret_pure, OracleComp.supportWith_bind, OracleComp.supportWith_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨est, _, rfl⟩ := hw
    set pd := (dropFrame req).length
    set scale : ℕ := 2 * (pd + 1)
    set raw : ℤ := Rat.floor ((scale : ℚ) * est)
    set clamped : ℤ := if raw < 0 then 0 else if (scale : ℤ) < raw then (scale : ℤ) else raw
    have hcl_bounds : 0 ≤ clamped ∧ clamped ≤ (scale : ℤ) := by
      dsimp only [clamped]; split_ifs <;> omega
    have hq_den : (Rat.divInt clamped (scale : ℤ)).den ≤ 2 * (pd + 1) :=
      den_divInt_le clamped (by dsimp only [scale]; omega)
    have hq_abs : |((Rat.divInt clamped (scale : ℤ) : ℚ) : ℝ)| ≤ 2 * (2 : ℝ) ^ (0 : ℕ) := by
      rw [Rat.cast_divInt, Int.cast_natCast]
      have hsc_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast (show 0 < scale by omega)
      have hclR0 : (0 : ℝ) ≤ (clamped : ℝ) := by exact_mod_cast hcl_bounds.1
      have hclR1 : (clamped : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hcl_bounds.2
      rw [abs_of_nonneg (div_nonneg hclR0 hsc_pos.le)]
      have hle1 : (clamped : ℝ) / (scale : ℝ) ≤ 1 := (div_le_one hsc_pos).mpr hclR1
      linarith
    have hlen1 := length_encRat_le_of_abs_le hq_abs hq_den
    have hpd_le : pd ≤ req.length := length_dropFrame_le req
    omega
  · set req := encApproxQuery (x, precDen)
    have huf : unframe req = x := by simp [req]
    have hdf : (dropFrame req).length = precDen := by simp [req, encUnary_apply]
    have hpd_le : precDen ≤ req.length := hdf ▸ length_dropFrame_le req
    set est := Id.run (OracleComp.interpret (m := Id) O
      (telescopingTraceProg (dyadicExp qP) Dpad.witnessLength req))
    set scale : ℕ := 2 * (precDen + 1)
    set raw : ℤ := Rat.floor ((scale : ℚ) * est)
    set clamped : ℤ := if raw < 0 then 0 else if (scale : ℤ) < raw then (scale : ℤ) else raw
    have hval_eq : Id.run (OracleComp.interpret (m := Id) O (detSimDQC1Trace D req)) =
        encRat (Rat.divInt clamped (scale : ℤ)) := by
      simp only [detSimDQC1Trace, OracleComp.interpret_bind, OracleComp.interpret_pure, hdf]
      rfl
    rw [hval_eq, validDQC1Trace_iff]
    refine ⟨Rat.divInt clamped (scale : ℤ), rfl,
      den_divInt_le clamped (by dsimp only [scale]; omega), ?_⟩
    have herr := telescopingTraceProg_error_le (k := dyadicExp qP) (wFn := Dpad.witnessLength)
      (x := req) (Dpad.acceptOp req) (Dpad.isPositive_acceptOp req)
      (fun ψ hψ => inputGenerated_re_inner_acceptOp_le_one Dpad req ψ hψ) O
      (fun i hi => shiftAffineDQC1_valid_spec Dpad qP req i hi _
        (admissibleOracle_iff.mp hO (shiftAffineInput (dyadicExp qP) req i,
          2 ^ dyadicExp qP req.length - 1)))
    have htr_eq : RCLike.re (LinearMap.trace ℂ _ (Dpad.acceptOp req)) /
        (2 : ℝ) ^ Dpad.witnessLength req = D.normTrace x := by
      rw [InputGeneratedCircuitFamily.normTrace_eq, padDQC1_acceptOp D req]
      change RCLike.re (LinearMap.trace ℂ _ (D.acceptOp (unframe req))) /
          (2 : ℝ) ^ D.witnessLength (unframe req) = _
      rw [huf]
    rw [htr_eq] at herr
    have hMge : 8 * (precDen + 1) ≤ 2 ^ dyadicExp qP req.length := by
      have h1 := eight_mul_le_two_pow_dyadicExp qP req.length
      have hqeval : qP.eval req.length = req.length + 1 := by simp [qP]
      rw [hqeval] at h1
      omega
    have herr_pd : |(est : ℝ) - D.normTrace x| ≤ 3 / (8 * ((precDen : ℝ) + 1)) := by
      have hMgeR : (8 : ℝ) * ((precDen : ℝ) + 1) ≤ ((2 ^ dyadicExp qP req.length : ℕ) : ℝ) := by
        exact_mod_cast hMge
      exact herr.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hMgeR)
    have htrIcc := inputGenerated_normTrace_mem_Icc D x
    have hpd_pos : (0 : ℝ) < (precDen : ℝ) + 1 := by positivity
    have hsc_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast (show 0 < scale by omega)
    have hsc_cast : (scale : ℝ) = 2 * ((precDen : ℝ) + 1) := by dsimp only [scale]; push_cast; ring
    rw [Rat.cast_divInt]
    by_cases hneg : raw < 0
    · have hcl0 : clamped = 0 := by dsimp only [clamped]; rw [ite_eq_left hneg]
      rw [hcl0, Int.cast_zero, zero_div]
      have hest_lt0 : (est : ℝ) < 0 := by
        have h1 : ((raw : ℤ) : ℚ) + 1 ≤ 0 := by exact_mod_cast (show raw + 1 ≤ 0 by omega)
        have h2 : (scale : ℚ) * est < ((raw : ℤ) : ℚ) + 1 := by
          simpa using Rat.lt_floor_add_one ((scale : ℚ) * est)
        have h3 : ((scale : ℚ) * est : ℝ) < 0 := by exact_mod_cast lt_of_lt_of_le h2 h1
        push_cast at h3
        nlinarith
      rw [zero_sub, abs_neg, abs_of_nonneg htrIcc.1]
      have hb := (abs_sub_le_iff.mp herr_pd).2
      have h38 : 3 / (8 * ((precDen : ℝ) + 1)) ≤ 1 / ((precDen : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hpd_pos]; linarith
      linarith
    · by_cases hhi : (scale : ℤ) < raw
      · have hclS : clamped = (scale : ℤ) := by
          dsimp only [clamped]; rw [ite_eq_right hneg, ite_eq_left hhi]
        rw [hclS, Int.cast_natCast, div_self hsc_pos.ne']
        have hest_gt1 : 1 < (est : ℝ) := by
          have h1 : (scale : ℚ) < ((raw : ℤ) : ℚ) := by exact_mod_cast hhi
          have h2 : ((raw : ℤ) : ℚ) ≤ (scale : ℚ) * est := Rat.floor_le _
          have h3 : (scale : ℝ) < ((scale : ℚ) * est : ℝ) := by
            exact_mod_cast lt_of_lt_of_le h1 h2
          push_cast at h3
          nlinarith
        rw [abs_of_nonneg (by linarith [htrIcc.2])]
        have hb := (abs_sub_le_iff.mp herr_pd).1
        have h38 : 3 / (8 * ((precDen : ℝ) + 1)) ≤ 1 / ((precDen : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) hpd_pos]; linarith
        linarith
      · have hclR : clamped = raw := by
          dsimp only [clamped]; rw [ite_eq_right hneg, ite_eq_right hhi]
        rw [hclR]
        have hfl_le : (raw : ℝ) ≤ (scale : ℝ) * (est : ℝ) := by
          have : ((raw : ℤ) : ℚ) ≤ (scale : ℚ) * est := Rat.floor_le _
          have hR : (((raw : ℤ) : ℚ) : ℝ) ≤ (((scale : ℚ) * est : ℚ) : ℝ) := by
            exact_mod_cast this
          push_cast at hR; exact hR
        have hfl_gt : (scale : ℝ) * (est : ℝ) < (raw : ℝ) + 1 := by
          have : (scale : ℚ) * est < ((raw : ℤ) : ℚ) + 1 := by
            simpa using Rat.lt_floor_add_one ((scale : ℚ) * est)
          have hR : (((scale : ℚ) * est : ℚ) : ℝ) < ((((raw : ℤ) : ℚ) + 1 : ℚ) : ℝ) := by
            exact_mod_cast this
          push_cast at hR; exact hR
        have hround : |(raw : ℝ) / (scale : ℝ) - (est : ℝ)| ≤ 1 / (scale : ℝ) := by
          rw [abs_le]
          constructor
          · rw [le_sub_iff_add_le, le_div_iff₀ hsc_pos]
            have : (-(1 / (scale : ℝ)) + (est : ℝ)) * (scale : ℝ) = -1 + (scale : ℝ) * (est : ℝ) :=
              by field_simp [hsc_pos.ne']
            linarith
          · rw [sub_le_iff_le_add, div_le_iff₀ hsc_pos]
            have : (1 / (scale : ℝ) + (est : ℝ)) * (scale : ℝ) = 1 + (scale : ℝ) * (est : ℝ) := by
              field_simp [hsc_pos.ne']
            linarith
        calc |(raw : ℝ) / (scale : ℝ) - D.normTrace x|
            = |((raw : ℝ) / (scale : ℝ) - (est : ℝ)) + ((est : ℝ) - D.normTrace x)| := by ring_nf
          _ ≤ |(raw : ℝ) / (scale : ℝ) - (est : ℝ)| + |(est : ℝ) - D.normTrace x| :=
              abs_add_le _ _
          _ ≤ 1 / (scale : ℝ) + 3 / (8 * ((precDen : ℝ) + 1)) := add_le_add hround herr_pd
          _ = 7 / (8 * ((precDen : ℝ) + 1)) := by rw [hsc_cast]; field_simp [hpd_pos.ne']; ring
          _ ≤ 1 / ((precDen : ℝ) + 1) := by
              rw [div_le_div_iff₀ (by positivity) hpd_pos]; linarith

end Theorem4Forward

/-! ### Part 4: Why Uniform `O(log n)`-Ancilla `#BQP` Oracles Already Contain `BQP` -/

section UniformVerifierCollapse

/-- Monotone polynomial padding length `k_pad(n) = cw * (n + 1)^dw + 1` exceeding `F.width n`. -/
private def padPolyLen (cw dw n : ℕ) : ℕ :=
  cw * (n + 1) ^ dw + 1

private theorem padPolyLen_monotone (cw dw : ℕ) : Monotone (padPolyLen cw dw) := by
  intro a b hab
  unfold padPolyLen
  have h1 : (a + 1) ^ dw ≤ (b + 1) ^ dw := Nat.pow_le_pow_left (by omega) dw
  have h2 : cw * (a + 1) ^ dw ≤ cw * (b + 1) ^ dw := Nat.mul_le_mul_left cw h1
  omega

private theorem computableInPolyTime_padPolyLen (cw dw : ℕ) :
    ComputableInPolyTime (padPolyLen cw dw) encUnary encUnary := by
  have hadd : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ dw) encUnary encUnary := by
    induction dw with
    | zero => simpa using ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1
    | succ e ih =>
      simpa only [pow_succ, Function.comp_def] using ComputableInPolyTime.unary_mul' ih hadd
  unfold padPolyLen
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cw) hpow)
    (ComputableInPolyTime.const 1)

private def padUniformVerifier (F : UniformCircuitFamily) (cw dw : ℕ) : UniformVerifierFamily where
  width N_in := max N_in 1
  witnessLength _ := 0
  gates N_in :=
    let n0 := decodeMonotoneLen (padPolyLen cw dw) N_in
    if F.width n0 ≤ N_in then F.gates n0 else []
  computableInPolyTime_width :=
    ComputableInPolyTime.unary_max.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
  computableInPolyTime_witnessLength := ComputableInPolyTime.const 0
  computableInPolyTime_gates := by
    have hdec := computableInPolyTime_decodeMonotoneLen (computableInPolyTime_padPolyLen cw dw)
    have hcond : ComputableInPolyTime
        (fun N_in => decide (F.width (decodeMonotoneLen (padPolyLen cw dw) N_in) ≤ N_in))
        encUnary encBool := by
      have hsub := ComputableInPolyTime.unary_sub.comp
        ((F.computableInPolyTime_width.comp hdec).prod ComputableInPolyTime.id')
      have hbeq := ComputableInPolyTime.unary_beq hsub (ComputableInPolyTime.const 0)
      convert hbeq using 1
      funext N_in
      simp only [Function.comp_def]
      by_cases h : F.width (decodeMonotoneLen (padPolyLen cw dw) N_in) ≤ N_in
      · rw [decide_eq_true h, Nat.sub_eq_zero_of_le h]; rfl
      · rw [decide_eq_false h]
        have hne : F.width (decodeMonotoneLen (padPolyLen cw dw) N_in) - N_in ≠ 0 := by omega
        simp [hne]
    simpa only [decide_eq_true_eq, Function.comp_def] using
      ComputableInPolyTime.ite hcond (F.computableInPolyTime_gates.comp hdec)
        (ComputableInPolyTime.const [])
  le_width N_in := le_max_left N_in 1
  width_pos N_in := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N_in 1)
  add_witnessLength_le N_in := by simp
  wellFormed N_in g hg := by
    dsimp only at hg ⊢
    split_ifs at hg with hle
    · have hwf := F.wellFormed (decodeMonotoneLen (padPolyLen cw dw) N_in) g hg
      have hsh := hwf.shift (o := 0) (N := max N_in 1) (by omega)
      have hgid : GateCode.shift 0 g = g := by
        rcases g with ⟨isH, tgt, ctrls⟩
        simp [GateCode.shift]
      rwa [hgid] at hsh
    · simp at hg

private theorem acceptProb_embed_zero_pad_of_le {m N : ℕ} (hm0 : 0 < m) (hmN : m ≤ N)
    (gates : List GateCode) (hwf : ∀ g ∈ gates, g.WellFormed m) (x : List Bool)
    (hxm : x.length ≤ m) (r : ℕ) :
    acceptProb N gates (x ++ List.replicate r false) = acceptProb m gates x := by
  have hshift : gates = gates.map (GateCode.shift 0) := by
    symm
    refine List.map_id'' (fun g => ?_) gates
    rcases g with ⟨isH, tgt, ctrls⟩; simp [GateCode.shift]
  have hst_eq : inputState N (x ++ List.replicate r false) =
      glue (blockEmb 0 (by omega : 0 + m ≤ N)) (inputState m x) (fun _ => false) := by
    funext q
    rw [glue_blockEmb_apply]
    by_cases hq : 0 ≤ (q : ℕ) ∧ (q : ℕ) < 0 + m
    · rw [dite_eq_left hq]
      simp only [inputState, List.getD_eq_getElem?_getD, Nat.sub_zero]
      by_cases hqx : (q : ℕ) < x.length
      · rw [List.getElem?_append_left hqx]
      · rw [List.getElem?_append_right (not_lt.mp hqx), List.getElem?_eq_none (not_lt.mp hqx),
          Option.getD_none]
        by_cases hr : (q : ℕ) - x.length < r
        · simp [hr]
        · rw [List.getElem?_eq_none (by simp; omega)]; rfl
    · rw [dite_eq_right hq]
      simp only [inputState, List.getD_eq_getElem?_getD]
      have hge : x.length ≤ (q : ℕ) := by omega
      rw [List.getElem?_append_right hge]
      by_cases hr : (q : ℕ) - x.length < r
      · simp [hr]
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  rw [acceptProb, Circuit.run, hst_eq, ← embedState_ket]
  conv_lhs => rw [hshift]
  rw [Circuit.ofCodes_map_shift (by omega : 0 + m ≤ N) hwf, Circuit.eval_mapWires_embedState]
  set φ := Circuit.eval (Circuit.ofCodes m gates) (ket (inputState m x))
  have hacc_iff : ∀ u : Fin m → Bool,
      glue (blockEmb 0 (by omega : 0 + m ≤ N)) u (fun _ => false) ∈ accepting N ↔
        u ∈ accepting m := fun u => by
    rw [mem_accepting (by omega : 0 < N), mem_accepting hm0, glue_blockEmb_apply]
    dsimp only
    rw [dite_eq_left (by omega : 0 ≤ 0 ∧ 0 < 0 + m)]
  unfold measureProb
  have hsupp : ∀ y : Fin N → Bool, (embedState (blockEmb 0 (by omega : 0 + m ≤ N))
      (fun _ => false) φ).ofLp y ≠ 0 →
      ∃ u : Fin m → Bool, y = glue (blockEmb 0 (by omega : 0 + m ≤ N)) u (fun _ => false) := by
    intro y hy
    by_contra hnone
    apply hy
    rw [← sum_smul_ket φ, map_sum, ← inner_ket_left, inner_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [map_smul, inner_smul_right, embedState_ket, inner_ket_ket]
    have hne : y ≠ glue (blockEmb 0 (by omega : 0 + m ≤ N)) u (fun _ => false) :=
      fun h => hnone ⟨u, h⟩
    simp [hne]
  have hcomp_val : ∀ u : Fin m → Bool,
      (embedState (blockEmb 0 (by omega : 0 + m ≤ N)) (fun _ => false) φ).ofLp
        (glue (blockEmb 0 (by omega : 0 + m ≤ N)) u (fun _ => false)) = φ.ofLp u := by
    intro u
    rw [← inner_ket_left, ← embedState_ket, (embedState _ _).inner_map_map, inner_ket_left]
  calc ∑ y ∈ accepting N, ‖(embedState (blockEmb 0 (by omega : 0 + m ≤ N))
          (fun _ => false) φ).ofLp y‖ ^ 2
      = ∑ y ∈ (accepting N).filter (fun y => ∃ u : Fin m → Bool,
            y = glue (blockEmb 0 (by omega : 0 + m ≤ N)) u (fun _ => false)),
          ‖(embedState (blockEmb 0 (by omega : 0 + m ≤ N)) (fun _ => false) φ).ofLp y‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
        have h0 : (embedState (blockEmb 0 (by omega : 0 + m ≤ N)) (fun _ => false) φ).ofLp y = 0 :=
          by_contra fun h => hnot (Finset.mem_filter.mpr ⟨hy, hsupp y h⟩)
        simp [h0]
    _ = ∑ u ∈ accepting m, ‖φ.ofLp u‖ ^ 2 := by
        symm
        refine Finset.sum_bij
          (fun u _ => glue (blockEmb 0 (by omega : 0 + m ≤ N)) u (fun _ => false))
          (fun u hu => Finset.mem_filter.mpr ⟨(hacc_iff u).mpr hu, ⟨u, rfl⟩⟩)
          (fun u₁ _ u₂ _ h => by
            funext i
            have := congrFun h (blockEmb 0 (by omega : 0 + m ≤ N) i)
            simpa [glue_apply_emb] using this)
          (fun y hy => by
            obtain ⟨hyacc, u, rfl⟩ := Finset.mem_filter.mp hy
            exact ⟨u, (hacc_iff u).mp hyacc, rfl⟩)
          (fun u _ => by rw [hcomp_val u])

/-- **Uniform-verifier padding collapse (`main.tex:229, 443`)**: every promise problem in
`PromiseBQP enc` is decided in `PromisePWithOracle` (and hence `PromiseBPPWithOracle`) using a
single query to a `UniformVerifierFamily V` with `0` witness qubits and `0` ancilla qubits on all
inputs of length `≥ 1` (`≤ 1` ancilla everywhere). This explains why Theorem 4 (`main.tex:443`)
cannot use the uniform-verifier model `V^{r,(n)}` directly and must restrict to input-generated
log-ancilla circuits `D^{r,(x)}`. -/
theorem theorem4_literal_V_oracle_contains_BQP {α : Type} {enc : α ↪ List Bool} :
    PromiseBQP enc ⊆
      ⋃ (V : UniformVerifierFamily) (_ : ∀ N, 1 ≤ N → V.width N - N - V.witnessLength N = 0)
        (_ : ∀ N, V.width N - N - V.witnessLength N ≤ 1)
        (c : ℕ → ℚ) (s : ℕ → ℚ) (_ : HasInversePolyGap c s),
        PromisePWithOracle enc encApproxQuery (ValidSharpBQPApprox V c s) := by
  intro Q hQ
  rw [mem_PromiseBQP_iff_constant_gap, mem_PromiseBQPWithGap] at hQ
  obtain ⟨F, hF⟩ := hQ
  obtain ⟨fw, hfw_pb, hfw_le⟩ := F.computableInPolyTime_width.polyBounded_length
  obtain ⟨cw, dw, hcw⟩ := polynomiallyBounded_iff_le.mp hfw_pb
  have hbound : ∀ n, F.width n ≤ cw * (n + 1) ^ dw := fun n => by
    have h1 : F.width n ≤ fw n := by simpa [encUnary_apply] using hfw_le n
    exact h1.trans (hcw n)
  let V := padUniformVerifier F cw dw
  have hgap : HasInversePolyGap (fun _ => (2 / 3 : ℚ)) (fun _ => (1 / 2 : ℚ)) := by
    refine ⟨ComputableInPolyTime.const _, ComputableInPolyTime.const _,
      fun _ => by norm_num, fun _ => by norm_num, ⟨Polynomial.C 6, fun _ => by norm_num⟩⟩
  simp only [Set.mem_iUnion]
  refine ⟨V, fun N hN => by change max N 1 - N - 0 = 0; omega,
    fun N => by change max N 1 - N - 0 ≤ 1; omega,
    fun _ => (2 / 3 : ℚ), fun _ => (1 / 2 : ℚ), hgap, ?_⟩
  let padInput : List Bool → List Bool :=
    fun x => x ++ List.replicate (padPolyLen cw dw x.length) false
  let prog : α → WordQueryComp Unit Bool := fun a =>
    do
      let reply ← List.take 25 <$> OracleComp.query ((), encApproxQuery (padInput (enc a), 3))
      pure (decide ((1 / 2 : ℚ) ≤ decodeRat reply))
  have hprog_ppt : IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (prog a)) := by
    have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hpad_len : ComputableInPolyTime (fun a : α => padPolyLen cw dw (enc a).length)
        enc encUnary :=
      (computableInPolyTime_padPolyLen cw dw).comp (ComputableInPolyTime.length_bits.comp henc)
    have hrep : ComputableInPolyTime
        (fun a : α => List.replicate (padPolyLen cw dw (enc a).length) false) enc encBits := by
      have hlow := ComputableInPolyTime.bitsLow hpad_len (ComputableInPolyTime.const (0 : ℕ))
      convert hlow using 1
      funext a
      unfold Cslib.BitString.lowBits
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    have hpad : ComputableInPolyTime (fun a : α => padInput (enc a)) enc encBits :=
      ComputableInPolyTime.bitsAppend henc hrep
    have hreq : ComputableInPolyTime (fun a : α => encApproxQuery (padInput (enc a), 3))
        enc encBits :=
      ComputableInPolyTime.encoding_comp (output := encApproxQuery)
        (hpad.prod (ComputableInPolyTime.const 3))
    have hq : IsOraclePPTOn enc encBits
        (fun a => List.take 25 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encApproxQuery (padInput (enc a), 3))) :=
      IsOraclePPTOn.query_take () hreq (ComputableInPolyTime.const 25)
    have hpost : ComputableInPolyTime (fun bs : List Bool => decide ((1 / 2 : ℚ) ≤ decodeRat bs))
        encBits encBool :=
      ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (1 / 2 : ℚ))
        computableInPolyTime_decodeRat
    have hmap := hq.map hpost
    convert hmap using 1
    funext a
    simp only [prog, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, Functor.map_map, bind_map_left]
    rfl
  rw [mem_PromisePWithOracle]
  refine ⟨prog, hprog_ppt, fun O hO => ?_⟩
  have heig_eq (x : List Bool) :
      ∀ (t : ℝ),
        countEigenvaluesGe (V.acceptOp (padInput x)) (V.isPositive_acceptOp _).isSymmetric t =
          if t ≤ F.acceptProb x then 1 else 0 := by
    intro t
    have hlen : (padInput x).length = x.length + padPolyLen cw dw x.length := by
      simp [padInput]
    have hdec : decodeMonotoneLen (padPolyLen cw dw) (padInput x).length = x.length :=
      hlen ▸ decodeMonotoneLen_add (padPolyLen_monotone cw dw) x.length
    have hF_le : F.width x.length ≤ (padInput x).length := by
      have := hbound x.length; unfold padPolyLen at hlen; omega
    have hN1 : 1 ≤ (padInput x).length := by unfold padPolyLen at hlen; omega
    have hV_w : V.width (padInput x).length = (padInput x).length := by
      change max (padInput x).length 1 = _; omega
    have hV_g : V.gates (padInput x).length = F.gates x.length := by
      change (if F.width (decodeMonotoneLen (padPolyLen cw dw) (padInput x).length) ≤
          (padInput x).length then
          F.gates (decodeMonotoneLen (padPolyLen cw dw) (padInput x).length)
        else []) = F.gates x.length
      rw [hdec, ite_eq_left hF_le]
    have hS := (V.isPositive_acceptOp (padInput x)).isSymmetric
    have hdim : Module.finrank ℂ (Qubits (V.witnessLength (padInput x).length)) = 1 := by
      change Module.finrank ℂ (Qubits 0) = 1; simp [Qubits]
    have hlam0 : hS.eigenvalues rfl ⟨0, by omega⟩ = F.acceptProb x := by
      rw [hS.eigenvalues_eq_re_inner rfl ⟨0, by omega⟩, V.re_inner_acceptOp]
      set e0 := hS.eigenvectorBasis rfl ⟨0, by omega⟩
      have he0_norm : ‖e0‖ = 1 := (hS.eigenvectorBasis rfl).norm_eq_one ⟨0, by omega⟩
      let z0 : Fin (V.witnessLength (padInput x).length) → Bool := fun _ => false
      have he0_eq : e0 = e0.ofLp z0 • ket z0 := by
        ext y
        have hy : y = z0 := by funext i; exact Fin.elim0 i
        subst hy; simp [ket]
      have hc_norm : ‖e0.ofLp z0‖ = 1 := by
        have h1 : ‖e0‖ = ‖e0.ofLp z0‖ * ‖ket z0‖ := by conv_lhs => rw [he0_eq]; exact norm_smul _ _
        rw [he0_norm, norm_ket, mul_one] at h1; exact h1.symm
      rw [he0_eq, V.acceptProb_smul, hc_norm, one_pow, one_mul,
        V.acceptProb_ket_of_witnessLength_eq_zero (padInput x) rfl z0]
      change acceptProb (V.width (padInput x).length) (V.gates (padInput x).length) (padInput x) =
        acceptProb (F.width x.length) (F.gates x.length) x
      rw [hV_w, hV_g]
      exact acceptProb_embed_zero_pad_of_le (F.width_pos x.length) hF_le (F.gates x.length)
        (F.wellFormed x.length) x (F.le_width x.length) (padPolyLen cw dw x.length)
    rw [countEigenvaluesGe_eq_card]
    have huniv : (Finset.univ : Finset (Fin (Module.finrank ℂ
        (Qubits (V.witnessLength (padInput x).length))))) = {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
    rw [huniv, Finset.filter_singleton, hlam0]
    split_ifs <;> simp
  have hprog_val (a : α) :
      OracleComp.interpret (m := Id) O (prog a) =
        decide ((1 / 2 : ℚ) ≤ decodeRat ((O ((), encApproxQuery (padInput (enc a), 3))).take 25)) :=
    by simp only [prog, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure]; rfl
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hv := admissibleOracle_iff.mp hO (padInput (enc a), 3)
    have hlen := length_encRat_validSharpBQPApprox_le hv
    have hlen25 : (O ((), encApproxQuery (padInput (enc a), 3))).length ≤ 25 := by
      simpa [V, padUniformVerifier] using hlen
    rw [validSharpBQPApprox_iff] at hv
    obtain ⟨est, hOeq, _, happrox⟩ := hv
    rw [isAdditiveApprox_iff] at happrox
    obtain ⟨y, hy, hdist⟩ := happrox
    rw [mem_sharpBQPInterval, heig_eq (enc a), heig_eq (enc a)] at hy
    have hacc := (hF a).1 ha
    have hc_le : ((2 / 3 : ℚ) : ℝ) ≤ F.acceptProb (enc a) := hacc
    have hs_le : ((1 / 2 : ℚ) : ℝ) ≤ F.acceptProb (enc a) := by push_cast at hc_le ⊢; linarith
    rw [ite_eq_left hc_le, ite_eq_left hs_le] at hy
    have hy1 : y = 1 := by omega
    rw [hy1] at hdist
    have hpow0 : (2 : ℝ) ^ V.witnessLength (padInput (enc a)).length = 1 := by
      change (2 : ℝ) ^ (0 : ℕ) = 1; norm_num
    rw [hpow0] at hdist
    rw [hprog_val a, List.take_of_length_le hlen25, hOeq, decodeRat_encRat, decide_eq_true_eq]
    have hR : ((1 / 2 : ℚ) : ℝ) ≤ (est : ℝ) := by
      have := (abs_sub_le_iff.mp hdist).2
      push_cast at this ⊢; linarith
    exact_mod_cast hR
  · have hv := admissibleOracle_iff.mp hO (padInput (enc a), 3)
    have hlen := length_encRat_validSharpBQPApprox_le hv
    have hlen25 : (O ((), encApproxQuery (padInput (enc a), 3))).length ≤ 25 := by
      simpa [V, padUniformVerifier] using hlen
    rw [validSharpBQPApprox_iff] at hv
    obtain ⟨est, hOeq, _, happrox⟩ := hv
    rw [isAdditiveApprox_iff] at happrox
    obtain ⟨y, hy, hdist⟩ := happrox
    rw [mem_sharpBQPInterval, heig_eq (enc a), heig_eq (enc a)] at hy
    have hacc := (hF a).2 ha
    have hnc : ¬ ((2 / 3 : ℚ) : ℝ) ≤ F.acceptProb (enc a) := by push_cast at hacc ⊢; linarith
    have hns : ¬ ((1 / 2 : ℚ) : ℝ) ≤ F.acceptProb (enc a) := by push_cast at hacc ⊢; linarith
    rw [ite_eq_right hnc, ite_eq_right hns] at hy
    have hy0 : y = 0 := by omega
    rw [hy0] at hdist
    have hpow0 : (2 : ℝ) ^ V.witnessLength (padInput (enc a)).length = 1 := by
      change (2 : ℝ) ^ (0 : ℕ) = 1; norm_num
    rw [hpow0] at hdist
    rw [hprog_val a, List.take_of_length_le hlen25, hOeq, decodeRat_encRat,
      decide_eq_false_iff_not, not_le]
    have hR : (est : ℝ) < ((1 / 2 : ℚ) : ℝ) := by
      have := (abs_sub_le_iff.mp hdist).1
      push_cast at this ⊢; linarith
    exact_mod_cast hR

end UniformVerifierCollapse

end Papers.arxiv_2411_02602
