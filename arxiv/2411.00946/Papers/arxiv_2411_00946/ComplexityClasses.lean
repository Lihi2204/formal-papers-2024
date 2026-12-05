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

public import Papers.arxiv_2411_00946.QuantumCircuitModel
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import Mathlib.Basic.Countable.Defs

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Basic.Sign.Defs

/-!
# Relativized Quantum-Classical Promise Complexity Classes

Definitions of the promise complexity classes studied in Buhrman–Le Gall–Weggemans
(`arXiv:2411.00946`), built on `Cslib.Complexity.PromiseProblem` and `UniformDualOracleCircuit`:
`PromiseBQP`, `PromiseBQPWithOracle`, `BQPWithPromiseOracle`, `BQPWithNPOracle`, `QCMAWithOracle`,
`QCIPWithOracle` (`def:QCIP`), `QCPCPWithOracle` (`def:QCPCP`), and `QCPCPQWithOracle`
(`def:QCPCP_Q2`).

## Main definitions

* `Papers.arxiv_2411_00946.PromiseBQP`, `PromiseBQPWithOracle`, `BQPWithPromiseOracle`,
  `BQPWithNPOracle`: bounded-error quantum promise classes with and without oracles.
* `Papers.arxiv_2411_00946.QCMAWithOracle`, `QCMA_O`, `QCIPWithOracle`: relativized `QCMA`
  and `k`-round `QCIP`.
* `Papers.arxiv_2411_00946.QCPCPWithOracle`, `QCPCPQWithOracle`, `QCPCP`, `QCPCP_Q`:
  quantum-classical PCPs with classical (`def:QCPCP`) and quantum (`def:QCPCP_Q2`) proof queries.
-/

public section

namespace Papers.arxiv_2411_00946

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-! ### Relativized Promise Complexity Classes -/

/-- **`PromiseBQP^O`**: promise problems on bitstrings decided with completeness `2/3` and
soundness `1/3` by a proof-free `UniformDualOracleCircuit` with coherent access to oracle `O`. -/
@[expose] def PromiseBQPWithOracle (O : Set (List Bool)) : Set (PromiseProblem (List Bool)) :=
  {A | ∃ F : UniformDualOracleCircuit, F.IsProofFree ∧ (∀ n, 0 < F.outLen n) ∧
    (∀ x ∈ A.yes, 2 / 3 ≤ F.acceptProb O [] x) ∧
    (∀ x ∈ A.no, F.acceptProb O [] x ≤ 1 / 3)}

/-- **`PromiseBQP`** (unrelativized): promise problems decided by an oracle-free, proof-free
`UniformDualOracleCircuit` with completeness `2/3` and soundness `1/3`. -/
@[expose] def PromiseBQP : Set (PromiseProblem (List Bool)) :=
  {A | ∃ F : UniformCircuitFamily,
    (∀ x ∈ A.yes, 2 / 3 ≤ F.acceptProb x) ∧
    (∀ x ∈ A.no, F.acceptProb x ≤ 1 / 3)}

/-- Membership characterization for `PromiseBQP`. -/
theorem mem_PromiseBQP_iff {A : PromiseProblem (List Bool)} :
    A ∈ PromiseBQP ↔ ∃ F : UniformCircuitFamily,
      (∀ x ∈ A.yes, 2 / 3 ≤ F.acceptProb x) ∧ (∀ x ∈ A.no, F.acceptProb x ≤ 1 / 3) := Iff.rfl

/-- **`BQP^C`** for a class `C` of promise problems: a promise problem `A` is in `BQP^C` if there
exists `B ∈ C` and a single proof-free `UniformDualOracleCircuit` that decides `A` against EVERY
oracle language `O` solving `B` (consistent with Goldreich promise-oracle semantics). -/
@[expose] def BQPWithPromiseOracle (C : Set (PromiseProblem (List Bool))) :
    Set (PromiseProblem (List Bool)) :=
  {A | ∃ B ∈ C, ∃ F : UniformDualOracleCircuit, F.IsProofFree ∧ (∀ n, 0 < F.outLen n) ∧
    ∀ O : Set (List Bool), (B.yes ⊆ O ∧ Disjoint O B.no) →
      (∀ x ∈ A.yes, 2 / 3 ≤ F.acceptProb O [] x) ∧
      (∀ x ∈ A.no, F.acceptProb O [] x ≤ 1 / 3)}

/-- **`BQP^{NP^O}`**: promise problems decided in `PromiseBQPWithOracle L` for some language
`L ∈ NPWithOracle O encBits`. -/
@[expose] def BQPWithNPOracle (O : Set (List Bool)) : Set (PromiseProblem (List Bool)) :=
  {A | ∃ L ∈ NPWithOracle O encBits, A ∈ PromiseBQPWithOracle L}

/-- **`QCMA_{c, s}^O`**: promise problems with polynomial-length classical witnesses verified by a
proof-free `UniformDualOracleCircuit` with access to `O` on `encPair encBits encBits (x, y)`. -/
@[expose] def QCMAWithOracle (c s : ℕ → ℝ) (O : Set (List Bool)) :
    Set (PromiseProblem (List Bool)) :=
  {A | ∃ (p : Polynomial ℕ) (V : UniformDualOracleCircuit),
    V.IsProofFree ∧ (∀ n, 0 < V.outLen n) ∧
    (∀ x ∈ A.yes, ∃ y : List Bool, y.length = p.eval x.length ∧
      c x.length ≤ V.acceptProb O [] (encPair encBits encBits (x, y))) ∧
    (∀ x ∈ A.no, ∀ y : List Bool, y.length = p.eval x.length →
      V.acceptProb O [] (encPair encBits encBits (x, y)) ≤ s x.length)}

/-- Membership characterization for `QCMAWithOracle`. -/
theorem mem_QCMAWithOracle_iff {c s : ℕ → ℝ} {O : Set (List Bool)}
    {A : PromiseProblem (List Bool)} :
    A ∈ QCMAWithOracle c s O ↔
      ∃ (p : Polynomial ℕ) (V : UniformDualOracleCircuit),
        V.IsProofFree ∧ (∀ n, 0 < V.outLen n) ∧
        (∀ x ∈ A.yes, ∃ y : List Bool, y.length = p.eval x.length ∧
          c x.length ≤ V.acceptProb O [] (encPair encBits encBits (x, y))) ∧
        (∀ x ∈ A.no, ∀ y : List Bool, y.length = p.eval x.length →
          V.acceptProb O [] (encPair encBits encBits (x, y)) ≤ s x.length) := Iff.rfl

/-- Standard **`QCMA^O`** with completeness `2/3` and soundness `1/3`. -/
@[expose] noncomputable def QCMA_O (O : Set (List Bool)) : Set (PromiseProblem (List Bool)) :=
  QCMAWithOracle (fun _ => 2 / 3) (fun _ => 1 / 3) O

/-- **`QCIP_{c, s}[k]^O`** (`def:QCIP`, `main.tex:166-196`): `k`-round interactive proofs with
classical messages and a polynomial-time quantum verifier with oracle `O`.
The verifier alternates `k` message exchanges with an arbitrary classical prover strategy (modeled
inductively via optimal prover value over the transcript tree): at round `r` (out of `k`), the
prover sends a classical message `m_r ∈ {0, 1}^{p(|x|)}` and the verifier runs a uniform quantum
circuit `V_r^O` on `(x, transcript)` measuring a classical challenge `c_r` (for `r < k - 1`) or the
final acceptance bit (at `r = k - 1`). -/
@[expose] noncomputable def qcipValue (p : Polynomial ℕ) (V : ℕ → UniformDualOracleCircuit)
    (O : Set (List Bool)) (x : List Bool) : ℕ → List Bool → ℝ
  | 0, _ => 0
  | 1, hist =>
    sSup ((fun m : Fin (p.eval x.length) → Bool =>
      (V 0).acceptProb O [] (encPair encBits encBits (hist, List.ofFn m))) '' Set.univ)
  | r + 2, hist =>
    sSup ((fun m : Fin (p.eval x.length) → Bool =>
      let hist' := encPair encBits encBits (hist, List.ofFn m)
      ∑' ch : List Bool,
        ((V (r + 1)).outputDist O [] hist' ch).toReal *
          qcipValue p V O x (r + 1) (encPair encBits encBits (hist', ch))) '' Set.univ)

/-- Zero-round `qcipValue` vanishes identically. -/
@[simp] theorem qcipValue_zero (p : Polynomial ℕ) (V : ℕ → UniformDualOracleCircuit)
    (O : Set (List Bool)) (x hist : List Bool) :
    qcipValue p V O x 0 hist = 0 := rfl

/-- One-round `qcipValue` is the supremum of `V 0` over length-`p(|x|)` classical proofs. -/
theorem qcipValue_one (p : Polynomial ℕ) (V : ℕ → UniformDualOracleCircuit)
    (O : Set (List Bool)) (x hist : List Bool) :
    qcipValue p V O x 1 hist =
      sSup ((fun m : Fin (p.eval x.length) → Bool =>
        (V 0).acceptProb O [] (encPair encBits encBits (hist, List.ofFn m))) '' Set.univ) := rfl

/-- Multi-round recursion step for `qcipValue`. -/
theorem qcipValue_add_two (p : Polynomial ℕ) (V : ℕ → UniformDualOracleCircuit)
    (O : Set (List Bool)) (x : List Bool) (r : ℕ) (hist : List Bool) :
    qcipValue p V O x (r + 2) hist =
      sSup ((fun m : Fin (p.eval x.length) → Bool =>
        let hist' := encPair encBits encBits (hist, List.ofFn m)
        ∑' ch : List Bool,
          ((V (r + 1)).outputDist O [] hist' ch).toReal *
            qcipValue p V O x (r + 1) (encPair encBits encBits (hist', ch))) '' Set.univ) := rfl

/-- The class **`QCIP_{c, s}[k]^O`** of promise problems having a `k`-round quantum-classical
interactive proof system with completeness `c` and soundness `s` relative to oracle `O`. -/
@[expose] def QCIPWithOracle (c s : ℕ → ℝ) (k : ℕ) (O : Set (List Bool)) :
    Set (PromiseProblem (List Bool)) :=
  {A | ∃ (p : Polynomial ℕ) (V : ℕ → UniformDualOracleCircuit),
    (∀ r < k, (V r).IsProofFree ∧ ∀ n, 0 < (V r).outLen n) ∧
    (∀ x ∈ A.yes, c x.length ≤ qcipValue p V O x k x) ∧
    (∀ x ∈ A.no, qcipValue p V O x k x ≤ s x.length)}

/-- Membership characterization for `QCIPWithOracle`. -/
theorem mem_QCIPWithOracle_iff {c s : ℕ → ℝ} {k : ℕ} {O : Set (List Bool)}
    {A : PromiseProblem (List Bool)} :
    A ∈ QCIPWithOracle c s k O ↔
      ∃ (p : Polynomial ℕ) (V : ℕ → UniformDualOracleCircuit),
        (∀ r < k, (V r).IsProofFree ∧ ∀ n, 0 < (V r).outLen n) ∧
        (∀ x ∈ A.yes, c x.length ≤ qcipValue p V O x k x) ∧
        (∀ x ∈ A.no, qcipValue p V O x k x ≤ s x.length) := Iff.rfl

/-- **`QCPCP_{Q, c, s}[p, q]^O`** (`def:QCPCP_Q2`, `main.tex:466-472`): quantum-classical PCPs
with at most `q(n)` coherent quantum queries to a classical proof `y ∈ {0, 1}^{p(n)}`, relative to
`O`. -/
@[expose] def QCPCPQWithOracle (p q : ℕ → ℕ) (c s : ℕ → ℝ) (O : Set (List Bool)) :
    Set (PromiseProblem (List Bool)) :=
  {A | ∃ V : UniformDualOracleCircuit, V.ProofQueryBound q ∧ (∀ n, 0 < V.outLen n) ∧
    (∀ x ∈ A.yes, ∃ y : List Bool, y.length = p x.length ∧ c x.length ≤ V.acceptProb O y x) ∧
    (∀ x ∈ A.no, ∀ y : List Bool, y.length = p x.length → V.acceptProb O y x ≤ s x.length)}

/-- Non-adaptive classical-query **`QCPCP_{c, s}[p, q]^O`** (`def:QCPCP`, `main.tex:454-462`):
a uniform quantum index sampler `S^O(x)` outputs a seed `s` and up to `q(|x|)` proof indices
`I = [i₁, …, i_k]` (with `k ≤ q(|x|)`), and a proof-free quantum verifier `V^O` runs on
`(x, s, y[i₁], …, y[i_k])` to accept or reject. -/
structure NonAdaptiveQCPCPVerifier (p q : ℕ → ℕ) where
  /-- Quantum index-and-seed sampler (proof-free, may query external oracle `O`). -/
  sampler : UniformDualOracleCircuit
  sampler_proofFree : sampler.IsProofFree
  /-- Polynomial-time classical decoder mapping `(x, samplerOutput)` to at most `q |x|` proof
  indices. -/
  decodeIndices : List Bool × List Bool → List ℕ
  computableInPolyTime_decodeIndices :
    ComputableInPolyTime decodeIndices (encPair encBits encBits) (encList encNat)
  indices_length_le : ∀ x r, (decodeIndices (x, r)).length ≤ q x.length
  /-- Proof-free quantum verifier circuit receiving `encPair (encPair x r) queriedBits`. -/
  verifier : UniformDualOracleCircuit
  verifier_proofFree : verifier.IsProofFree
  verifier_outLen_pos : ∀ n, 0 < verifier.outLen n

/-- Acceptance probability of a non-adaptive `QCPCP` verifier on oracle `O`, proof `y`, and input
`x`. -/
@[expose] noncomputable def NonAdaptiveQCPCPVerifier.acceptProb {p q : ℕ → ℕ}
    (V : NonAdaptiveQCPCPVerifier p q) (O : Set (List Bool)) (y x : List Bool) : ℝ :=
  ∑' r : List Bool,
    (V.sampler.outputDist O [] x r).toReal *
      V.verifier.acceptProb O []
        (encPair (encPair encBits encBits) encBits
          ((x, r), (V.decodeIndices (x, r)).map fun i => y.getD i false))

/-- Expansion of `NonAdaptiveQCPCPVerifier.acceptProb` as a `tsum` over sampler outputs. -/
theorem NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum {p q : ℕ → ℕ}
    (V : NonAdaptiveQCPCPVerifier p q) (O : Set (List Bool)) (y x : List Bool) :
    V.acceptProb O y x =
      ∑' r : List Bool,
        (V.sampler.outputDist O [] x r).toReal *
          V.verifier.acceptProb O []
            (encPair (encPair encBits encBits) encBits
              ((x, r), (V.decodeIndices (x, r)).map fun i => y.getD i false)) := rfl

/-- **`QCPCP_{c, s}[p, q]^O`** (`def:QCPCP`, `main.tex:454-462`). -/
@[expose] def QCPCPWithOracle (p q : ℕ → ℕ) (c s : ℕ → ℝ) (O : Set (List Bool)) :
    Set (PromiseProblem (List Bool)) :=
  {A | ∃ V : NonAdaptiveQCPCPVerifier p q,
    (∀ x ∈ A.yes, ∃ y : List Bool, y.length = p x.length ∧ c x.length ≤ V.acceptProb O y x) ∧
    (∀ x ∈ A.no, ∀ y : List Bool, y.length = p x.length → V.acceptProb O y x ≤ s x.length)}

/-- **`QCPCP[q]^O`** with polynomial proof length, completeness `2/3`, soundness `1/3`. -/
@[expose] noncomputable def QCPCP_O (q : ℕ → ℕ) (O : Set (List Bool)) :
    Set (PromiseProblem (List Bool)) :=
  ⋃ p : Polynomial ℕ, QCPCPWithOracle (fun n => p.eval n) q (fun _ => 2 / 3) (fun _ => 1 / 3) O

/-- **`QCPCP_Q[q]^O`** with polynomial proof length, completeness `2/3`, soundness `1/3`. -/
@[expose] noncomputable def QCPCP_Q_O (q : ℕ → ℕ) (O : Set (List Bool)) :
    Set (PromiseProblem (List Bool)) :=
  ⋃ p : Polynomial ℕ, QCPCPQWithOracle (fun n => p.eval n) q (fun _ => 2 / 3) (fun _ => 1 / 3) O

/-- Unrelativized **`QCPCP_{c, s}[q]`** (oracle-free, polynomial proof length). -/
@[expose] def QCPCP (q : ℕ → ℕ) (c s : ℕ → ℝ) : Set (PromiseProblem (List Bool)) :=
  ⋃ p : Polynomial ℕ,
    {A | ∃ V : NonAdaptiveQCPCPVerifier (fun n => p.eval n) q,
      V.sampler.IsOracleFree ∧ V.verifier.IsOracleFree ∧
      (∀ x ∈ A.yes, ∃ y : List Bool, y.length = p.eval x.length ∧
        c x.length ≤ V.acceptProb ∅ y x) ∧
      (∀ x ∈ A.no, ∀ y : List Bool, y.length = p.eval x.length →
        V.acceptProb ∅ y x ≤ s x.length)}

/-- Unrelativized **`QCPCP_{Q, c, s}[q]`** (oracle-free, polynomial proof length). -/
@[expose] def QCPCP_Q (q : ℕ → ℕ) (c s : ℕ → ℝ) : Set (PromiseProblem (List Bool)) :=
  ⋃ p : Polynomial ℕ,
    {A | ∃ V : UniformDualOracleCircuit, V.IsOracleFree ∧ V.ProofQueryBound q ∧
      (∀ n, 0 < V.outLen n) ∧
      (∀ x ∈ A.yes, ∃ y : List Bool, y.length = p.eval x.length ∧
        c x.length ≤ V.acceptProb ∅ y x) ∧
      (∀ x ∈ A.no, ∀ y : List Bool, y.length = p.eval x.length →
        V.acceptProb ∅ y x ≤ s x.length)}

/-! ### Countability of `UniformDualOracleCircuit` -/

private theorem countable_signType : Countable SignType := by
  let f : SignType → Fin 3
    | .zero => 0
    | .neg => 1
    | .pos => 2
  refine Function.Injective.countable (f := f) ?_
  intro a b h
  cases a <;> cases b <;> simp [f] at h ⊢

private theorem countable_action (k m : ℕ) : Countable (Turing.Action k Bool (Fin m)) := by
  have : Countable SignType := countable_signType
  let emb : Turing.Action k Bool (Fin m) →
      SignType × (Fin k → Option (Option Bool) × SignType) × Option Bool × Option (Fin m) :=
    fun a => (a.inputTape, a.workTapes, a.output, a.state)
  refine Function.Injective.countable (f := emb) ?_
  intro a b h
  rcases a with ⟨i1, w1, o1, s1⟩
  rcases b with ⟨i2, w2, o2, s2⟩
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The set of polynomial-time computable functions between encoded types is countable. -/
theorem countable_computableInPolyTime {α β : Type} (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) :
    Countable {f : α → β // ComputableInPolyTime f encIn encOut} := by
  classical
  have (k m : ℕ) : Countable (Turing.Action k Bool (Fin m)) := countable_action k m
  let Code := Σ k m : ℕ, Fin m × (Fin m → Option Bool → (Fin k → Option Bool) →
    Turing.Action k Bool (Fin m))
  have hCountCode : Countable Code := by infer_instance
  have hex : ∀ f : {f : α → β // ComputableInPolyTime f encIn encOut},
      ∃ code : Code, ∀ a : α,
        (Turing.MultiTapeTM.ofTr code.2.2.1 code.2.2.2).Computes (encIn a) (encOut (f.1 a)) := by
    rintro ⟨f, t, s, -, -, k, State, hfin, tm, htm⟩
    have := Fintype.ofFinite State
    let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
    let m := Fintype.card State
    let tr' : Fin m → Option Bool → (Fin k → Option Bool) →
        Turing.Action k Bool (Fin m) := fun q inp work =>
      let act := tm.tr (e.symm q) inp work
      { inputTape := act.inputTape
        workTapes := act.workTapes
        output := act.output
        state := act.state.map e }
    refine ⟨⟨k, m, e tm.q₀, tr'⟩, fun a => ?_⟩
    let tm' := Turing.MultiTapeTM.ofTr (e tm.q₀) tr'
    have hrel : ∀ steps,
        let cfg := tm.runFrom (tm.initCfg (encIn a)) steps
        let cfg' := tm'.runFrom (tm'.initCfg (encIn a)) steps
        cfg'.state = cfg.state.map e ∧ cfg'.inputPos = cfg.inputPos ∧
          cfg'.workTapes = cfg.workTapes ∧ cfg'.workTapePos = cfg.workTapePos ∧
          cfg'.output = cfg.output := by
      intro steps
      induction steps with
      | zero =>
        simp [Turing.MultiTapeTM.runFrom, Turing.MultiTapeNTM.initCfg, Turing.Cfg.init, tm']
      | succ n ih =>
        obtain ⟨hst, hinp, hwk, hwpos, hout⟩ := ih
        set cfg := tm.runFrom (tm.initCfg (encIn a)) n
        set cfg' := tm'.runFrom (tm'.initCfg (encIn a)) n
        have hstep_tm : tm.runFrom (tm.initCfg (encIn a)) (n + 1) = tm.step cfg :=
          Function.iterate_succ_apply' _ _ _
        have hstep_tm' : tm'.runFrom (tm'.initCfg (encIn a)) (n + 1) = tm'.step cfg' :=
          Function.iterate_succ_apply' _ _ _
        dsimp only
        rw [hstep_tm, hstep_tm']
        cases hq : cfg.state with
        | none =>
          have hq' : cfg'.state = none := by rw [hst, hq]; rfl
          rw [tm.step_of_halt hq, tm'.step_of_halt hq']
          exact ⟨hst, hinp, hwk, hwpos, hout⟩
        | some q =>
          have hq' : cfg'.state = some (e q) := by rw [hst, hq]; rfl
          rw [tm.step_of_state hq, tm'.step_of_state hq']
          have hsym : cfg'.inputSymbol = cfg.inputSymbol := by
            simp only [Turing.Cfg.inputSymbol, hinp]
          have hwsym : cfg'.workTapeSymbols = cfg.workTapeSymbols := by
            funext i; simp only [Turing.Cfg.workTapeSymbols, hwk, hwpos]
          simp [tm', Turing.MultiTapeTM.tr_ofTr, tr', hsym, hwsym, Turing.Action.apply,
            hinp, hwk, hwpos, hout]
    obtain ⟨u, hu, hout⟩ := (htm a).1
    refine ⟨u, ?_, ?_⟩
    · have hst := (hrel u).1
      change (tm'.runFrom (tm'.initCfg (encIn a)) u).state = none
      rw [hst, hu]; rfl
    · rw [(hrel u).2.2.2.2, hout]
  choose φ hφ using hex
  refine Function.Injective.countable (f := φ) ?_
  intro f₁ f₂ heq
  apply Subtype.ext
  funext a
  apply encOut.injective
  obtain ⟨u₁, hu₁, ho₁⟩ := hφ f₁ a
  obtain ⟨u₂, hu₂, ho₂⟩ := heq ▸ hφ f₂ a
  have h1 := Turing.MultiTapeTM.runFrom_eq_of_halt
    (Turing.MultiTapeTM.ofTr (φ f₁).2.2.1 (φ f₁).2.2.2)
    ((Turing.MultiTapeTM.ofTr (φ f₁).2.2.1 (φ f₁).2.2.2).initCfg (encIn a))
    (le_max_left u₁ u₂) hu₁
  have h2 := Turing.MultiTapeTM.runFrom_eq_of_halt
    (Turing.MultiTapeTM.ofTr (φ f₁).2.2.1 (φ f₁).2.2.2)
    ((Turing.MultiTapeTM.ofTr (φ f₁).2.2.1 (φ f₁).2.2.2).initCfg (encIn a))
    (le_max_right u₁ u₂) hu₂
  rw [← ho₁, ← ho₂, ← h1, h2]

/-- Uniform dual-oracle quantum circuit families form a countable type. -/
instance instCountableUniformDualOracleCircuit : Countable UniformDualOracleCircuit := by
  let emb : UniformDualOracleCircuit →
      {f : ℕ → ℕ // ComputableInPolyTime f encUnary encUnary} ×
      {f : ℕ → ℕ // ComputableInPolyTime f encUnary encUnary} ×
      {f : ℕ → ℕ // ComputableInPolyTime f encUnary encUnary} ×
      {f : ℕ → List DualOracleGateCode //
        ComputableInPolyTime f encUnary (encList DualOracleGateCode.enc)} :=
    fun F => (⟨F.width, F.computableInPolyTime_width⟩,
      ⟨F.outStart, F.computableInPolyTime_outStart⟩,
      ⟨F.outLen, F.computableInPolyTime_outLen⟩,
      ⟨F.gates, F.computableInPolyTime_gates⟩)
  have := countable_computableInPolyTime encUnary encUnary
  have := countable_computableInPolyTime encUnary (encList DualOracleGateCode.enc)
  refine Function.Injective.countable (f := emb) fun F₁ F₂ h => ?_
  ext1
  · exact congrArg (fun p => p.1.1) h
  · exact congrArg (fun p => p.2.1.1) h
  · exact congrArg (fun p => p.2.2.1.1) h
  · exact congrArg (fun p => p.2.2.2.1) h

end Papers.arxiv_2411_00946
