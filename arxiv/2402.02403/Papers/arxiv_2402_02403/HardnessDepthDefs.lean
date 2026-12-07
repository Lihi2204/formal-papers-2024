module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2402_02403.Characterization
public import Papers.arxiv_2402_02403.HardnessRoutingNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.GetD

/-!
# Depth Overhead Decision Problem: Gate Set, Encoded Circuits, and Decision Language

This module defines the syntactic quantum circuit encoding and decision language for **Theorem 11**
(`thm:depthoverhead_npc`, Appendix A of arXiv:2402.02403):

* `graphOnFin`: transfers a `Cslib.Complexity.Graph` to
  `SimpleGraph (Fin G.distinctVertices.length)` isomorphic to `G.induced`, preserving connectedness
  and routing distance.
* `tGate`: the 1-qubit `T` ($\pi/8$) gate in `Cslib.Quantum.Gate 1`, forming with
  `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.cnot`, and
  `swapGate` a universal 1- and 2-qubit gate set whose gate codes embed injectively into `GateOp n`.
* `GateCode`, `LayerCode`, `CircuitCode`, `ValidCircuitCode`, `CircuitCode.toLayeredCircuit`:
  encoded layered quantum circuits and their exact semantic evaluation into `LayeredCircuit n`.
* `DepthOverheadInstance`, `encDepthOverheadInstance`, `DepthOverheadDecision`: the NP-complete
  decision language `{(G, C, α) : doh(G, C) ≤ α}`.
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### Indexed Graph Representation on `Fin n` -/

/-- The connectivity graph `G.induced` reindexed onto `Fin G.distinctVertices.length` via
`G.vertexEquiv`. -/
@[expose] def graphOnFin (G : Cslib.Complexity.Graph) :
    SimpleGraph (Fin G.distinctVertices.length) :=
  G.induced.comap G.vertexEquiv

/-- Canonical graph isomorphism `graphOnFin G ≃g G.induced`. -/
def graphOnFinIso (G : Cslib.Complexity.Graph) : graphOnFin G ≃g G.induced where
  toEquiv := G.vertexEquiv
  map_rel_iff' := Iff.rfl

/-- Adjacency in `graphOnFin G` agrees with `G.adjBool` on `G.distinctVertices`. -/
theorem graphOnFin_adj_iff (G : Cslib.Complexity.Graph)
    (u v : Fin G.distinctVertices.length) :
    (graphOnFin G).Adj u v ↔
      G.adjBool (G.distinctVertices.getD u.1 0) (G.distinctVertices.getD v.1 0) = true := by
  change G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v) ↔ _
  rw [Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply,
    Cslib.Complexity.Graph.adjBool_eq_true_iff, List.getD_eq_getElem _ _ u.2,
    List.getD_eq_getElem _ _ v.2]

/-- `graphOnFin G` is connected if and only if `G.induced` is connected. -/
theorem graphOnFin_connected_iff (G : Cslib.Complexity.Graph) :
    (graphOnFin G).Connected ↔ G.induced.Connected := by
  constructor
  · intro h
    have : Nonempty {v // v ∈ G.vertices} := ⟨G.vertexEquiv h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hr := h (G.vertexEquiv.symm u) (G.vertexEquiv.symm v)
    simpa [graphOnFinIso] using hr.map (graphOnFinIso G).toHom
  · intro h
    have : Nonempty (Fin G.distinctVertices.length) := ⟨G.vertexEquiv.symm h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hr := (h (G.vertexEquiv u) (G.vertexEquiv v)).map (graphOnFinIso G).symm.toHom
    have hu : (graphOnFinIso G).symm (G.vertexEquiv u) = u := G.vertexEquiv.symm_apply_apply u
    have hv : (graphOnFinIso G).symm (G.vertexEquiv v) = v := G.vertexEquiv.symm_apply_apply v
    rwa [← hu, ← hv]

/-- Transport a `MatchingStep` along a graph isomorphism `e : G₁ ≃g G₂`. -/
private def transportMatchingStep {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (m : MatchingStep G₁) : MatchingStep G₂ where
  perm := Equiv.permCongr e.toEquiv m.perm
  mul_self := by
    ext w
    change e (m.perm (e.symm (e (m.perm (e.symm w))))) = w
    rw [e.symm_apply_apply, m.perm_perm, e.apply_symm_apply]
  adj_of_ne w hw := by
    have hne : m.perm (e.symm w) ≠ e.symm w := fun h ↦ by
      apply hw
      change e (m.perm (e.symm w)) = w
      rw [h, e.apply_symm_apply]
    have hadj : G₂.Adj (e (e.symm w)) (e (m.perm (e.symm w))) :=
      e.map_rel_iff.mpr (m.adj_of_ne (e.symm w) hne)
    rwa [e.apply_symm_apply] at hadj

private theorem routingProtocol_transport_perm {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (p : RoutingProtocol G₁) :
    RoutingProtocol.perm (p.map (transportMatchingStep e)) =
      Equiv.permCongr e.toEquiv (RoutingProtocol.perm p) := by
  induction p with
  | nil =>
    ext w
    simp
  | cons m rest ih =>
    simp only [List.map_cons, RoutingProtocol.perm_cons, ih]
    ext w
    simp [transportMatchingStep, Equiv.Perm.mul_apply]

/-- Routing distance is invariant under reindexing `G.induced` to `graphOnFin G`. -/
theorem routingDist_graphOnFin (G : Cslib.Complexity.Graph)
    (π : Equiv.Perm {v // v ∈ G.vertices}) :
    routingDist (graphOnFin G) (Equiv.permCongr G.vertexEquiv.symm π) =
      routingDist G.induced π := by
  let e := graphOnFinIso G
  have hreal_iff :
      (∃ p : RoutingProtocol (graphOnFin G),
        RoutingProtocol.perm p = Equiv.permCongr G.vertexEquiv.symm π) ↔
      (∃ q : RoutingProtocol G.induced, RoutingProtocol.perm q = π) := by
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p.map (transportMatchingStep e), ?_⟩
      rw [routingProtocol_transport_perm, hp]
      ext v
      simp [e, graphOnFinIso]
    · rintro ⟨q, hq⟩
      refine ⟨q.map (transportMatchingStep e.symm), ?_⟩
      rw [routingProtocol_transport_perm, hq]
      rfl
  by_cases hreal : ∃ q : RoutingProtocol G.induced, RoutingProtocol.perm q = π
  · apply le_antisymm
    · obtain ⟨q, hq_len, hq_perm⟩ := exists_protocol_eq_routingDist hreal
      refine (routingDist_le_of_protocol (q.map (transportMatchingStep e.symm)) ?_).trans ?_
      · rw [routingProtocol_transport_perm, hq_perm]; rfl
      · simp [hq_len]
    · obtain ⟨p, hp_len, hp_perm⟩ := exists_protocol_eq_routingDist (hreal_iff.mpr hreal)
      refine (routingDist_le_of_protocol (p.map (transportMatchingStep e)) ?_).trans ?_
      · rw [routingProtocol_transport_perm, hp_perm]
        ext v; simp [e, graphOnFinIso]
      · simp [hp_len]
  · rw [routingDist_eq_zero_of_not_realizable hreal,
      routingDist_eq_zero_of_not_realizable (fun h ↦ hreal (hreal_iff.mp h))]

/-! ### Universal Clifford+T+SWAP Gate Set (`{H, X, T, CNOT, SWAP}`) -/

/-- The 1-qubit `T` ($\pi/8$) diagonal matrix `diag(1, (1 + i)/√2)`. -/
noncomputable def tGateMatrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.diagonal fun b ↦ if b 0 then (1 + Complex.I) / (Real.sqrt 2 : ℂ) else 1

private theorem tGateMatrix_mem_unitaryGroup :
    tGateMatrix ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have ht_mul :
      ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) *
        ((1 + -Complex.I) / (Real.sqrt 2 : ℂ)) = 1 := by
    rw [div_mul_div_comm, hsq]
    have hnum : (1 + Complex.I) * (1 + -Complex.I) = (2 : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [hnum, div_self (by norm_num)]
  ext y x
  simp only [tGateMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true]
      cases hy0 : y 0
      · simp
      · simp [ht_mul]
    · have hxy : x ≠ y := Ne.symm hyx
      simp [hyx, hxy]
  · intro z _ hzy
    simp [Ne.symm hzy]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- The 1-qubit `T` gate `|0⟩ ↦ |0⟩, |1⟩ ↦ e^{iπ/4} |1⟩` in `Cslib.Quantum.Gate 1`. -/
noncomputable def tGate : Cslib.Quantum.Gate 1 :=
  ⟨tGateMatrix, tGateMatrix_mem_unitaryGroup⟩

private theorem tGate_apply_false :
    (tGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  simp [tGate, tGateMatrix]

private theorem hadamard_apply_false :
    (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ false) (fun _ ↦ false) = ((Real.sqrt 2)⁻¹ : ℝ) := by
  simp [Cslib.Quantum.Gate.hadamard_apply]

private theorem not_apply_false :
    (Cslib.Quantum.Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ false) (fun _ ↦ false) = 0 := by
  simp only [Cslib.Quantum.Gate.not, Cslib.Quantum.Gate.ofInvolutive,
    Cslib.Quantum.Gate.ofPerm_apply]
  refine ite_eq_right fun h ↦ ?_
  have := congrFun h 0
  change false = !false at this
  exact Bool.noConfusion this

/-- `hadamard ≠ not` in `Cslib.Quantum.Gate 1`. -/
theorem hadamard_ne_not : Cslib.Quantum.Gate.hadamard ≠ Cslib.Quantum.Gate.not := by
  intro h
  have hentry := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ false)) (fun _ ↦ false)
  rw [hadamard_apply_false, not_apply_false] at hentry
  have hreal : (Real.sqrt 2)⁻¹ = (0 : ℝ) := by exact_mod_cast hentry
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  linarith

/-- `hadamard ≠ tGate` in `Cslib.Quantum.Gate 1`. -/
theorem hadamard_ne_tGate : Cslib.Quantum.Gate.hadamard ≠ tGate := by
  intro h
  have hentry := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ false)) (fun _ ↦ false)
  rw [hadamard_apply_false, tGate_apply_false] at hentry
  have hreal : (Real.sqrt 2)⁻¹ = (1 : ℝ) := by exact_mod_cast hentry
  have hsq : Real.sqrt 2 = 1 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have := congrArg (· * Real.sqrt 2) hreal
    rw [inv_mul_cancel₀ hne, one_mul] at this
    exact this.symm
  have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [hsq] at h2
  norm_num at h2

/-- `not ≠ tGate` in `Cslib.Quantum.Gate 1`. -/
theorem not_ne_tGate : Cslib.Quantum.Gate.not ≠ tGate := by
  intro h
  have hentry := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ false)) (fun _ ↦ false)
  rw [not_apply_false, tGate_apply_false] at hentry
  exact zero_ne_one hentry

/-! ### Syntactic Gate & Circuit Encodings (`GateCode`, `CircuitCode`, `DepthOverheadInstance`) -/

/-- A syntactic gate over the universal Clifford+T+SWAP gate set `{H, X, T, CNOT, SWAP}`:
* `tag = 0`: Hadamard `H` on qubit `q₁` (`q₂ = 0`),
* `tag = 1`: Pauli `X` (`NOT`) on qubit `q₁` (`q₂ = 0`),
* `tag = 2`: `T` ($\pi/8$) gate on qubit `q₁` (`q₂ = 0`),
* `tag = 3`: `CNOT` on control `q₁` and target `q₂` (`q₁ ≠ q₂`),
* `tag = 4`: `SWAP` on distinct qubits `q₁` and `q₂` (`q₁ ≠ q₂`). -/
@[ext]
structure GateCode where
  /-- Gate family tag (`0`: `H`, `1`: `X`, `2`: `T`, `3`: `CNOT`, `4`: `SWAP`). -/
  tag : ℕ
  /-- Primary qubit index (control qubit for `CNOT`). -/
  q₁ : ℕ
  /-- Secondary qubit index (`0` for 1-qubit gates; target qubit for `CNOT`/`SWAP`). -/
  q₂ : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary-coordinate encoding of `GateCode` as `(tag, (q₁, q₂))`. -/
@[expose] def encGateCode : GateCode ↪ List Bool where
  toFun g := encPair encUnary (encPair encUnary encUnary) (g.tag, g.q₁, g.q₂)
  inj' a b h := by
    have h' := (encPair encUnary (encPair encUnary encUnary)).injective h
    exact GateCode.ext (congrArg Prod.fst h')
      (congrArg (fun p ↦ p.2.1) h') (congrArg (fun p ↦ p.2.2) h')

private theorem computableInPolyTime_gateCode_tuple :
    ComputableInPolyTime (fun g : GateCode ↦ (g.tag, g.q₁, g.q₂))
      encGateCode (encPair encUnary (encPair encUnary encUnary)) :=
  ComputableInPolyTime.of_eq (f := fun g : GateCode ↦ (g.tag, g.q₁, g.q₂))
    (encIn := encGateCode) (encOut := encPair encUnary (encPair encUnary encUnary)) fun _ ↦ rfl

/-- Projecting `GateCode.tag` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_gateCode_tag :
    ComputableInPolyTime GateCode.tag encGateCode encUnary :=
  (fst encUnary (encPair encUnary encUnary)).comp computableInPolyTime_gateCode_tuple

/-- Projecting `GateCode.q₁` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_gateCode_q₁ :
    ComputableInPolyTime GateCode.q₁ encGateCode encUnary :=
  ((fst encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))).comp
    computableInPolyTime_gateCode_tuple

/-- Projecting `GateCode.q₂` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_gateCode_q₂ :
    ComputableInPolyTime GateCode.q₂ encGateCode encUnary :=
  ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))).comp
    computableInPolyTime_gateCode_tuple

/-- Constructing a `GateCode` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_gateCode_mk {α : Type} {enc : α ↪ List Bool}
    {t q1 q2 : α → ℕ}
    (ht : ComputableInPolyTime t enc encUnary)
    (hq1 : ComputableInPolyTime q1 enc encUnary)
    (hq2 : ComputableInPolyTime q2 enc encUnary) :
    ComputableInPolyTime (fun a ↦ GateCode.mk (t a) (q1 a) (q2 a)) enc encGateCode :=
  (ht.prod (hq1.prod hq2)).of_enc_eq fun _ ↦ rfl

/-- A syntactic parallel layer of gates. -/
abbrev LayerCode := List GateCode

/-- A syntactic layered quantum circuit. -/
abbrev CircuitCode := List LayerCode

/-- Binary encoding of a syntactic `CircuitCode`. -/
abbrev encCircuitCode : CircuitCode ↪ List Bool :=
  encList (encList encGateCode)

/-- Well-formedness of a syntactic gate on `n` qubits. -/
@[expose] def ValidGateCode (n : ℕ) (g : GateCode) : Prop :=
  (g.tag < 3 ∧ g.q₁ < n ∧ g.q₂ = 0) ∨
    ((g.tag = 3 ∨ g.tag = 4) ∧ g.q₁ < n ∧ g.q₂ < n ∧ g.q₁ ≠ g.q₂)

/-- Characterization of `ValidGateCode`. -/
theorem validGateCode_iff {n : ℕ} {g : GateCode} :
    ValidGateCode n g ↔
      (g.tag < 3 ∧ g.q₁ < n ∧ g.q₂ = 0) ∨
        ((g.tag = 3 ∨ g.tag = 4) ∧ g.q₁ < n ∧ g.q₂ < n ∧ g.q₁ ≠ g.q₂) := by rfl

/-- Wire indices touched by a syntactic gate. -/
@[expose] def gateCodeWires (g : GateCode) : List ℕ :=
  if g.tag < 3 then [g.q₁] else [g.q₁, g.q₂]

/-- Wire indices of a single-qubit syntactic gate (`g.tag < 3`). -/
theorem gateCodeWires_of_lt {g : GateCode} (h : g.tag < 3) :
    gateCodeWires g = [g.q₁] := by
  simp [gateCodeWires, h]

/-- Wire indices of a two-qubit syntactic gate (`¬ g.tag < 3`). -/
theorem gateCodeWires_of_ge {g : GateCode} (h : ¬ g.tag < 3) :
    gateCodeWires g = [g.q₁, g.q₂] := by
  simp [gateCodeWires, h]

/-- Well-formedness of a syntactic layer on `n` qubits: every gate is valid and all touched wire
indices are pairwise distinct. -/
@[expose] def ValidLayerCode (n : ℕ) (L : LayerCode) : Prop :=
  (∀ g ∈ L, ValidGateCode n g) ∧ (L.flatMap gateCodeWires).Nodup

/-- Characterization of `ValidLayerCode`. -/
theorem validLayerCode_iff {n : ℕ} {L : LayerCode} :
    ValidLayerCode n L ↔ (∀ g ∈ L, ValidGateCode n g) ∧ (L.flatMap gateCodeWires).Nodup := by rfl

/-- Well-formedness of a syntactic circuit on `n` qubits. -/
@[expose] def ValidCircuitCode (n : ℕ) (C : CircuitCode) : Prop :=
  ∀ L ∈ C, ValidLayerCode n L

/-- Characterization of `ValidCircuitCode`. -/
theorem validCircuitCode_iff {n : ℕ} {C : CircuitCode} :
    ValidCircuitCode n C ↔ ∀ L ∈ C, ValidLayerCode n L := by rfl

/-- Semantic interpretation of a valid `GateCode` as a `GateOp n`. -/
noncomputable def GateCode.toGateOp {n : ℕ} (g : GateCode) (hg : ValidGateCode n g) :
    GateOp n :=
  if h0 : g.tag = 0 then
    GateOp.single Cslib.Quantum.Gate.hadamard ⟨g.q₁, by rcases hg with h | h <;> omega⟩
  else if h1 : g.tag = 1 then
    GateOp.single Cslib.Quantum.Gate.not ⟨g.q₁, by rcases hg with h | h <;> omega⟩
  else if h2 : g.tag = 2 then
    GateOp.single tGate ⟨g.q₁, by rcases hg with h | h <;> omega⟩
  else if h3 : g.tag = 3 then
    GateOp.two Cslib.Quantum.Gate.cnot
      ⟨g.q₁, by rcases hg with h | h <;> omega⟩
      ⟨g.q₂, by rcases hg with h | h <;> omega⟩
      (by rcases hg with h | h
          · exact absurd h.1 (by omega)
          · exact fun heq ↦ h.2.2.2 (congrArg Fin.val heq))
  else
    GateOp.swap
      ⟨g.q₁, by rcases hg with h | h <;> omega⟩
      ⟨g.q₂, by rcases hg with h | h <;> omega⟩
      (by rcases hg with h | h
          · exact absurd h.1 (by omega)
          · exact fun heq ↦ h.2.2.2 (congrArg Fin.val heq))

/-- Evaluating `GateCode.toGateOp` on tag `0` (Hadamard). -/
theorem GateCode.toGateOp_tag0 {n : ℕ} {g : GateCode} (hg : ValidGateCode n g) (ht : g.tag = 0)
    (h1 : g.q₁ < n) :
    g.toGateOp hg = GateOp.single Cslib.Quantum.Gate.hadamard ⟨g.q₁, h1⟩ := by
  unfold toGateOp; simp [ht]

/-- Evaluating `GateCode.toGateOp` on tag `1` (NOT). -/
theorem GateCode.toGateOp_tag1 {n : ℕ} {g : GateCode} (hg : ValidGateCode n g) (ht : g.tag = 1)
    (h1 : g.q₁ < n) :
    g.toGateOp hg = GateOp.single Cslib.Quantum.Gate.not ⟨g.q₁, h1⟩ := by
  unfold toGateOp; simp [ht]

/-- Evaluating `GateCode.toGateOp` on tag `2` (`T` gate). -/
theorem GateCode.toGateOp_tag2 {n : ℕ} {g : GateCode} (hg : ValidGateCode n g) (ht : g.tag = 2)
    (h1 : g.q₁ < n) :
    g.toGateOp hg = GateOp.single tGate ⟨g.q₁, h1⟩ := by
  unfold toGateOp; simp [ht]

/-- Evaluating `GateCode.toGateOp` on tag `3` (`CNOT`). -/
theorem GateCode.toGateOp_tag3 {n : ℕ} {g : GateCode} (hg : ValidGateCode n g) (ht : g.tag = 3)
    (h1 : g.q₁ < n) (h2 : g.q₂ < n) (hne : (⟨g.q₁, h1⟩ : Fin n) ≠ ⟨g.q₂, h2⟩) :
    g.toGateOp hg = GateOp.two Cslib.Quantum.Gate.cnot ⟨g.q₁, h1⟩ ⟨g.q₂, h2⟩ hne := by
  unfold toGateOp; simp [ht]

/-- Evaluating `GateCode.toGateOp` on tag `4` (`SWAP`). -/
theorem GateCode.toGateOp_tag4 {n : ℕ} {g : GateCode} (hg : ValidGateCode n g) (ht : g.tag = 4)
    (h1 : g.q₁ < n) (h2 : g.q₂ < n) (hne : (⟨g.q₁, h1⟩ : Fin n) ≠ ⟨g.q₂, h2⟩) :
    g.toGateOp hg = GateOp.swap ⟨g.q₁, h1⟩ ⟨g.q₂, h2⟩ hne := by
  unfold toGateOp; simp [ht]

/-- `GateCode.toGateOp` is a SWAP gate iff `g.tag = 4`. -/
theorem GateCode.isSwap_toGateOp {n : ℕ} {g : GateCode} (hg : ValidGateCode n g) :
    (g.toGateOp hg).isSwap = decide (g.tag = 4) := by
  unfold toGateOp
  rcases hg with ⟨ht, _, _⟩ | ⟨ht, _, _, _⟩
  · split_ifs <;> simp <;> omega
  · rcases ht with h | h <;> simp [h]

/-- `GateCode.toGateOp` is injective on valid `GateCode`s. -/
theorem GateCode.toGateOp_injective {n : ℕ} {g₁ g₂ : GateCode}
    (h₁ : ValidGateCode n g₁) (h₂ : ValidGateCode n g₂)
    (heq : g₁.toGateOp h₁ = g₂.toGateOp h₂) :
    g₁ = g₂ := by
  unfold toGateOp at heq
  rcases h₁ with ⟨ht1, hq11, hq12⟩ | ⟨ht1, hq11, hq12, _⟩ <;>
    rcases h₂ with ⟨ht2, hq21, hq22⟩ | ⟨ht2, hq21, hq22, _⟩
  · split_ifs at heq with a0 a1 a2 b0 b1 b2 <;> try omega
    all_goals
      try exact absurd (GateOp.single.inj heq).1 hadamard_ne_not
      try exact absurd (GateOp.single.inj heq).1 hadamard_ne_not.symm
      try exact absurd (GateOp.single.inj heq).1 hadamard_ne_tGate
      try exact absurd (GateOp.single.inj heq).1 hadamard_ne_tGate.symm
      try exact absurd (GateOp.single.inj heq).1 not_ne_tGate
      try exact absurd (GateOp.single.inj heq).1 not_ne_tGate.symm
    · exact GateCode.ext (by omega) (congrArg Fin.val (GateOp.single.inj heq).2) (by omega)
    · exact GateCode.ext (by omega) (congrArg Fin.val (GateOp.single.inj heq).2) (by omega)
    · exact GateCode.ext (by omega) (congrArg Fin.val (GateOp.single.inj heq).2) (by omega)
  · rcases ht2 with h23 | h24 <;> split_ifs at heq <;> simp at heq <;> omega
  · rcases ht1 with h13 | h14 <;> split_ifs at heq <;> simp at heq <;> omega
  · rcases ht1 with h13 | h14 <;> rcases ht2 with h23 | h24
    · simp only [h13, h23, reduceDIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega] at heq
      have hinj := GateOp.two.inj heq
      exact GateCode.ext (by omega) (congrArg Fin.val hinj.2.1) (congrArg Fin.val hinj.2.2)
    · simp only [h13, h24, reduceDIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega] at heq
      cases heq
    · simp only [h14, h23, reduceDIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega] at heq
      cases heq
    · simp only [h14, h24, reduceDIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega] at heq
      have hinj := GateOp.swap.inj heq
      exact GateCode.ext (by omega) (congrArg Fin.val hinj.1) (congrArg Fin.val hinj.2)

/-- Wire membership of `g.toGateOp hg` coincides with membership in `gateCodeWires g`. -/
theorem GateCode.mem_wires_toGateOp_iff {n : ℕ} {g : GateCode} (hg : ValidGateCode n g)
    (v : Fin n) :
    v ∈ (g.toGateOp hg).wires ↔ v.1 ∈ gateCodeWires g := by
  unfold toGateOp gateCodeWires
  rcases hg with ⟨ht, _, _⟩ | ⟨ht, _, _, _⟩
  · split_ifs <;> simp [Fin.ext_iff] <;> omega
  · rcases ht with h | h <;> simp [h, Fin.ext_iff]

/-- Wire relabeling of `GateCode` under a permutation `σ` of `Fin n`. -/
@[expose] def GateCode.mapWires {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : GateCode)
    (hg : ValidGateCode n g) : GateCode :=
  if g.tag < 3 then
    ⟨g.tag, (σ ⟨g.q₁, by rcases hg with h | h <;> omega⟩).1, 0⟩
  else
    ⟨g.tag, (σ ⟨g.q₁, by rcases hg with h | h <;> omega⟩).1,
      (σ ⟨g.q₂, by rcases hg with h | h <;> omega⟩).1⟩

/-- `GateCode.mapWires` on a single-qubit gate (`g.tag < 3`). -/
theorem GateCode.mapWires_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : GateCode}
    (hg : ValidGateCode n g) (ht : g.tag < 3) (h1 : g.q₁ < n) :
    g.mapWires σ hg = ⟨g.tag, (σ ⟨g.q₁, h1⟩).1, 0⟩ := by
  simp [mapWires, ht]

/-- `GateCode.mapWires` on a two-qubit gate (`¬ g.tag < 3`). -/
theorem GateCode.mapWires_of_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : GateCode}
    (hg : ValidGateCode n g) (ht : ¬ g.tag < 3) (h1 : g.q₁ < n) (h2 : g.q₂ < n) :
    g.mapWires σ hg = ⟨g.tag, (σ ⟨g.q₁, h1⟩).1, (σ ⟨g.q₂, h2⟩).1⟩ := by
  simp [mapWires, ht]

/-- `GateCode.mapWires` preserves validity. -/
theorem GateCode.valid_mapWires {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : GateCode}
    (hg : ValidGateCode n g) :
    ValidGateCode n (g.mapWires σ hg) := by
  unfold mapWires
  rcases hg with ⟨ht, h1, h2⟩ | ⟨ht, h1, h2, hne⟩
  · simp only [ht, ite_true]
    exact Or.inl ⟨ht, (σ ⟨g.q₁, h1⟩).2, rfl⟩
  · have hnlt : ¬ g.tag < 3 := by omega
    simp only [hnlt, ite_false]
    refine Or.inr ⟨ht, (σ ⟨g.q₁, h1⟩).2, (σ ⟨g.q₂, h2⟩).2, fun h ↦ hne ?_⟩
    exact congrArg Fin.val (σ.injective (Fin.ext h))

/-- `GateCode.mapWires` commutes with `GateCode.toGateOp`. -/
theorem GateCode.toGateOp_mapWires {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : GateCode}
    (hg : ValidGateCode n g) :
    (g.mapWires σ hg).toGateOp (g.valid_mapWires σ hg) = (g.toGateOp hg).mapWires σ := by
  unfold toGateOp mapWires
  rcases hg with ⟨ht, _, _⟩ | ⟨ht, _, _, _⟩
  · simp only [ht, ite_true]
    split_ifs <;> first | omega | simp
  · have hnlt : ¬ g.tag < 3 := by omega
    simp only [hnlt, ite_false]
    rcases ht with h | h <;> simp [h]

/-- Semantic interpretation of a valid `LayerCode` as a `Layer n`. -/
noncomputable def LayerCode.toLayer {n : ℕ} (L : LayerCode) (hL : ValidLayerCode n L) :
    Layer n where
  gates := L.attach.map fun ⟨g, hg⟩ ↦ g.toGateOp (hL.1 g hg)
  pairwise_disjoint := by
    rw [List.pairwise_map]
    have hpw := (List.nodup_flatMap.mp hL.2).2
    rw [List.pairwise_iff_getElem] at hpw ⊢
    intro i j hi hj hij
    simp only [List.length_attach] at hi hj
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [List.getElem_attach] at hv1 hv2
    rw [GateCode.mem_wires_toGateOp_iff] at hv1 hv2
    exact hpw i j hi hj hij hv1 hv2

/-- Membership in `(L.toLayer hL).gates`. -/
theorem LayerCode.mem_gates_toLayer_iff {n : ℕ} {L : LayerCode} (hL : ValidLayerCode n L)
    (op : GateOp n) :
    op ∈ (L.toLayer hL).gates ↔ ∃ (g : GateCode) (hg : g ∈ L), g.toGateOp (hL.1 g hg) = op := by
  simp only [toLayer, List.mem_map, List.mem_attach, true_and, Subtype.exists]

/-- Empty `LayerCode` evaluates to `Layer.empty n`. -/
@[simp]
theorem LayerCode.toLayer_nil {n : ℕ} (h : ValidLayerCode n []) :
    LayerCode.toLayer [] h = Layer.empty n := by
  apply Layer.ext; simp [LayerCode.toLayer]

/-- Gates of `LayerCode.toLayer (g :: rest) h`. -/
theorem LayerCode.toLayer_cons_gates {n : ℕ} (g : GateCode) (rest : LayerCode)
    (h : ValidLayerCode n (g :: rest)) (hrest : ValidLayerCode n rest) :
    (LayerCode.toLayer (g :: rest) h).gates =
      g.toGateOp (h.1 g List.mem_cons_self) :: (LayerCode.toLayer rest hrest).gates := by
  simp [LayerCode.toLayer, List.attach_cons, List.map_map]

/-- SWAP permutation of `LayerCode.toLayer (g :: rest) h`. -/
theorem LayerCode.toLayer_cons_swapPerm {n : ℕ} (g : GateCode) (rest : LayerCode)
    (h : ValidLayerCode n (g :: rest)) (hrest : ValidLayerCode n rest) :
    (LayerCode.toLayer (g :: rest) h).swapPerm =
      (LayerCode.toLayer rest hrest).swapPerm *
        (g.toGateOp (h.1 g List.mem_cons_self)).swapPerm := by
  have hg_eq : (LayerCode.toLayer (g :: rest) h) =
      Layer.mk ((Layer.singleton (g.toGateOp (h.1 g List.mem_cons_self))).gates ++
          (LayerCode.toLayer rest hrest).gates)
        (by
          have hpw := (LayerCode.toLayer (g :: rest) h).pairwise_disjoint
          simpa [LayerCode.toLayer_cons_gates g rest h hrest] using hpw) := by
    apply Layer.ext
    simpa using LayerCode.toLayer_cons_gates g rest h hrest
  rw [hg_eq, Layer.swapPerm_mk_append, Layer.swapPerm_singleton]

/-- Non-SWAP gates of `LayerCode.toLayer (g :: rest) h`. -/
theorem LayerCode.toLayer_cons_nonSwapGates {n : ℕ} (g : GateCode) (rest : LayerCode)
    (h : ValidLayerCode n (g :: rest)) (hrest : ValidLayerCode n rest) :
    (LayerCode.toLayer (g :: rest) h).nonSwapGates =
      (if g.tag = 4 then [] else [g.toGateOp (h.1 g List.mem_cons_self)]) ++
        (LayerCode.toLayer rest hrest).nonSwapGates := by
  have hg_eq : (LayerCode.toLayer (g :: rest) h) =
      Layer.mk ((Layer.singleton (g.toGateOp (h.1 g List.mem_cons_self))).gates ++
          (LayerCode.toLayer rest hrest).gates)
        (by
          have hpw := (LayerCode.toLayer (g :: rest) h).pairwise_disjoint
          simpa [LayerCode.toLayer_cons_gates g rest h hrest] using hpw) := by
    apply Layer.ext
    simpa using LayerCode.toLayer_cons_gates g rest h hrest
  rw [hg_eq, Layer.nonSwapGates_mk_append, Layer.nonSwapGates_singleton, GateCode.isSwap_toGateOp]
  by_cases h4 : g.tag = 4 <;> simp [h4]

/-- A valid layer is a SWAP layer iff every syntactic gate in `L` has `tag = 4`. -/
theorem LayerCode.isSwapLayer_toLayer_iff {n : ℕ} {L : LayerCode} (hL : ValidLayerCode n L) :
    (L.toLayer hL).IsSwapLayer ↔ ∀ g ∈ L, g.tag = 4 := by
  rw [← Layer.nonSwapGates_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h g hg
    have hns := h (g.toGateOp (hL.1 g hg))
    rw [Layer.mem_nonSwapGates_iff, mem_gates_toLayer_iff] at hns
    have hnot : (g.toGateOp (hL.1 g hg)).isSwap ≠ false := fun hf ↦ hns ⟨⟨g, hg, rfl⟩, hf⟩
    rw [GateCode.isSwap_toGateOp] at hnot
    exact of_decide_eq_true (Bool.eq_true_of_not_eq_false hnot)
  · intro h op hop
    rw [Layer.mem_nonSwapGates_iff, mem_gates_toLayer_iff] at hop
    rcases hop with ⟨⟨g, hg, rfl⟩, hns⟩
    rw [GateCode.isSwap_toGateOp, h g hg] at hns
    simp at hns

/-- `G`-compliance of `L.toLayer hL` on `graphOnFin G`. -/
theorem LayerCode.isCompliant_toLayer_iff {G : Cslib.Complexity.Graph} {L : LayerCode}
    (hL : ValidLayerCode G.distinctVertices.length L) :
    (L.toLayer hL).IsCompliant (graphOnFin G) ↔
      ∀ g ∈ L, g.tag < 3 ∨
        G.adjBool (G.distinctVertices.getD g.q₁ 0) (G.distinctVertices.getD g.q₂ 0) = true := by
  constructor
  · intro h g hg
    have hc := h.mem ((mem_gates_toLayer_iff hL _).mpr ⟨g, hg, rfl⟩)
    unfold GateCode.toGateOp at hc
    rcases hL.1 g hg with ⟨ht, _, _⟩ | ⟨ht, h1, h2, _⟩
    · exact Or.inl ht
    · right
      rcases ht with h3 | h4
      · simp only [h3, reduceDIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega, GateOp.isCompliant_two] at hc
        exact (graphOnFin_adj_iff G ⟨g.q₁, h1⟩ ⟨g.q₂, h2⟩).mp hc
      · simp only [h4, reduceDIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
          show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, GateOp.isCompliant_swap] at hc
        exact (graphOnFin_adj_iff G ⟨g.q₁, h1⟩ ⟨g.q₂, h2⟩).mp hc
  · intro h
    refine Layer.IsCompliant.of_forall fun op hop ↦ ?_
    rcases (mem_gates_toLayer_iff hL op).mp hop with ⟨g, hg, rfl⟩
    unfold GateCode.toGateOp
    rcases hL.1 g hg with ⟨ht, _, _⟩ | ⟨ht, h1, h2, _⟩
    · split_ifs <;> simp <;> omega
    · have hadj : G.adjBool (G.distinctVertices.getD g.q₁ 0)
          (G.distinctVertices.getD g.q₂ 0) = true := by
        rcases h g hg with hlt | ha
        · omega
        · exact ha
      rcases ht with h3 | h4
      · simp only [h3, reduceDIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega, GateOp.isCompliant_two]
        exact (graphOnFin_adj_iff G ⟨g.q₁, h1⟩ ⟨g.q₂, h2⟩).mpr hadj
      · simp only [h4, reduceDIte, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
          show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, GateOp.isCompliant_swap]
        exact (graphOnFin_adj_iff G ⟨g.q₁, h1⟩ ⟨g.q₂, h2⟩).mpr hadj

/-- Semantic interpretation of a valid `CircuitCode` as a `LayeredCircuit n`. -/
noncomputable def CircuitCode.toLayeredCircuit {n : ℕ} (C : CircuitCode)
    (hC : ValidCircuitCode n C) : LayeredCircuit n :=
  C.attach.map fun ⟨L, hL⟩ ↦ L.toLayer (hC L hL)

/-- Empty `CircuitCode` evaluates to the empty `LayeredCircuit`. -/
@[simp]
theorem CircuitCode.toLayeredCircuit_nil {n : ℕ} (h : ValidCircuitCode n []) :
    CircuitCode.toLayeredCircuit [] h = [] := by rfl

/-- `CircuitCode.toLayeredCircuit` on `L :: rest`. -/
theorem CircuitCode.toLayeredCircuit_cons {n : ℕ} (L : LayerCode) (rest : CircuitCode)
    (h : ValidCircuitCode n (L :: rest)) (hrest : ValidCircuitCode n rest) :
    CircuitCode.toLayeredCircuit (L :: rest) h =
      LayerCode.toLayer L (h L List.mem_cons_self) :: CircuitCode.toLayeredCircuit rest hrest := by
  simp [CircuitCode.toLayeredCircuit, List.attach_cons, List.map_map]

/-- Membership in `CircuitCode.toLayeredCircuit C hC`. -/
theorem CircuitCode.mem_toLayeredCircuit_iff {n : ℕ} {C : CircuitCode} (hC : ValidCircuitCode n C)
    (L : Layer n) :
    L ∈ CircuitCode.toLayeredCircuit C hC ↔
      ∃ (M : LayerCode) (hM : M ∈ C), LayerCode.toLayer M (hC M hM) = L := by
  change (L ∈ C.attach.map fun ⟨M, hM⟩ ↦ M.toLayer (hC M hM)) ↔ _
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]

/-- Depth of `C.toLayeredCircuit hC` equals `C.length`. -/
@[simp]
theorem CircuitCode.depth_toLayeredCircuit {n : ℕ} (C : CircuitCode) (hC : ValidCircuitCode n C) :
    LayeredCircuit.depth (C.toLayeredCircuit hC) = C.length := by
  induction C with
  | nil => simp [toLayeredCircuit]
  | cons L rest ih =>
    have hrest : ValidCircuitCode n rest := fun M hM ↦ hC M (List.mem_cons_of_mem _ hM)
    simp only [toLayeredCircuit, List.attach_cons, List.map_cons, List.map_map,
      LayeredCircuit.depth_cons, List.length_cons]
    exact congrArg (· + 1) (ih hrest)

/-- `C.toLayeredCircuit hC` is a SWAP circuit iff every gate in every layer has `tag = 4`. -/
theorem CircuitCode.isSwapCircuit_toLayeredCircuit_iff {n : ℕ} {C : CircuitCode}
    (hC : ValidCircuitCode n C) :
    LayeredCircuit.IsSwapCircuit (C.toLayeredCircuit hC) ↔ ∀ L ∈ C, ∀ g ∈ L, g.tag = 4 := by
  induction C with
  | nil => simp [toLayeredCircuit]
  | cons L rest ih =>
    have hrest : ValidCircuitCode n rest := fun M hM ↦ hC M (List.mem_cons_of_mem _ hM)
    simp only [toLayeredCircuit, List.attach_cons, List.map_cons, List.map_map,
      LayeredCircuit.isSwapCircuit_cons, List.forall_mem_cons]
    exact and_congr (LayerCode.isSwapLayer_toLayer_iff (hC L List.mem_cons_self)) (ih hrest)

/-- `toLayeredCircuit` distributes over list append. -/
theorem CircuitCode.toLayeredCircuit_append {n : ℕ} {C₁ C₂ : CircuitCode}
    (h₁ : ValidCircuitCode n C₁) (h₂ : ValidCircuitCode n C₂)
    (h₁₂ : ValidCircuitCode n (C₁ ++ C₂)) :
    (C₁ ++ C₂).toLayeredCircuit h₁₂ = C₁.toLayeredCircuit h₁ ++ C₂.toLayeredCircuit h₂ := by
  induction C₁ with
  | nil => simp [toLayeredCircuit]
  | cons L rest ih =>
    have hrest : ValidCircuitCode n rest := fun M hM ↦ h₁ M (List.mem_cons_of_mem _ hM)
    have hrest2 : ValidCircuitCode n (rest ++ C₂) := fun M hM ↦ h₁₂ M (List.mem_cons_of_mem _ hM)
    simp only [List.cons_append, toLayeredCircuit, List.attach_cons, List.map_cons, List.map_map]
    congr 1
    exact ih hrest hrest2

/-! ### Depth Overhead Decision Instance and Language (Theorem 11, `thm:depthoverhead_npc`) -/

/-- An instance `(G, C, α)` of the depth overhead decision problem (Theorem 11,
`thm:depthoverhead_npc`). -/
@[ext]
structure DepthOverheadInstance where
  /-- The qubit connectivity graph `G`. -/
  graph : Cslib.Complexity.Graph
  /-- The input layered quantum circuit `C`. -/
  circuit : CircuitCode
  /-- The rational depth overhead threshold `α`. -/
  alpha : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `DepthOverheadInstance` as `(G, (C, α))`. -/
@[expose] def encDepthOverheadInstance : DepthOverheadInstance ↪ List Bool where
  toFun x := encPair encGraph (encPair encCircuitCode encRat) (x.graph, x.circuit, x.alpha)
  inj' a b h := by
    have h' := (encPair encGraph (encPair encCircuitCode encRat)).injective h
    exact DepthOverheadInstance.ext (congrArg Prod.fst h')
      (congrArg (fun p ↦ p.2.1) h') (congrArg (fun p ↦ p.2.2) h')

private theorem computableInPolyTime_depthOverheadInstance_tuple :
    ComputableInPolyTime (fun x : DepthOverheadInstance ↦ (x.graph, x.circuit, x.alpha))
      encDepthOverheadInstance (encPair encGraph (encPair encCircuitCode encRat)) :=
  ComputableInPolyTime.of_eq (f := fun x : DepthOverheadInstance ↦ (x.graph, x.circuit, x.alpha))
    (encIn := encDepthOverheadInstance)
    (encOut := encPair encGraph (encPair encCircuitCode encRat)) fun _ ↦ rfl

attribute [local irreducible] encGateCode encGraph encRat

/-- Projecting `DepthOverheadInstance.graph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_depthOverheadInstance_graph :
    ComputableInPolyTime DepthOverheadInstance.graph encDepthOverheadInstance encGraph :=
  (fst encGraph (encPair encCircuitCode encRat)).comp
    computableInPolyTime_depthOverheadInstance_tuple

/-- Projecting `DepthOverheadInstance.circuit` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_depthOverheadInstance_circuit :
    ComputableInPolyTime DepthOverheadInstance.circuit encDepthOverheadInstance encCircuitCode :=
  ((fst encCircuitCode encRat).comp (snd encGraph (encPair encCircuitCode encRat))).comp
    computableInPolyTime_depthOverheadInstance_tuple

/-- Projecting `DepthOverheadInstance.alpha` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_depthOverheadInstance_alpha :
    ComputableInPolyTime DepthOverheadInstance.alpha encDepthOverheadInstance encRat :=
  ((snd encCircuitCode encRat).comp (snd encGraph (encPair encCircuitCode encRat))).comp
    computableInPolyTime_depthOverheadInstance_tuple

/-- Constructing a `DepthOverheadInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_depthOverheadInstance_mk {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {c : α → CircuitCode} {a : α → ℚ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hc : ComputableInPolyTime c enc encCircuitCode)
    (ha : ComputableInPolyTime a enc encRat) :
    ComputableInPolyTime (fun x ↦ DepthOverheadInstance.mk (g x) (c x) (a x))
      enc encDepthOverheadInstance :=
  (hg.prod (hc.prod ha)).of_enc_eq fun _ ↦ rfl

/-- The depth overhead decision problem (Theorem 11, `thm:depthoverhead_npc`): connected graph `G`,
valid positive-depth circuit `C` on `G`, and `doh(G, C) ≤ α`. -/
def DepthOverheadDecision : Set DepthOverheadInstance :=
  {x | x.graph.induced.Connected ∧
    ∃ hvalid : ValidCircuitCode x.graph.distinctVertices.length x.circuit,
      0 < x.circuit.length ∧
      LayeredCircuit.depthOverheadCircuit (graphOnFin x.graph)
        (x.circuit.toLayeredCircuit hvalid) ≤ (x.alpha : ℝ)}

/-- Membership characterization for `DepthOverheadDecision`. -/
theorem mem_depthOverheadDecision_iff {x : DepthOverheadInstance} :
    x ∈ DepthOverheadDecision ↔
      x.graph.induced.Connected ∧
        ∃ hvalid : ValidCircuitCode x.graph.distinctVertices.length x.circuit,
          0 < x.circuit.length ∧
          LayeredCircuit.depthOverheadCircuit (graphOnFin x.graph)
            (x.circuit.toLayeredCircuit hvalid) ≤ (x.alpha : ℝ) :=
  Iff.rfl

end Papers.arxiv_2402_02403
