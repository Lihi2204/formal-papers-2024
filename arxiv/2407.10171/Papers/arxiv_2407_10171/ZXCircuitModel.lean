module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2407_10171.GraphWidths
public import Papers.arxiv_2407_10171.ZXDiagrams
public import Papers.arxiv_2407_10171.ZXFusion

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Quantum Circuit Model, Lower Bound, and Track Intervals (Section 5)

This module defines the quantum-circuit realization model for ZX-diagrams, proves the
unconditional qubit-count lower bound (`circuit_qubit_count_lower_bound` and
`circuit_qubit_count_lower_bound_of_equiv`) and the fixed-endbags path-decomposition input
bound (`numIn_le_pathDecompWidth`), and sets up the closed integer track intervals used by
`ZXCircuitSynth` and `ZXCircuitOpt` to prove Theorem 7 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`, `main.tex:743-787`).

## Main definitions

* `Papers.arxiv_2407_10171.ZXGate`, `Papers.arxiv_2407_10171.IsSingleSpiderLayer`,
  `Papers.arxiv_2407_10171.IsTwoSpiderLayer`, `Papers.arxiv_2407_10171.ZXGate.MatchesLayer`.
* `Papers.arxiv_2407_10171.ZXQuantumCircuit`, `Papers.arxiv_2407_10171.CircuitRealizesZX`.
* `Papers.arxiv_2407_10171.WireClass`, `Papers.arxiv_2407_10171.wireClass`,
  `Papers.arxiv_2407_10171.IsTrack`, `Papers.arxiv_2407_10171.trackL`,
  `Papers.arxiv_2407_10171.trackR`, `Papers.arxiv_2407_10171.trackLoad`.

## Main results

* `Papers.arxiv_2407_10171.circuit_qubit_count_lower_bound`,
  `Papers.arxiv_2407_10171.circuit_qubit_count_lower_bound_of_equiv`.
* `Papers.arxiv_2407_10171.numIn_le_pathDecompWidth`.
* `Papers.arxiv_2407_10171.trackL_le_trackR`.
-/

public section

namespace Papers.arxiv_2407_10171

/-! ### Quantum circuit model and ZX-diagram realization (`main.tex:188-206, 743-787`) -/

section CircuitModel

/-- A gate layer acting on `q` qubits in the ZX-calculus circuit translation
(`main.tex:188-206, 768-771`). -/
inductive ZXGate (q : ℕ) : Type
  /-- Empty time layer (identity on all qubits). -/
  | noop
  /-- Single-qubit Z spider (`R_Z(α)`, `|+⟩` init, or X-basis measurement). -/
  | rz (target : Fin q) (α : ℝ)
  /-- Single-qubit X spider (`R_X(α)`, `|0⟩` init, or Z-basis measurement). -/
  | rx (target : Fin q) (α : ℝ)
  /-- Two-qubit CNOT: Z spider on `ctrl` linked by a regular wire to X spider on `tgt`. -/
  | cnot (ctrl tgt : Fin q) (hne : ctrl ≠ tgt) (αCtrl αTgt : ℝ)
  /-- Two-qubit CZ: Z spiders on `q₁, q₂` linked by a Hadamard wire. -/
  | cz (q₁ q₂ : Fin q) (hne : q₁ ≠ q₂) (α₁ α₂ : ℝ)
  /-- Two-qubit H-conjugated CZ: X spiders on `q₁, q₂` linked by a Hadamard wire. -/
  | xxH (q₁ q₂ : Fin q) (hne : q₁ ≠ q₂) (α₁ α₂ : ℝ)
  /-- Two-qubit H-conjugated CNOT: Z spider on `ctrl` linked by a Hadamard wire to X on `tgt`. -/
  | cxH (ctrl tgt : Fin q) (hne : ctrl ≠ tgt) (αCtrl αTgt : ℝ)
  /-- Two-qubit same-color spider merge/split (`main.tex:235-250`): two `c`-spiders linked by a
  vertical regular wire. -/
  | mergeSplit (q₁ q₂ : Fin q) (hne : q₁ ≠ q₂) (c : SpiderColor) (α₁ α₂ : ℝ)

/-- Predicate for a single-spider gate layer at time `t` on qubit `q₀` with color `c` and
phase `α`. -/
def IsSingleSpiderLayer {q : ℕ} (D' : ZXDiagram) (qubit : D'.Node → Fin q) (time : D'.Node → ℕ)
    (t : ℕ) (q₀ : Fin q) (c : SpiderColor) (α : ℝ) : Prop :=
  (∃ s : Fin D'.numSpiders,
    time (.spider s) = t ∧ qubit (.spider s) = q₀ ∧ D'.color s = c ∧ D'.phase s = α ∧
    ∀ s' : Fin D'.numSpiders, time (.spider s') = t → s' = s) ∧
  ∀ w : Fin D'.numWires, time (D'.src w) = t → time (D'.tgt w) ≠ t

/-- Predicate for a two-spider gate layer at time `t` on distinct qubits `q₁ ≠ q₂` with colors
`c₁, c₂`, phases `α₁, α₂`, and connecting vertical wire of kind `wk`. -/
def IsTwoSpiderLayer {q : ℕ} (D' : ZXDiagram) (qubit : D'.Node → Fin q) (time : D'.Node → ℕ)
    (t : ℕ) (q₁ q₂ : Fin q) (c₁ c₂ : SpiderColor) (wk : WireKind) (α₁ α₂ : ℝ) : Prop :=
  ∃ (s₁ s₂ : Fin D'.numSpiders) (w : Fin D'.numWires),
    s₁ ≠ s₂ ∧
    time (.spider s₁) = t ∧ qubit (.spider s₁) = q₁ ∧ D'.color s₁ = c₁ ∧ D'.phase s₁ = α₁ ∧
    time (.spider s₂) = t ∧ qubit (.spider s₂) = q₂ ∧ D'.color s₂ = c₂ ∧ D'.phase s₂ = α₂ ∧
    (∀ s' : Fin D'.numSpiders, time (.spider s') = t → s' = s₁ ∨ s' = s₂) ∧
    D'.wireKind w = wk ∧
    ((D'.src w = .spider s₁ ∧ D'.tgt w = .spider s₂) ∨
     (D'.src w = .spider s₂ ∧ D'.tgt w = .spider s₁)) ∧
    ∀ w' : Fin D'.numWires, time (D'.src w') = t → time (D'.tgt w') = t → w' = w

/-- Specification that gate `g` matches time layer `t` of a ZX-diagram `D'` placed at `(qubit,
time)`. -/
def ZXGate.MatchesLayer {q : ℕ} (g : ZXGate q) (D' : ZXDiagram) (qubit : D'.Node → Fin q)
    (time : D'.Node → ℕ) (t : ℕ) : Prop :=
  match g with
  | .noop =>
    (∀ s : Fin D'.numSpiders, time (.spider s) ≠ t) ∧
    (∀ w : Fin D'.numWires, time (D'.src w) = t → time (D'.tgt w) ≠ t)
  | .rz q₀ α => IsSingleSpiderLayer D' qubit time t q₀ .Z α
  | .rx q₀ α => IsSingleSpiderLayer D' qubit time t q₀ .X α
  | .cnot q₁ q₂ _ α₁ α₂ => IsTwoSpiderLayer D' qubit time t q₁ q₂ .Z .X .regular α₁ α₂
  | .cz q₁ q₂ _ α₁ α₂ => IsTwoSpiderLayer D' qubit time t q₁ q₂ .Z .Z .hadamard α₁ α₂
  | .xxH q₁ q₂ _ α₁ α₂ => IsTwoSpiderLayer D' qubit time t q₁ q₂ .X .X .hadamard α₁ α₂
  | .cxH q₁ q₂ _ α₁ α₂ => IsTwoSpiderLayer D' qubit time t q₁ q₂ .Z .X .hadamard α₁ α₂
  | .mergeSplit q₁ q₂ _ c α₁ α₂ => IsTwoSpiderLayer D' qubit time t q₁ q₂ c c .regular α₁ α₂

/-- Unfolding characterization of `ZXGate.MatchesLayer` for `.noop`. -/
theorem ZXGate.matchesLayer_noop_iff {q : ℕ} {D' : ZXDiagram} {qubit : D'.Node → Fin q}
    {time : D'.Node → ℕ} {t : ℕ} :
    (ZXGate.noop (q := q)).MatchesLayer D' qubit time t ↔
      (∀ s : Fin D'.numSpiders, time (.spider s) ≠ t) ∧
      (∀ w : Fin D'.numWires, time (D'.src w) = t → time (D'.tgt w) ≠ t) := by rfl

/-- Unfolding characterization of `ZXGate.MatchesLayer` for `.mergeSplit`. -/
theorem ZXGate.matchesLayer_mergeSplit_iff {q : ℕ} {D' : ZXDiagram} {qubit : D'.Node → Fin q}
    {time : D'.Node → ℕ} {t : ℕ} {q₁ q₂ : Fin q} {hne : q₁ ≠ q₂} {c : SpiderColor} {α₁ α₂ : ℝ} :
    (ZXGate.mergeSplit q₁ q₂ hne c α₁ α₂).MatchesLayer D' qubit time t ↔
      IsTwoSpiderLayer D' qubit time t q₁ q₂ c c .regular α₁ α₂ := by rfl

/-- Unfolding characterization of `IsSingleSpiderLayer`. -/
theorem isSingleSpiderLayer_iff {q : ℕ} {D' : ZXDiagram} {qubit : D'.Node → Fin q}
    {time : D'.Node → ℕ} {t : ℕ} {q₀ : Fin q} {c : SpiderColor} {α : ℝ} :
    IsSingleSpiderLayer D' qubit time t q₀ c α ↔
      (∃ s : Fin D'.numSpiders,
        time (.spider s) = t ∧ qubit (.spider s) = q₀ ∧ D'.color s = c ∧ D'.phase s = α ∧
        ∀ s' : Fin D'.numSpiders, time (.spider s') = t → s' = s) ∧
      ∀ w : Fin D'.numWires, time (D'.src w) = t → time (D'.tgt w) ≠ t := by rfl

/-- Unfolding characterization of `IsTwoSpiderLayer`. -/
theorem isTwoSpiderLayer_iff {q : ℕ} {D' : ZXDiagram} {qubit : D'.Node → Fin q}
    {time : D'.Node → ℕ} {t : ℕ} {q₁ q₂ : Fin q} {c₁ c₂ : SpiderColor} {wk : WireKind}
    {α₁ α₂ : ℝ} :
    IsTwoSpiderLayer D' qubit time t q₁ q₂ c₁ c₂ wk α₁ α₂ ↔
      ∃ (s₁ s₂ : Fin D'.numSpiders) (w : Fin D'.numWires),
        s₁ ≠ s₂ ∧
        time (.spider s₁) = t ∧ qubit (.spider s₁) = q₁ ∧ D'.color s₁ = c₁ ∧ D'.phase s₁ = α₁ ∧
        time (.spider s₂) = t ∧ qubit (.spider s₂) = q₂ ∧ D'.color s₂ = c₂ ∧ D'.phase s₂ = α₂ ∧
        (∀ s' : Fin D'.numSpiders, time (.spider s') = t → s' = s₁ ∨ s' = s₂) ∧
        D'.wireKind w = wk ∧
        ((D'.src w = .spider s₁ ∧ D'.tgt w = .spider s₂) ∨
         (D'.src w = .spider s₂ ∧ D'.tgt w = .spider s₁)) ∧
        ∀ w' : Fin D'.numWires, time (D'.src w') = t → time (D'.tgt w') = t → w' = w := by rfl

/-- A quantum circuit with `numQubits` horizontal qubit lines, designated input and output qubit
wires, and a list of time-ordered gate layers (`main.tex:743-787`). -/
structure ZXQuantumCircuit where
  /-- Total number of qubits used by the circuit. -/
  numQubits : ℕ
  /-- Number of open input wires. -/
  numIn : ℕ
  /-- Number of open output wires. -/
  numOut : ℕ
  /-- Qubit assigned to each open input wire (injective). -/
  inQubits : Fin numIn ↪ Fin numQubits
  /-- Qubit assigned to each open output wire (injective). -/
  outQubits : Fin numOut ↪ Fin numQubits
  /-- Time-ordered sequence of gate layers. -/
  gates : List (ZXGate numQubits)

/-- `CircuitRealizesZX C' D'` asserts that the quantum circuit `C'` realizes the ZX-diagram `D'`
on its `(qubit, time)` grid: inputs sit at `t = 0`, outputs at `t = C'.gates.length + 1`, spiders
at `1 ≤ t ≤ C'.gates.length` with distinct `(qubit, time)` positions, every wire of `D'` is either
a collision-free horizontal qubit wire or a simultaneous vertical two-qubit gate wire, and every
time layer matches the corresponding gate in `C'.gates`. -/
structure CircuitRealizesZX (C' : ZXQuantumCircuit) (D' : ZXDiagram) : Prop where
  /-- Same number of inputs. -/
  hIn : C'.numIn = D'.numIn
  /-- Same number of outputs. -/
  hOut : C'.numOut = D'.numOut
  /-- Existence of a valid `(qubit, time)` grid realization of `D'` on `C'`. -/
  exists_grid :
    ∃ (qubit : D'.Node → Fin C'.numQubits) (time : D'.Node → ℕ),
      (∀ i : Fin D'.numIn, time (.input i) = 0) ∧
      (∀ i : Fin D'.numIn, qubit (.input i) = C'.inQubits (Fin.cast hIn.symm i)) ∧
      (∀ o : Fin D'.numOut, time (.output o) = C'.gates.length + 1) ∧
      (∀ o : Fin D'.numOut, qubit (.output o) = C'.outQubits (Fin.cast hOut.symm o)) ∧
      (∀ s : Fin D'.numSpiders, 1 ≤ time (.spider s) ∧ time (.spider s) ≤ C'.gates.length) ∧
      (∀ u v : D'.Node, time u = time v → qubit u = qubit v → u = v) ∧
      (∀ w : Fin D'.numWires,
        (qubit (D'.src w) = qubit (D'.tgt w) ∧ time (D'.src w) ≠ time (D'.tgt w) ∧
          ∀ u : D'.Node, qubit u = qubit (D'.src w) →
            min (time (D'.src w)) (time (D'.tgt w)) < time u →
            time u < max (time (D'.src w)) (time (D'.tgt w)) → False) ∨
        (time (D'.src w) = time (D'.tgt w) ∧ qubit (D'.src w) ≠ qubit (D'.tgt w) ∧
          (∃ s₁, D'.src w = .spider s₁) ∧ (∃ s₂, D'.tgt w = .spider s₂))) ∧
      (∀ t : Fin C'.gates.length, (C'.gates[t]).MatchesLayer D' qubit time (t.1 + 1))

/-- Construct the single-spider gate (`rz` or `rx`) matching color `c`. -/
def singleSpiderGate {q : ℕ} (target : Fin q) (c : SpiderColor) (α : ℝ) : ZXGate q :=
  match c with
  | .Z => .rz target α
  | .X => .rx target α

/-- `singleSpiderGate` matches any single-spider layer with matching parameters. -/
theorem singleSpiderGate_matchesLayer {q : ℕ} {D' : ZXDiagram} {qubit : D'.Node → Fin q}
    {time : D'.Node → ℕ} {t : ℕ} {target : Fin q} {c : SpiderColor} {α : ℝ}
    (h : IsSingleSpiderLayer D' qubit time t target c α) :
    (singleSpiderGate target c α).MatchesLayer D' qubit time t := by
  cases c <;> exact h

/-- Construct the two-spider gate (`cnot`, `cz`, `xxH`, `cxH`, or `mergeSplit`) matching colors
`c₁, c₂` and wire kind `wk`. -/
def twoSpiderGate {q : ℕ} (q₁ q₂ : Fin q) (hne : q₁ ≠ q₂)
    (c₁ c₂ : SpiderColor) (wk : WireKind) (α₁ α₂ : ℝ) : ZXGate q :=
  match c₁, c₂, wk with
  | .Z, .X, .regular => .cnot q₁ q₂ hne α₁ α₂
  | .X, .Z, .regular => .cnot q₂ q₁ hne.symm α₂ α₁
  | .Z, .Z, .regular => .mergeSplit q₁ q₂ hne .Z α₁ α₂
  | .X, .X, .regular => .mergeSplit q₁ q₂ hne .X α₁ α₂
  | .Z, .Z, .hadamard => .cz q₁ q₂ hne α₁ α₂
  | .X, .X, .hadamard => .xxH q₁ q₂ hne α₁ α₂
  | .Z, .X, .hadamard => .cxH q₁ q₂ hne α₁ α₂
  | .X, .Z, .hadamard => .cxH q₂ q₁ hne.symm α₂ α₁

/-- `twoSpiderGate` matches any two-spider layer with matching parameters. -/
theorem twoSpiderGate_matchesLayer {q : ℕ} {D' : ZXDiagram} {qubit : D'.Node → Fin q}
    {time : D'.Node → ℕ} {t : ℕ} {q₁ q₂ : Fin q} {hne : q₁ ≠ q₂}
    {c₁ c₂ : SpiderColor} {wk : WireKind} {α₁ α₂ : ℝ}
    (h : IsTwoSpiderLayer D' qubit time t q₁ q₂ c₁ c₂ wk α₁ α₂) :
    (twoSpiderGate q₁ q₂ hne c₁ c₂ wk α₁ α₂).MatchesLayer D' qubit time t := by
  have hsym : IsTwoSpiderLayer D' qubit time t q₂ q₁ c₂ c₁ wk α₂ α₁ := by
    obtain ⟨s₁, s₂, w, hne_s, ht1, hq1, hc1, hp1, ht2, hq2, hc2, hp2, hun, hwk, hinc, hwu⟩ := h
    exact ⟨s₂, s₁, w, hne_s.symm, ht2, hq2, hc2, hp2, ht1, hq1, hc1, hp1,
      fun s' hs' ↦ (hun s' hs').symm, hwk, hinc.symm, hwu⟩
  cases c₁ <;> cases c₂ <;> cases wk <;> first | exact h | exact hsym

end CircuitModel

/-! ### Unconditional qubit-count lower bound and path-decomposition input bound -/

section CircuitLowerBound

/-- Any quantum circuit `C'` realizing a ZX-diagram `D'` requires at least
`max D'.pathwidth D'.numOut` qubits (`main.tex:783-786`). -/
theorem circuit_qubit_count_lower_bound {C' : ZXQuantumCircuit} {D' : ZXDiagram}
    (hR : CircuitRealizesZX C' D') :
    D'.pathwidth ≤ C'.numQubits ∧ D'.numOut ≤ C'.numQubits := by
  classical
  have hOut_le : D'.numOut ≤ C'.numQubits := by
    have hcard := Fintype.card_le_of_injective C'.outQubits C'.outQubits.injective
    simp only [Fintype.card_fin] at hcard
    have := hR.hOut; omega
  refine ⟨?_, hOut_le⟩
  obtain ⟨qubit, time, hInT, _, hOutT, _, hSpT, hPosInj, hGeom, _⟩ := hR.exists_grid
  by_cases hQ0 : C'.numQubits = 0
  · rw [hQ0, ZXDiagram.pathwidth_eq,
      fixedEndbagsPathwidth_le_iff D'.disjoint_inputNodes_outputNodes]
    have hEmpty : IsEmpty D'.Node := ⟨fun u ↦ Fin.elim0 (hQ0 ▸ qubit u)⟩
    have hCard0 : Fintype.card D'.Node = 0 := Fintype.card_eq_zero
    have hEmptyFin : IsEmpty (Fin (Fintype.card D'.Node)) := by
      rw [hCard0]; exact Fin.isEmpty
    let f : VertexOrdering D'.Node :=
      Equiv.equivOfIsEmpty D'.Node (Fin (Fintype.card D'.Node))
    refine ⟨f, isFixedEndbagsOrdering_iff.mpr ⟨fun u ↦ isEmptyElim u, fun _ _ _ w ↦ isEmptyElim w,
      fun u ↦ isEmptyElim u⟩, pathwidthOfOrdering_le_iff.mpr fun v ↦ isEmptyElim v⟩
  · let Q := C'.numQubits
    let key : D'.Node → ℕ := fun u ↦ Q * time u + (qubit u).1
    have hkey_inj : Function.Injective key := by
      intro u v heq
      have hqu : (qubit u).1 < Q := (qubit u).isLt
      have hqv : (qubit v).1 < Q := (qubit v).isLt
      have hqt : time u = time v := by
        have h1 : key u / Q = time u := by
          dsimp only [key]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hqu, Nat.add_zero]
        have h2 : key v / Q = time v := by
          dsimp only [key]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hqv, Nat.add_zero]
        rw [← h1, ← h2, heq]
      have hqq : qubit u = qubit v := by
        apply Fin.ext
        have h1 : key u % Q = (qubit u).1 := by
          dsimp only [key]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqu]
        have h2 : key v % Q = (qubit v).1 := by
          dsimp only [key]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqv]
        rw [← h1, ← h2, heq]
      exact hPosInj u v hqt hqq
    obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone key
    have hf_lt : ∀ a b : D'.Node, f a < f b ↔ key a < key b := by
      intro a b; constructor
      · intro hlt; by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
        · exact not_lt_of_gt hlt (hf_mono b a hgt)
        · exact lt_irrefl _ (hkey_inj heq ▸ hlt)
      · exact fun hlt ↦ hf_mono a b hlt
    have hf_le : ∀ a b : D'.Node, f a ≤ f b ↔ key a ≤ key b := fun a b ↦ by
      rw [← not_lt, ← not_lt, hf_lt]
    have htime_lt_key : ∀ a b : D'.Node, time a < time b → key a < key b := by
      intro a b hlt
      have hqa : (qubit a).1 < Q := (qubit a).isLt
      dsimp only [key]
      have hmul : Q * time a + Q ≤ Q * time b := by
        calc Q * time a + Q = Q * (time a + 1) := by ring
          _ ≤ Q * time b := Nat.mul_le_mul_left Q hlt
      omega
    have hkey_le_time : ∀ a b : D'.Node, key a ≤ key b → time a ≤ time b := by
      intro a b hle
      by_contra hgt
      exact not_lt_of_ge hle (htime_lt_key b a (not_le.mp hgt))
    rw [ZXDiagram.pathwidth_eq,
      fixedEndbagsPathwidth_le_iff D'.disjoint_inputNodes_outputNodes]
    refine ⟨f, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩,
      pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
    · intro u hu v hvI hvO
      obtain ⟨i, rfl⟩ := (D'.mem_inputNodes_iff u).mp hu
      rw [hf_lt]; apply htime_lt_key
      cases v with
      | input j => exact absurd ((D'.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
      | spider s => rw [hInT i]; exact (hSpT s).1
      | output o => exact absurd ((D'.mem_outputNodes_iff _).mpr ⟨o, rfl⟩) hvO
    · intro v hvI hvO w hw
      obtain ⟨o, rfl⟩ := (D'.mem_outputNodes_iff w).mp hw
      rw [hf_lt]; apply htime_lt_key
      cases v with
      | input j => exact absurd ((D'.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
      | spider s => rw [hOutT o]; exact Nat.lt_succ_of_le (hSpT s).2
      | output o' => exact absurd ((D'.mem_outputNodes_iff _).mpr ⟨o', rfl⟩) hvO
    · intro u hu w hw
      obtain ⟨i, rfl⟩ := (D'.mem_inputNodes_iff u).mp hu
      obtain ⟨o, rfl⟩ := (D'.mem_outputNodes_iff w).mp hw
      rw [hf_lt]; apply htime_lt_key; rw [hInT i, hOutT o]; omega
    · rw [pathwidthAt_eq_card]
      refine (Finset.card_le_card_of_injOn qubit
        (t := (Finset.univ : Finset (Fin C'.numQubits))) (fun _ _ ↦ Finset.mem_univ _) ?_).trans
        (by simp)
      intro u₁ hu₁ u₂ hu₂ hq_eq
      by_contra hne
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      have haux : ∀ a b : D'.Node,
          f a ≤ f v → f b ≤ f v → key a < key b → qubit a = qubit b →
          (∃ w : D'.Node, f v < f w ∧ D'.signatureGraph.Adj a w) → False := by
        intro a b hav hbv hkab hqab ⟨w, hvw, hadj⟩
        have ht_ab : time a < time b := by
          have hle := hkey_le_time a b hkab.le
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exact absurd (hPosInj a b heq hqab) (by intro h; subst h; exact lt_irrefl _ hkab)
        have htv_b : time b ≤ time v := hkey_le_time b v ((hf_le b v).mp hbv)
        have htv_w : time v ≤ time w := hkey_le_time v w ((hf_lt v w).mp hvw).le
        have hta_w : time a < time w := by omega
        obtain ⟨e, he⟩ := (D'.signatureGraph_adj_iff a w).mp hadj
        rcases hGeom e with ⟨hqe, _, hno⟩ | ⟨hte, _, _, _⟩
        · have hqw : qubit w = qubit a := by
            rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · rw [← hs, ← ht]; exact hqe.symm
            · rw [← hs, ← ht]; exact hqe
          have htb_lt_w : time b < time w := by
            rcases lt_or_eq_of_le (htv_b.trans htv_w) with hlt | heq
            · exact hlt
            · exfalso
              have hkbv : key b ≤ key v := (hf_le b v).mp hbv
              have hkvw : key v < key w := (hf_lt v w).mp hvw
              have hkbw : key b < key w := lt_of_le_of_lt hkbv hkvw
              dsimp only [key] at hkbw
              rw [heq, hqw, hqab] at hkbw
              exact lt_irrefl _ hkbw
          rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · exact hno b (by rw [hs, hqab]) (by rw [hs, ht, min_eq_left hta_w.le]; exact ht_ab)
              (by rw [hs, ht, max_eq_right hta_w.le]; exact htb_lt_w)
          · exact hno b (by rw [hs, hqw, hqab])
              (by rw [hs, ht, min_eq_right hta_w.le]; exact ht_ab)
              (by rw [hs, ht, max_eq_left hta_w.le]; exact htb_lt_w)
        · rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] at hte <;> omega
      rcases lt_or_gt_of_ne (hkey_inj.ne hne) with hlt | hgt
      · exact haux u₁ u₂ h1.1 h2.1 hlt hq_eq h1.2
      · exact haux u₂ u₁ h2.1 h1.1 hgt hq_eq.symm h2.2

/-- Lower bound of Theorem 7 (`main.tex:783-786`): if `D` has no adjacent same-color spiders,
`D'` is fusion-equivalent to `D`, and `C'` realizes `D'`, then `C'` has at least
`max D.pathwidth D.numOut` qubits. -/
theorem circuit_qubit_count_lower_bound_of_equiv {D D' : ZXDiagram} {C' : ZXQuantumCircuit}
    (hno : D.HasNoAdjacentSameColor) (heq : IsFusionEquiv D' D) (hR : CircuitRealizesZX C' D') :
    D.pathwidth ≤ C'.numQubits ∧ D.numOut ≤ C'.numQubits := by
  have hpw := pathwidth_le_of_isFusionEquiv hno heq
  have hio := isFusionEquiv_numIn_numOut heq
  have hlb := circuit_qubit_count_lower_bound hR
  exact ⟨hpw.trans hlb.1, hio.2 ▸ hlb.2⟩

/-- For any fixed-endbags path-decomposition `X` of `D.signatureGraph` of width `≤ pd` with
`D.inputNodes ⊆ X 0`, we always have `D.numIn ≤ pd` (hence `D.numIn < pd + 1`). -/
theorem numIn_le_pathDecompWidth (D : ZXDiagram) {m pd : ℕ} {X : Fin m → Set D.Node}
    (hm : 0 < m) (hPD : D.signatureGraph.IsPathDecompositionOfWidthLe X pd)
    (hI : D.inputNodes ⊆ X ⟨0, hm⟩) :
    D.numIn ≤ pd := by
  classical
  by_cases hIn0 : D.numIn = 0
  · omega
  · by_contra hgt
    let Iset : Finset D.Node := Finset.univ.image (fun i : Fin D.numIn ↦ ZXNode.input i)
    have hIcard : Iset.card = D.numIn := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ ZXNode.input.inj h),
        Finset.card_univ, Fintype.card_fin]
    have hex_bag : ∀ i : Fin D.numIn,
        ∃ (t : Fin m) (v : D.Node), v ∉ Iset ∧ .input i ∈ X t ∧ v ∈ X t := by
      intro i
      obtain ⟨e, he, _⟩ := D.input_deg_one i
      have hex_nb : ∃ v : D.Node, v ∉ Iset ∧ D.signatureGraph.Adj (.input i) v := by
        rcases he with hs | ht
        · refine ⟨D.tgt e, ?_, (D.signatureGraph_adj_iff _ _).mpr ⟨e, Or.inl ⟨hs, rfl⟩⟩⟩
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          exact D.no_in_in e i j ⟨hs, hj.symm⟩
        · refine ⟨D.src e, ?_, (D.signatureGraph_adj_iff _ _).mpr ⟨e, Or.inr ⟨rfl, ht⟩⟩⟩
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          exact D.no_in_in e j i ⟨hj.symm, ht⟩
      obtain ⟨v, hv_not, hadj⟩ := hex_nb
      obtain ⟨t, ht1, ht2⟩ := hPD.1.exists_bag_of_adj hadj
      exact ⟨t, v, hv_not, ht1, ht2⟩
    let bagOf : Fin D.numIn → Fin m := fun i ↦ Classical.choose (hex_bag i)
    have hne_in : (Finset.univ : Finset (Fin D.numIn)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨iStar, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i ↦ (bagOf i).1) hne_in
    obtain ⟨vStar, hvStar_not, _, hvStar_mem⟩ := Classical.choose_spec (hex_bag iStar)
    let Jset : Finset D.Node := insert vStar Iset
    have hsub_star : (Jset : Set D.Node) ⊆ X (bagOf iStar) := by
      intro u hu
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huI
      · exact hvStar_mem
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huI
        obtain ⟨_, _, hj_mem, _⟩ := Classical.choose_spec (hex_bag j)
        have hle_j : bagOf iStar ≤ bagOf j := Fin.le_def.mpr (hmin j (Finset.mem_univ j))
        exact hPD.1.inter_subset_of_le (Fin.le_def.mpr (Nat.zero_le _)) hle_j
          ⟨hI ((D.mem_inputNodes_iff _).mpr ⟨j, rfl⟩), hj_mem⟩
    have hnc := Set.ncard_le_ncard hsub_star (hPD.2 (bagOf iStar)).1
    rw [Set.ncard_coe_finset] at hnc
    have hJcard : Jset.card = D.numIn + 1 := by
      dsimp only [Jset]; rw [Finset.card_insert_of_notMem hvStar_not, hIcard]
    have hle := (hPD.2 (bagOf iStar)).2
    omega

end CircuitLowerBound

/-! ### Wire classification and closed track intervals for interval coloring -/

section TrackIntervals

/-- Classification of a wire in a `ZXDiagram` by its endpoint kinds (`in–out`, `in–spider`,
`spider–out`, or `spider–spider`). -/
inductive WireClass : Type
  /-- Wire connecting an input node directly to an output node. -/
  | inOut
  /-- Wire connecting an input node to a spider. -/
  | inSp
  /-- Wire connecting a spider to an output node. -/
  | spOut
  /-- Wire connecting two spiders. -/
  | spSp
  deriving DecidableEq

/-- Classify wire `e` of `D` by its endpoint kinds. -/
def wireClass (D : ZXDiagram) (e : Fin D.numWires) : WireClass :=
  match D.src e, D.tgt e with
  | .input _, .output _ => .inOut
  | .output _, .input _ => .inOut
  | .input _, .spider _ => .inSp
  | .spider _, .input _ => .inSp
  | .output _, .spider _ => .spOut
  | .spider _, .output _ => .spOut
  | .spider _, .spider _ => .spSp
  | .input _, .input _ => .inOut
  | .output _, .output _ => .inOut

/-- Characterization of `wireClass D e = .inOut`. -/
theorem wireClass_eq_inOut_iff {D : ZXDiagram} {e : Fin D.numWires} :
    wireClass D e = .inOut ↔
      (∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
      (∃ o, D.src e = .output o ∨ D.tgt e = .output o) := by
  unfold wireClass
  cases hs : D.src e <;> cases ht : D.tgt e
  · exact absurd ⟨hs, ht⟩ (D.no_in_in e _ _)
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact absurd ⟨hs, ht⟩ (D.no_out_out e _ _)

/-- Characterization of `wireClass D e = .inSp`. -/
theorem wireClass_eq_inSp_iff {D : ZXDiagram} {e : Fin D.numWires} :
    wireClass D e = .inSp ↔
      (∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
      (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) := by
  unfold wireClass
  cases hs : D.src e <;> cases ht : D.tgt e
  · exact absurd ⟨hs, ht⟩ (D.no_in_in e _ _)
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact absurd ⟨hs, ht⟩ (D.no_out_out e _ _)

/-- Characterization of `wireClass D e = .spOut`. -/
theorem wireClass_eq_spOut_iff {D : ZXDiagram} {e : Fin D.numWires} :
    wireClass D e = .spOut ↔
      (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
      (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) := by
  unfold wireClass
  cases hs : D.src e <;> cases ht : D.tgt e
  · exact absurd ⟨hs, ht⟩ (D.no_in_in e _ _)
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact absurd ⟨hs, ht⟩ (D.no_out_out e _ _)

/-- Characterization of `wireClass D e = .spSp`. -/
theorem wireClass_eq_spSp_iff {D : ZXDiagram} {e : Fin D.numWires} :
    wireClass D e = .spSp ↔
      (∃ s₁, D.src e = .spider s₁) ∧ (∃ s₂, D.tgt e = .spider s₂) := by
  unfold wireClass
  cases hs : D.src e <;> cases ht : D.tgt e
  · exact absurd ⟨hs, ht⟩ (D.no_in_in e _ _)
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact absurd ⟨hs, ht⟩ (D.no_out_out e _ _)

/-- Incidence relation between a spider `s` and a wire `e` of `D`. -/
def incSpider (D : ZXDiagram) (s : Fin D.numSpiders) (e : Fin D.numWires) : Prop :=
  D.src e = .spider s ∨ D.tgt e = .spider s

/-- Unfolding characterization of `incSpider`. -/
theorem incSpider_iff {D : ZXDiagram} {s : Fin D.numSpiders} {e : Fin D.numWires} :
    incSpider D s e ↔ D.src e = .spider s ∨ D.tgt e = .spider s := by rfl

/-- Raw integer copy slot of spider `s` on wire `e` under wire permutation `ord`:
`2 * ord e + 1` for source/boundary wires, and `2 * ord e + 2` for the target spider of a
spider-to-spider wire. -/
def spiderCopySlot (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (s : Fin D.numSpiders) (e : Fin D.numWires) : ℕ :=
  if D.src e = .spider s then 2 * (ord e).1 + 1
  else match D.src e with
    | .spider _ => 2 * (ord e).1 + 2
    | _ => 2 * (ord e).1 + 1

/-- `spiderCopySlot` when `D.src e = .spider s`. -/
theorem spiderCopySlot_eq_of_src {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {e : Fin D.numWires} (h : D.src e = .spider s) :
    spiderCopySlot D ord s e = 2 * (ord e).1 + 1 := by
  simp [spiderCopySlot, h]

/-- `spiderCopySlot` when `D.tgt e = .spider s`. -/
theorem spiderCopySlot_eq_of_tgt {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {e : Fin D.numWires} (h : D.tgt e = .spider s) :
    spiderCopySlot D ord s e =
      match D.src e with | .spider _ => 2 * (ord e).1 + 2 | _ => 2 * (ord e).1 + 1 := by
  have hne : D.src e ≠ .spider s := fun hs ↦ D.loopless e (hs.trans h.symm)
  simp only [spiderCopySlot, hne, ↓reduceIte]
  cases D.src e <;> rfl

/-- Every `spiderCopySlot` lies in `[2 * (ord e).1 + 1, 2 * (ord e).1 + 2]`. -/
theorem spiderCopySlot_bounds {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    (s : Fin D.numSpiders) (e : Fin D.numWires) :
    2 * (ord e).1 + 1 ≤ spiderCopySlot D ord s e ∧
      spiderCopySlot D ord s e ≤ 2 * (ord e).1 + 2 := by
  unfold spiderCopySlot; split_ifs
  · omega
  · cases D.src e <;> simp only <;> omega

/-- Every `spiderCopySlot` is at most `2 * D.numWires`. -/
theorem spiderCopySlot_le {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    (s : Fin D.numSpiders) (e : Fin D.numWires) :
    spiderCopySlot D ord s e ≤ 2 * D.numWires := by
  have h1 := (spiderCopySlot_bounds (ord := ord) s e).2
  have h2 := (ord e).isLt
  omega

/-- Incident `(spider, wire)` pairs receive pairwise distinct `spiderCopySlot` values. -/
theorem spiderCopySlot_inj {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s₁ s₂ : Fin D.numSpiders} {e₁ e₂ : Fin D.numWires}
    (h₁ : incSpider D s₁ e₁) (h₂ : incSpider D s₂ e₂)
    (heq : spiderCopySlot D ord s₁ e₁ = spiderCopySlot D ord s₂ e₂) :
    e₁ = e₂ ∧ s₁ = s₂ := by
  have hr1 := spiderCopySlot_bounds (ord := ord) s₁ e₁
  have hr2 := spiderCopySlot_bounds (ord := ord) s₂ e₂
  have he12 : e₁ = e₂ := ord.injective (Fin.ext (by omega))
  subst he12
  refine ⟨rfl, ?_⟩
  rcases h₁ with hs₁ | ht₁ <;> rcases h₂ with hs₂ | ht₂
  · exact ZXNode.spider.inj (hs₁.symm.trans hs₂)
  · rw [spiderCopySlot_eq_of_src hs₁, spiderCopySlot_eq_of_tgt ht₂] at heq
    simp only [hs₁] at heq
    have heq' : 2 * (ord e₁).1 + 1 = 2 * (ord e₁).1 + 2 := heq
    omega
  · rw [spiderCopySlot_eq_of_tgt ht₁, spiderCopySlot_eq_of_src hs₂] at heq
    simp only [hs₂] at heq
    have heq' : 2 * (ord e₁).1 + 2 = 2 * (ord e₁).1 + 1 := heq
    omega
  · exact ZXNode.spider.inj (ht₁.symm.trans ht₂)

/-- A spider of degree `≥ 2` (incident to at least two distinct wires). -/
def isMultiSpider (D : ZXDiagram) (s : Fin D.numSpiders) : Prop :=
  ∃ e₁ e₂ : Fin D.numWires, e₁ ≠ e₂ ∧ incSpider D s e₁ ∧ incSpider D s e₂

/-- Unfolding characterization of `isMultiSpider`. -/
theorem isMultiSpider_iff {D : ZXDiagram} {s : Fin D.numSpiders} :
    isMultiSpider D s ↔
      ∃ e₁ e₂ : Fin D.numWires, e₁ ≠ e₂ ∧ incSpider D s e₁ ∧ incSpider D s e₂ := by rfl

/-- A degree-`1` spider whose unique incident wire connects two spiders. -/
def isDeg1SpSpider (D : ZXDiagram) (s : Fin D.numSpiders) : Prop :=
  ∃ e : Fin D.numWires, incSpider D s e ∧ wireClass D e = .spSp ∧
    ∀ e', incSpider D s e' → e' = e

/-- Unfolding characterization of `isDeg1SpSpider`. -/
theorem isDeg1SpSpider_iff {D : ZXDiagram} {s : Fin D.numSpiders} :
    isDeg1SpSpider D s ↔
      ∃ e : Fin D.numWires, incSpider D s e ∧ wireClass D e = .spSp ∧
        ∀ e', incSpider D s e' → e' = e := by rfl

/-- An isolated (degree-`0`) spider. -/
def isIsoSpider (D : ZXDiagram) (s : Fin D.numSpiders) : Prop :=
  ∀ e : Fin D.numWires, ¬ incSpider D s e

/-- Unfolding characterization of `isIsoSpider`. -/
theorem isIsoSpider_iff {D : ZXDiagram} {s : Fin D.numSpiders} :
    isIsoSpider D s ↔ ∀ e : Fin D.numWires, ¬ incSpider D s e := by rfl

/-- Minimum `spiderCopySlot` among wires incident to spider `s` (`0` if isolated). -/
noncomputable def minSlot (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (s : Fin D.numSpiders) : ℕ := by
  classical
  exact if h : (Finset.univ.filter (incSpider D s)).Nonempty then
    (Finset.univ.filter (incSpider D s)).inf' h (spiderCopySlot D ord s)
  else 0

/-- Maximum `spiderCopySlot` among wires incident to spider `s` (`0` if isolated). -/
noncomputable def maxSlot (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (s : Fin D.numSpiders) : ℕ := by
  classical
  exact if h : (Finset.univ.filter (incSpider D s)).Nonempty then
    (Finset.univ.filter (incSpider D s)).sup' h (spiderCopySlot D ord s)
  else 0

/-- `minSlot` is at most the slot of any incident wire. -/
theorem minSlot_le_of_inc {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {e : Fin D.numWires} (h : incSpider D s e) :
    minSlot D ord s ≤ spiderCopySlot D ord s e := by
  classical
  have hne : (Finset.univ.filter (incSpider D s)).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  simp only [minSlot, hne, ↓reduceDIte]
  exact Finset.inf'_le (spiderCopySlot D ord s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- The slot of any incident wire is at most `maxSlot`. -/
theorem le_maxSlot_of_inc {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {e : Fin D.numWires} (h : incSpider D s e) :
    spiderCopySlot D ord s e ≤ maxSlot D ord s := by
  classical
  have hne : (Finset.univ.filter (incSpider D s)).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  simp only [maxSlot, hne, ↓reduceDIte]
  exact Finset.le_sup' (spiderCopySlot D ord s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- For any non-isolated spider `s`, some incident wire attains `minSlot`. -/
theorem exists_inc_eq_minSlot {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} (h : ∃ e, incSpider D s e) :
    ∃ e, incSpider D s e ∧ spiderCopySlot D ord s e = minSlot D ord s := by
  classical
  obtain ⟨e₀, he₀⟩ := h
  have hne : (Finset.univ.filter (incSpider D s)).Nonempty :=
    ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hne (spiderCopySlot D ord s)
  exact ⟨e, (Finset.mem_filter.mp he).2, by simp only [minSlot, hne, ↓reduceDIte]; exact hmin.symm⟩

/-- For any non-isolated spider `s`, some incident wire attains `maxSlot`. -/
theorem exists_inc_eq_maxSlot {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} (h : ∃ e, incSpider D s e) :
    ∃ e, incSpider D s e ∧ spiderCopySlot D ord s e = maxSlot D ord s := by
  classical
  obtain ⟨e₀, he₀⟩ := h
  have hne : (Finset.univ.filter (incSpider D s)).Nonempty :=
    ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup' hne (spiderCopySlot D ord s)
  exact ⟨e, (Finset.mem_filter.mp he).2, by simp only [maxSlot, hne, ↓reduceDIte]; exact hmax.symm⟩

/-- Every multi-incident spider has `minSlot < maxSlot`. -/
theorem minSlot_lt_maxSlot_of_multi {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} (hm : isMultiSpider D s) :
    minSlot D ord s < maxSlot D ord s := by
  obtain ⟨e₁, e₂, hne, h1, h2⟩ := hm
  have hle1 := minSlot_le_of_inc (ord := ord) h1
  have hle2 := minSlot_le_of_inc (ord := ord) h2
  have hge1 := le_maxSlot_of_inc (ord := ord) h1
  have hge2 := le_maxSlot_of_inc (ord := ord) h2
  have hslot_ne : spiderCopySlot D ord s e₁ ≠ spiderCopySlot D ord s e₂ := fun heq ↦
    hne (spiderCopySlot_inj h1 h2 heq).1
  omega

/-- Track predicate over `Fin D.numWires ⊕ Fin D.numSpiders`: boundary wires (non-`spSp`) and
spiders that either have degree `≥ 2` or have degree `1` on a spider-to-spider wire. -/
def IsTrack (D : ZXDiagram) : (Fin D.numWires ⊕ Fin D.numSpiders) → Prop
  | .inl e => wireClass D e ≠ .spSp
  | .inr s => isMultiSpider D s ∨ isDeg1SpSpider D s

/-- Unfolding characterization of `IsTrack` on wires. -/
theorem isTrack_inl_iff {D : ZXDiagram} {e : Fin D.numWires} :
    IsTrack D (.inl e) ↔ wireClass D e ≠ .spSp := by rfl

/-- Unfolding characterization of `IsTrack` on spiders. -/
theorem isTrack_inr_iff {D : ZXDiagram} {s : Fin D.numSpiders} :
    IsTrack D (.inr s) ↔ isMultiSpider D s ∨ isDeg1SpSpider D s := by rfl

/-- Left endpoint of the closed integer lifetime interval of track `u`. -/
noncomputable def trackL (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (u : {x // IsTrack D x}) : ℕ := by
  classical
  exact match u.1 with
  | .inl e =>
    match wireClass D e with
    | .inOut => 0
    | .inSp => 0
    | .spOut => 2 * (ord e).1 + 1
    | .spSp => 0
  | .inr s =>
    if isMultiSpider D s then minSlot D ord s
    else if h : ∃ e, incSpider D s e then 2 * (ord (Classical.choose h)).1 + 1
    else 0

/-- Right endpoint of the closed integer lifetime interval of track `u`. -/
noncomputable def trackR (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (u : {x // IsTrack D x}) : ℕ := by
  classical
  exact match u.1 with
  | .inl e =>
    match wireClass D e with
    | .inOut => 2 * D.numWires
    | .inSp => 2 * (ord e).1
    | .spOut => 2 * D.numWires
    | .spSp => 0
  | .inr s =>
    if isMultiSpider D s then maxSlot D ord s - 1
    else if h : ∃ e, incSpider D s e then 2 * (ord (Classical.choose h)).1 + 1
    else 0

/-- `trackL` on an `inOut` wire track equals `0`. -/
theorem trackL_inOut {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {e : Fin D.numWires} {he : IsTrack D (.inl e)} (hw : wireClass D e = .inOut) :
    trackL D ord ⟨.inl e, he⟩ = 0 := by
  dsimp only [trackL]; rw [hw]

/-- `trackR` on an `inOut` wire track equals `2 * D.numWires`. -/
theorem trackR_inOut {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {e : Fin D.numWires} {he : IsTrack D (.inl e)} (hw : wireClass D e = .inOut) :
    trackR D ord ⟨.inl e, he⟩ = 2 * D.numWires := by
  dsimp only [trackR]; rw [hw]

/-- `trackL` on an `inSp` wire track equals `0`. -/
theorem trackL_inSp {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {e : Fin D.numWires} {he : IsTrack D (.inl e)} (hw : wireClass D e = .inSp) :
    trackL D ord ⟨.inl e, he⟩ = 0 := by
  dsimp only [trackL]; rw [hw]

/-- `trackR` on an `inSp` wire track equals `2 * (ord e).1`. -/
theorem trackR_inSp {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {e : Fin D.numWires} {he : IsTrack D (.inl e)} (hw : wireClass D e = .inSp) :
    trackR D ord ⟨.inl e, he⟩ = 2 * (ord e).1 := by
  dsimp only [trackR]; rw [hw]

/-- `trackL` on a `spOut` wire track equals `2 * (ord e).1 + 1`. -/
theorem trackL_spOut {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {e : Fin D.numWires} {he : IsTrack D (.inl e)} (hw : wireClass D e = .spOut) :
    trackL D ord ⟨.inl e, he⟩ = 2 * (ord e).1 + 1 := by
  dsimp only [trackL]; rw [hw]

/-- `trackR` on a `spOut` wire track equals `2 * D.numWires`. -/
theorem trackR_spOut {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {e : Fin D.numWires} {he : IsTrack D (.inl e)} (hw : wireClass D e = .spOut) :
    trackR D ord ⟨.inl e, he⟩ = 2 * D.numWires := by
  dsimp only [trackR]; rw [hw]

/-- `trackL` on a multi-incident spider track equals `minSlot`. -/
theorem trackL_multi {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {hs : IsTrack D (.inr s)} (hm : isMultiSpider D s) :
    trackL D ord ⟨.inr s, hs⟩ = minSlot D ord s := by
  dsimp only [trackL]; simp [hm]

/-- `trackR` on a multi-incident spider track equals `maxSlot - 1`. -/
theorem trackR_multi {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {hs : IsTrack D (.inr s)} (hm : isMultiSpider D s) :
    trackR D ord ⟨.inr s, hs⟩ = maxSlot D ord s - 1 := by
  dsimp only [trackR]; simp [hm]

/-- `trackL` on a degree-1 spider-to-spider track equals `2 * (ord e).1 + 1`. -/
theorem trackL_deg1Sp {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {hs : IsTrack D (.inr s)} {e : Fin D.numWires}
    (hinc : incSpider D s e) (huniq : ∀ e', incSpider D s e' → e' = e) :
    trackL D ord ⟨.inr s, hs⟩ = 2 * (ord e).1 + 1 := by
  have hnotm : ¬ isMultiSpider D s := fun ⟨e₁, e₂, hne, h1, h2⟩ ↦
    hne ((huniq e₁ h1).trans (huniq e₂ h2).symm)
  have hex : ∃ e', incSpider D s e' := ⟨e, hinc⟩
  dsimp only [trackL]; simp only [hnotm, ↓reduceIte, hex, ↓reduceDIte]
  rw [huniq _ (Classical.choose_spec hex)]

/-- `trackR` on a degree-1 spider-to-spider track equals `2 * (ord e).1 + 1`. -/
theorem trackR_deg1Sp {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {s : Fin D.numSpiders} {hs : IsTrack D (.inr s)} {e : Fin D.numWires}
    (hinc : incSpider D s e) (huniq : ∀ e', incSpider D s e' → e' = e) :
    trackR D ord ⟨.inr s, hs⟩ = 2 * (ord e).1 + 1 := by
  have hnotm : ¬ isMultiSpider D s := fun ⟨e₁, e₂, hne, h1, h2⟩ ↦
    hne ((huniq e₁ h1).trans (huniq e₂ h2).symm)
  have hex : ∃ e', incSpider D s e' := ⟨e, hinc⟩
  dsimp only [trackR]; simp only [hnotm, ↓reduceIte, hex, ↓reduceDIte]
  rw [huniq _ (Classical.choose_spec hex)]

/-- Every track interval is nonempty (`trackL ≤ trackR`). -/
theorem trackL_le_trackR (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (u : {x // IsTrack D x}) :
    trackL D ord u ≤ trackR D ord u := by
  classical
  rcases u with ⟨e | s, hu⟩
  · cases hw : wireClass D e
    · rw [trackL_inOut hw, trackR_inOut hw]; exact Nat.zero_le _
    · rw [trackL_inSp hw, trackR_inSp hw]; exact Nat.zero_le _
    · rw [trackL_spOut hw, trackR_spOut hw]; have := (ord e).isLt; omega
    · exact absurd hw hu
  · by_cases hm : isMultiSpider D s
    · rw [trackL_multi hm, trackR_multi hm]
      have hlt := minSlot_lt_maxSlot_of_multi (ord := ord) hm
      omega
    · obtain ⟨e, he, _, huniq⟩ := hu.resolve_left hm
      rw [trackL_deg1Sp he huniq, trackR_deg1Sp he huniq]

/-- Number of tracks covering cut `c` under wire permutation `ord`. -/
noncomputable def trackLoad (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires)
    (c : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : {x // IsTrack D x} ↦
    trackL D ord u ≤ c ∧ c ≤ trackR D ord u).card

/-- Characterization of `trackLoad` via filtered cardinality. -/
theorem trackLoad_eq (D : ZXDiagram) (ord : Fin D.numWires ≃ Fin D.numWires) (c : ℕ) :
    trackLoad D ord c = by
      classical
      exact (Finset.univ.filter fun u : {x // IsTrack D x} ↦
        trackL D ord u ≤ c ∧ c ≤ trackR D ord u).card := by rfl

end TrackIntervals

end Papers.arxiv_2407_10171
