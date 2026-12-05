module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Szczepanik, Emil Zak, "Utilizing
   redundancies in Qubit Hilbert Space to reduce entangling gate counts in the Unitary
   Vibrational Coupled-Cluster Method", arXiv:2412.03955, https://arxiv.org/abs/2412.03955.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03955.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3 Procedure: Relative-Phase Toffoli, `S_j`, `U_m`, and Physical-Subspace Equivalence

This module formalizes the core circuit construction and correctness proof of Section 3 of
Szczepanik and Zak (`arXiv:2412.03955`, `main.tex:372-424`):

- **3-CNOT relative-phase Toffoli (`rtofCircuit`)** (`main.tex:389-395`, Fig. 1): an explicit
  `Cslib.Quantum.Circuit 3` over `{S†, H, T, T†, CNOT}` using exactly `3` CNOT gates.
- **3-qubit mode gate `S_j` (`sGateCircuit`)** (`main.tex:386-406`, eq. `eq:Sj-gate`):
  `CX(q_{2j+1}, q_{2j})` followed by `RTOF({q_0, q_{2j}}, q_{2j+1})` (4 CNOT gates total),
  matching all six basis-state transitions (`main.tex:399-405`) verbatim in both bit values and
  `-i` relative phases, together with an explicit counterexample (`sGateReversed_eval_01_1`)
  showing that the opposite (operator-order) reading fails `main.tex:402`.
- **Basis-change circuit `U_m` (`basisTransformCircuit`)** (`main.tex:382`, eq. `transf_basis`):
  `CX(q_0, q_1)` followed by `∏_{j=1}^{m-1} S_j`, using exactly `4m - 3` CNOT gates and `m - 1`
  `RTOF` gates, proved to satisfy eqs. `eq:Ustate-g` and `eq:Ustate-e` (`main.tex:409-415`) and
  exact control-qubit sparsity on `physicalSubspace m`.
- **Main Equivalence Theorem (`proposedUnitary_eval_eq_on_physicalSubspace`)** (`main.tex:376`,
  eq. `eq:vib_U`): `U_m† · RY(-2θ, {q_1, q_3, …, q_{2m-1}}, q_0) · U_m` equals
  `excitationUnitary m θ` on every state in the `3^m`-dimensional `physicalSubspace m` (matching
  `eq:rot1`–`eq:rot3`), coincides everywhere for `m = 1`, and strictly differs off the physical
  subspace for every `m ≥ 2` when `sin θ ≠ 0` (`proposedUnitary_ne_excitationUnitary_of_two_le`).

## Main definitions

* `Papers.arxiv_2412_03955.mapCircuit`: lifting a `k`-qubit circuit to `n` qubits via an
  embedding `Fin k ↪ Fin n`.
* `Papers.arxiv_2412_03955.rtofCircuit`, `sGateCircuit`, `sGateReversedCircuit`: explicit
  3-qubit circuits for `RTOF`, `S_j`, and its reversed-order variant.
* `Papers.arxiv_2412_03955.basisTransformCircuit`: the `(4m - 3)`-CNOT basis transformation
  `U_m` on `2m` qubits.
* `Papers.arxiv_2412_03955.oddQubits`, `proposedUnitary`: the `m`-control set
  `{q_1, q_3, …, q_{2m-1}}` and the proposed unitary `U_m† · C^m RY(-2θ) · U_m`.

## Main results

* `Papers.arxiv_2412_03955.sGate_eval_00_0` through `sGate_eval_10_1`: exact verification of
  the six `S_j` transition equations (`main.tex:399-405`).
* `Papers.arxiv_2412_03955.basisTransform_eval_ground`, `basisTransform_eval_excited`:
  eqs. `eq:Ustate-g` and `eq:Ustate-e` (`main.tex:409-415`).
* `Papers.arxiv_2412_03955.cnotCount_basisTransformCircuit`: exact CNOT count `4 * m - 3`.
* `Papers.arxiv_2412_03955.proposedUnitary_eval_eq_on_physicalSubspace`: exact equivalence to
  `excitationUnitary m θ` on `physicalSubspace m` (`main.tex:376, 416`).
* `Papers.arxiv_2412_03955.proposedUnitary_ne_excitationUnitary_of_two_le`: strict separation
  on unphysical states for all `m ≥ 2` (`main.tex:369`).
-/

public section

namespace Papers.arxiv_2412_03955

open Cslib.Quantum Matrix Finset

/-! ### Lifting circuits along wire embeddings -/

/-- Lift a `k`-qubit circuit to an `n`-qubit register along an injective wire map
`emb : Fin k ↪ Fin n`. -/
def mapCircuit {k n : ℕ} (emb : Fin k ↪ Fin n) (C : Circuit k) : Circuit n :=
  C.map fun g ↦ ⟨g.arity, g.gate, g.wires.trans emb⟩

theorem place_trans {j k n : ℕ} (A : Fin j ↪ Fin k) (B : Fin k ↪ Fin n)
    (U : unitaryGroup (Fin j → Bool) ℂ) :
    place (A.trans B) U = place B (place A U) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply]
  by_cases hB : ∀ q, (¬ ∃ r : Fin k, B r = q) → y q = x q
  · have hBt : (∀ q, (¬ ∃ r : Fin k, B r = q) → y q = x q) ↔ True := iff_true_intro hB
    simp only [hBt, ↓reduceIte, place_apply]
    have hAB : (∀ q, (¬ ∃ i : Fin j, (A.trans B) i = q) → y q = x q) ↔
        (∀ r : Fin k, (¬ ∃ i : Fin j, A i = r) → (y ∘ B) r = (x ∘ B) r) := by
      constructor
      · intro h r hr
        exact h (B r) fun ⟨i, hi⟩ ↦ hr ⟨i, B.injective hi⟩
      · intro h q hq
        by_cases hmem : ∃ r : Fin k, B r = q
        · obtain ⟨r, rfl⟩ := hmem
          exact h r fun ⟨i, hi⟩ ↦ hq ⟨i, by simp [Function.Embedding.trans_apply, hi]⟩
        · exact hB q hmem
    rw [if_congr hAB rfl rfl]
    rfl
  · have hBf : (∀ q, (¬ ∃ r : Fin k, B r = q) → y q = x q) ↔ False := iff_false_intro hB
    have hABf : ¬ (∀ q, (¬ ∃ i : Fin j, (A.trans B) i = q) → y q = x q) := by
      intro h
      exact hB fun q hq ↦ h q fun ⟨i, hi⟩ ↦ hq ⟨A i, hi⟩
    simp only [hBf, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hABf

theorem mapCircuit_matrix {k n : ℕ} (emb : Fin k ↪ Fin n) (C : Circuit k) :
    Circuit.matrix (mapCircuit emb C) = place emb (Circuit.matrix C) := by
  induction C with
  | nil => simp [mapCircuit]
  | cons g C ih =>
    simp only [mapCircuit, List.map_cons, Circuit.matrix_cons, map_mul]
    rw [← mapCircuit, ih]
    congr 1
    exact place_trans g.wires emb g.gate

theorem cnotCount_mapCircuit {k n : ℕ} (emb : Fin k ↪ Fin n) (C : Circuit k) :
    cnotCount (mapCircuit emb C) = cnotCount C :=
  cnotCount_map_of_arity_eq (fun g ↦ ⟨g.arity, g.gate, g.wires.trans emb⟩) (fun _ ↦ rfl) C

theorem isSingleQubitOrCNOT_mapCircuit {k n : ℕ} (emb : Fin k ↪ Fin n) {C : Circuit k}
    (hC : IsSingleQubitOrCNOTCircuit C) :
    IsSingleQubitOrCNOTCircuit (mapCircuit emb C) :=
  isSingleQubitOrCNOT_map_of_gate_eq (fun g ↦ ⟨g.arity, g.gate, g.wires.trans emb⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hC

/-- Action of a placed `k`-qubit unitary that acts as a phase-permutation on basis states. -/
theorem place_eval_ket_of_monomial {k n : ℕ} (emb : Fin k ↪ Fin n)
    (U : unitaryGroup (Fin k → Bool) ℂ) (x : Fin n → Bool) (c : ℂ) (b : Fin k → Bool)
    (hU : unitaryEquiv U (ket (x ∘ emb)) = c • ket b) :
    unitaryEquiv (place emb U) (ket x) =
      c • ket ((splitEquiv emb).symm (b, (splitEquiv emb x).2)) := by
  ext y
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  have hcol : (unitaryEquiv (place emb U) (ket x)).ofLp y = (place emb U : Matrix _ _ ℂ) y x := by
    simp [unitaryEquiv_apply, mulVec, dotProduct]
  rw [hcol, place_apply]
  have hUcol (z : Fin k → Bool) : (U : Matrix _ _ ℂ) z (x ∘ emb) = if z = b then c else 0 := by
    have hz := congrArg (fun v : Qubits k ↦ v.ofLp z) hU
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hz
  have hkey : y = (splitEquiv emb).symm (b, (splitEquiv emb x).2) ↔
      (∀ j, (¬ ∃ i, emb i = j) → y j = x j) ∧ y ∘ emb = b := by
    rw [Equiv.eq_symm_apply, Prod.ext_iff, splitEquiv_apply_fst, splitEquiv_apply_snd,
      splitEquiv_apply_snd, funext_iff (f := fun j : {j // ¬ ∃ i, emb i = j} ↦ y j)]
    simp only [Subtype.forall]
    exact and_comm
  rw [hUcol (y ∘ emb), if_congr hkey rfl rfl]
  by_cases hoff : ∀ j, (¬ ∃ i, emb i = j) → y j = x j
  · have htrue : (∀ j, (¬ ∃ i, emb i = j) → y j = x j) ↔ True := iff_true_intro hoff
    simp only [htrue, ↓reduceIte, true_and]
    split_ifs <;> ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hoff,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hoff, mul_zero]

/-! ### Relative-phase Toffoli (`rtofCircuit`) and 3-qubit gate `S_j` (`sGateCircuit`) -/

/-- Explicit 3-CNOT relative-phase Toffoli circuit (`main.tex:389-395`, Fig. 1) on wires
`(0 = q_0, 1 = q_{2j}, 2 = q_{2j+1})`, using only `{S†, H, T, T†}` and `3` CNOT gates. -/
noncomputable def rtofCircuit : Circuit 3 :=
  [ place1 phaseSdg 2
  , place1 Gate.hadamard 2
  , place1 phaseTdg 2
  , placeCNOT 1 2 (by decide)
  , place1 Gate.phaseT 2
  , placeCNOT 0 2 (by decide)
  , place1 phaseTdg 2
  , placeCNOT 1 2 (by decide)
  , place1 Gate.phaseT 2
  , place1 Gate.hadamard 2 ]

theorem cnotCount_rtofCircuit : cnotCount rtofCircuit = 3 := by
  simp [rtofCircuit]

theorem length_rtofCircuit : rtofCircuit.length = 10 := by
  simp [rtofCircuit]

theorem isSingleQubitOrCNOT_rtofCircuit : IsSingleQubitOrCNOTCircuit rtofCircuit := by
  unfold rtofCircuit
  repeat' apply isSingleQubitOrCNOT_cons
  · exact isSingleQubitOrCNOT_place1 _ _
  · exact isSingleQubitOrCNOT_place1 _ _
  · exact isSingleQubitOrCNOT_place1 _ _
  · exact isSingleQubitOrCNOT_placeCNOT _ _ _
  · exact isSingleQubitOrCNOT_place1 _ _
  · exact isSingleQubitOrCNOT_placeCNOT _ _ _
  · exact isSingleQubitOrCNOT_place1 _ _
  · exact isSingleQubitOrCNOT_placeCNOT _ _ _
  · exact isSingleQubitOrCNOT_place1 _ _
  · exact isSingleQubitOrCNOT_place1 _ _
  · exact isSingleQubitOrCNOT_nil

/-- Helper computing the action of a diagonal single-qubit gate on a 2-state superposition along
wire `2` of a 3-qubit register. -/
private theorem eval_place1_wire2_superpos (U : Gate 1) (x : Fin 3 → Bool) (a b : ℂ) :
    (place1 U 2).eval (a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) =
      (a * (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false) +
          b * (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ true)) •
          ket (Function.update x 2 false) +
        (a * (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ false) +
          b * (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ true)) •
          ket (Function.update x 2 true) := by
  rw [map_add, map_smul, map_smul, place1_eval_ket, place1_eval_ket]
  simp only [Function.update_self, Function.update_idem]
  module

private theorem eval_placeCNOT_wire2_superpos (c : Fin 3) (hc : c ≠ 2) (x : Fin 3 → Bool)
    (a b : ℂ) :
    (placeCNOT c 2 hc).eval
        (a • ket (Function.update x 2 false) + b • ket (Function.update x 2 true)) =
      (if x c then b else a) • ket (Function.update x 2 false) +
        (if x c then a else b) • ket (Function.update x 2 true) := by
  rw [map_add, map_smul, map_smul, placeCNOT_eval_ket, placeCNOT_eval_ket]
  simp only [Function.update_self, Function.update_of_ne hc, Function.update_idem]
  cases x c <;> simp [add_comm]

/-- Phase factor applied by `rtofCircuit` on basis state `(q_0, q_{2j}, q_{2j+1})`. -/
def rtofPhase (q0 q2j q2j1 : Bool) : ℂ :=
  match q2j1, q2j, q0 with
  | false, false, false => 1
  | false, false, true => 1
  | false, true, false => 1
  | false, true, true => -Complex.I
  | true, false, false => -Complex.I
  | true, false, true => Complex.I
  | true, true, false => -Complex.I
  | true, true, true => 1

/-- Exact action of `rtofCircuit` on every 3-qubit computational basis state
`|q_0, q_{2j}, q_{2j+1}⟩`. -/
theorem rtofCircuit_eval_ket (x : Fin 3 → Bool) :
    Circuit.eval rtofCircuit (ket x) =
      rtofPhase (x 0) (x 1) (x 2) • ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hreal : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      field_simp [h2]
      exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
    exact_mod_cast hreal
  have hω : Complex.exp (Complex.I * (Real.pi / 4)) =
      ((Real.sqrt 2 : ℝ) : ℂ) / 2 * (1 + Complex.I) := by
    rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    norm_cast
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have hωc : Complex.exp (-Complex.I * (Real.pi / 4)) =
      ((Real.sqrt 2 : ℝ) : ℂ) / 2 * (1 - Complex.I) := by
    rw [show -Complex.I * ((Real.pi : ℂ) / 4) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    norm_cast
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hket : ket x =
      (if x 2 then (0 : ℂ) else 1) • ket (Function.update x 2 false) +
        (if x 2 then (1 : ℂ) else 0) • ket (Function.update x 2 true) := by
    cases hx2 : x 2
    · have hfx : Function.update x 2 false = x := by
        funext i; by_cases hi : i = 2 <;> simp [hi, hx2]
      simp [hfx]
    · have htx : Function.update x 2 true = x := by
        funext i; by_cases hi : i = 2 <;> simp [hi, hx2]
      simp [htx]
  rw [hket]
  simp only [rtofCircuit, Circuit.eval_cons, Circuit.eval_nil, eval_place1_wire2_superpos,
    eval_placeCNOT_wire2_superpos, phaseSdg_apply, Gate.hadamard_apply, phaseTdg_apply,
    Gate.phaseT_apply]
  have hRHS (b : Bool) (c : ℂ) :
      c • ket (Function.update x 2 b) =
        (if b then (0 : ℂ) else c) • ket (Function.update x 2 false) +
          (if b then c else 0) • ket (Function.update x 2 true) := by
    cases b <;> simp
  conv_rhs => rw [hRHS]
  refine congrArg₂ (· + · : Qubits 3 → Qubits 3 → Qubits 3)
    (congrArg (fun c : ℂ ↦ c • ket (Function.update x 2 false)) ?_)
    (congrArg (fun c : ℂ ↦ c • ket (Function.update x 2 true)) ?_)
  · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp only [rtofPhase, Bool.false_xor, Bool.true_xor, Bool.and_false, Bool.and_true,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, hω, hωc, hs2] <;>
      grind [Complex.I_sq]
  · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp only [rtofPhase, Bool.false_xor, Bool.true_xor, Bool.and_false, Bool.and_true,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, hω, hωc, hs2] <;>
      grind [Complex.I_sq]

/-- Explicit 4-CNOT circuit for the 3-qubit gate `S_j` (`main.tex:386`, eq. `eq:Sj-gate`, read in
circuit order: `CX(q_{2j+1}, q_{2j})` applied first, followed by `RTOF({q_0, q_{2j}}, q_{2j+1})`),
on wires `(0 = q_0, 1 = q_{2j}, 2 = q_{2j+1})`. -/
noncomputable def sGateCircuit : Circuit 3 :=
  placeCNOT 2 1 (by decide) :: rtofCircuit

theorem cnotCount_sGateCircuit : cnotCount sGateCircuit = 4 := by
  simp [sGateCircuit, cnotCount_rtofCircuit]

theorem isSingleQubitOrCNOT_sGateCircuit : IsSingleQubitOrCNOTCircuit sGateCircuit :=
  isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_placeCNOT _ _ _) isSingleQubitOrCNOT_rtofCircuit

/-- Phase factor produced by `sGateCircuit` on `(q_0, q_{2j}, q_{2j+1})`. -/
def sGatePhase (q0 q2j q2j1 : Bool) : ℂ :=
  rtofPhase q0 (q2j ^^ q2j1) q2j1

/-- Output pair `(q'_{2j}, q'_{2j+1})` produced by `sGateCircuit` on `(q_0, q_{2j}, q_{2j+1})`. -/
def sGateOutPair (q0 q2j q2j1 : Bool) : Bool × Bool :=
  let q2j' := q2j ^^ q2j1
  (q2j', q2j1 ^^ (q0 && q2j'))

/-- Output 3-bit string produced by `sGateCircuit` on `x : Fin 3 → Bool`. -/
def sGateOutBits (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i ↦
    if i = 0 then x 0
    else if i = 1 then (sGateOutPair (x 0) (x 1) (x 2)).1
    else (sGateOutPair (x 0) (x 1) (x 2)).2

/-- Exact action of `sGateCircuit` on every 3-qubit computational basis state `|x⟩`. -/
theorem sGateCircuit_eval_ket (x : Fin 3 → Bool) :
    Circuit.eval sGateCircuit (ket x) =
      sGatePhase (x 0) (x 1) (x 2) • ket (sGateOutBits x) := by
  rw [sGateCircuit, Circuit.eval_cons, placeCNOT_eval_ket, rtofCircuit_eval_ket]
  have hph : rtofPhase (Function.update x 1 (x 1 ^^ x 2) 0)
      (Function.update x 1 (x 1 ^^ x 2) 1) (Function.update x 1 (x 1 ^^ x 2) 2) =
      sGatePhase (x 0) (x 1) (x 2) := by
    simp [sGatePhase, Function.update]
  have hbits :
      Function.update (Function.update x 1 (x 1 ^^ x 2)) 2
        (Function.update x 1 (x 1 ^^ x 2) 2 ^^
          (Function.update x 1 (x 1 ^^ x 2) 0 && Function.update x 1 (x 1 ^^ x 2) 1)) =
      sGateOutBits x := by
    funext i
    fin_cases i <;> simp [sGateOutBits, sGateOutPair, Function.update]
  rw [hph, hbits]

/-- Helper constructing a 3-qubit basis bitstring from `|q_{2j+1} q_{2j}⟩_j |q_0⟩_0` in
little-endian mode order `(wire 0 = q_0, wire 1 = q_{2j}, wire 2 = q_{2j+1})`. -/
def modeTriple (q2j1 q2j q0 : Bool) : Fin 3 → Bool :=
  fun i ↦ if i = 0 then q0 else if i = 1 then q2j else q2j1

/-- **Eq. (14a) (`main.tex:399`)**: `S_j |00⟩_j |0⟩_0 = |00⟩_j |0⟩_0`. -/
theorem sGate_eval_00_0 :
    Circuit.eval sGateCircuit (ket (modeTriple false false false)) =
      ket (modeTriple false false false) := by
  rw [sGateCircuit_eval_ket]
  have hb : sGateOutBits (modeTriple false false false) = modeTriple false false false := by
    funext i; fin_cases i <;> rfl
  simp [sGatePhase, rtofPhase, modeTriple, hb]

/-- **Eq. (14b) (`main.tex:399`)**: `S_j |00⟩_j |1⟩_0 = |00⟩_j |1⟩_0`. -/
theorem sGate_eval_00_1 :
    Circuit.eval sGateCircuit (ket (modeTriple false false true)) =
      ket (modeTriple false false true) := by
  rw [sGateCircuit_eval_ket]
  have hb : sGateOutBits (modeTriple false false true) = modeTriple false false true := by
    funext i; fin_cases i <;> rfl
  simp [sGatePhase, rtofPhase, modeTriple, hb]

/-- **Eq. (15a) (`main.tex:402`)**: `S_j |01⟩_j |0⟩_0 = |01⟩_j |0⟩_0`. -/
theorem sGate_eval_01_0 :
    Circuit.eval sGateCircuit (ket (modeTriple false true false)) =
      ket (modeTriple false true false) := by
  rw [sGateCircuit_eval_ket]
  have hb : sGateOutBits (modeTriple false true false) = modeTriple false true false := by
    funext i; fin_cases i <;> rfl
  simp [sGatePhase, rtofPhase, modeTriple, hb]

/-- **Eq. (15b) (`main.tex:402`)**: `S_j |01⟩_j |1⟩_0 = -i |11⟩_j |1⟩_0`. -/
theorem sGate_eval_01_1 :
    Circuit.eval sGateCircuit (ket (modeTriple false true true)) =
      (-Complex.I) • ket (modeTriple true true true) := by
  rw [sGateCircuit_eval_ket]
  have hb : sGateOutBits (modeTriple false true true) = modeTriple true true true := by
    funext i; fin_cases i <;> rfl
  simp [sGatePhase, rtofPhase, modeTriple, hb]

/-- **Eq. (16a) (`main.tex:405`)**: `S_j |10⟩_j |0⟩_0 = -i |11⟩_j |0⟩_0`. -/
theorem sGate_eval_10_0 :
    Circuit.eval sGateCircuit (ket (modeTriple true false false)) =
      (-Complex.I) • ket (modeTriple true true false) := by
  rw [sGateCircuit_eval_ket]
  have hb : sGateOutBits (modeTriple true false false) = modeTriple true true false := by
    funext i; fin_cases i <;> rfl
  simp [sGatePhase, rtofPhase, modeTriple, hb]

/-- **Eq. (16b) (`main.tex:405`)**: `S_j |10⟩_j |1⟩_0 = |01⟩_j |1⟩_0`. -/
theorem sGate_eval_10_1 :
    Circuit.eval sGateCircuit (ket (modeTriple true false true)) =
      ket (modeTriple false true true) := by
  rw [sGateCircuit_eval_ket]
  have hb : sGateOutBits (modeTriple true false true) = modeTriple false true true := by
    funext i; fin_cases i <;> rfl
  simp [sGatePhase, rtofPhase, modeTriple, hb]

/-- **Reversed-order discrepancy witness (`main.tex:386` vs `main.tex:402`)**: if eq. `eq:Sj-gate`
(`CX(q_{2j+1}, q_{2j}) RTOF({q_0, q_{2j}}, q_{2j+1})`) is evaluated in operator-multiplication
order (right-to-left: `RTOF` first, then `CX`), it maps `|01⟩_j |1⟩_0` to `-i |10⟩_j |1⟩_0` rather
than `-i |11⟩_j |1⟩_0`, contradicting `main.tex:402`. -/
noncomputable def sGateReversedCircuit : Circuit 3 :=
  rtofCircuit ++ [placeCNOT 2 1 (by decide)]

theorem sGateReversed_eval_01_1 :
    Circuit.eval sGateReversedCircuit (ket (modeTriple false true true)) =
      (-Complex.I) • ket (modeTriple true false true) := by
  rw [sGateReversedCircuit, Circuit.eval_append, rtofCircuit_eval_ket, Circuit.eval_cons,
    Circuit.eval_nil, map_smul, placeCNOT_eval_ket]
  have hb :
      Function.update
        (Function.update (modeTriple false true true) 2
          (modeTriple false true true 2 ^^
            (modeTriple false true true 0 && modeTriple false true true 1)))
        1
        (Function.update (modeTriple false true true) 2
            (modeTriple false true true 2 ^^
              (modeTriple false true true 0 && modeTriple false true true 1)) 1 ^^
          Function.update (modeTriple false true true) 2
            (modeTriple false true true 2 ^^
              (modeTriple false true true 0 && modeTriple false true true 1)) 2) =
      modeTriple true false true := by
    funext i; fin_cases i <;> rfl
  rw [hb]
  rfl

theorem sGateReversed_ne_expected_01_1 :
    Circuit.eval sGateReversedCircuit (ket (modeTriple false true true)) ≠
      (-Complex.I) • ket (modeTriple true true true) := by
  rw [sGateReversed_eval_01_1]
  intro h
  have h1 := congrArg (fun v : Qubits 3 ↦ v.ofLp (modeTriple true true true)) h
  have hne : modeTriple true true true ≠ modeTriple true false true := by
    intro heq
    have := congrFun heq 1
    simp [modeTriple] at this
  simp [ket_apply, hne] at h1

/-! ### Basis transformation circuit `U_m` (`transf_basis`) and main equivalence theorem -/

/-- Wire embedding for the `j`-th mode (`1 ≤ j < m`) inside the `2m`-qubit register:
`0 ↦ q_0`, `1 ↦ q_{2j}`, `2 ↦ q_{2j+1}`. -/
def modeEmb {m : ℕ} (j : Fin m) (hj : 1 ≤ j.1) : Fin 3 ↪ Fin (2 * m) :=
  ⟨fun i ↦
      if i = 0 then ⟨0, by omega⟩
      else if i = 1 then ⟨2 * j.1, by omega⟩
      else ⟨2 * j.1 + 1, by omega⟩, by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      (try rfl) <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, Fin.mk.injEq] at hab; omega)⟩

/-- The lifted 4-CNOT circuit implementing `S_j` on mode `j` (`1 ≤ j < m`). -/
noncomputable def sGateModeCircuit {m : ℕ} (j : Fin m) (hj : 1 ≤ j.1) : Circuit (2 * m) :=
  mapCircuit (modeEmb j hj) sGateCircuit

theorem cnotCount_sGateModeCircuit {m : ℕ} (j : Fin m) (hj : 1 ≤ j.1) :
    cnotCount (sGateModeCircuit j hj) = 4 := by
  rw [sGateModeCircuit, cnotCount_mapCircuit, cnotCount_sGateCircuit]

theorem isSingleQubitOrCNOT_sGateModeCircuit {m : ℕ} (j : Fin m) (hj : 1 ≤ j.1) :
    IsSingleQubitOrCNOTCircuit (sGateModeCircuit j hj) :=
  isSingleQubitOrCNOT_mapCircuit _ isSingleQubitOrCNOT_sGateCircuit

/-- Output bitstring after applying `S_j` to a `2m`-qubit basis string `x`. -/
def applySGateBits {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (x : Fin (2 * m) → Bool) :
    Fin (2 * m) → Bool :=
  fun k ↦
    if k.1 = 2 * j.1 then
      (sGateOutPair (x ⟨0, by omega⟩) (x ⟨2 * j.1, by omega⟩) (x ⟨2 * j.1 + 1, by omega⟩)).1
    else if k.1 = 2 * j.1 + 1 then
      (sGateOutPair (x ⟨0, by omega⟩) (x ⟨2 * j.1, by omega⟩) (x ⟨2 * j.1 + 1, by omega⟩)).2
    else x k

theorem sGateModeCircuit_eval_ket {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (hj : 1 ≤ j.1)
    (x : Fin (2 * m) → Bool) :
    Circuit.eval (sGateModeCircuit j hj) (ket x) =
      sGatePhase (x ⟨0, by omega⟩) (x ⟨2 * j.1, by omega⟩) (x ⟨2 * j.1 + 1, by omega⟩) •
        ket (applySGateBits hm j x) := by
  rw [sGateModeCircuit, Circuit.eval, mapCircuit_matrix]
  have he0 : modeEmb j hj 0 = ⟨0, by omega⟩ := rfl
  have he1 : modeEmb j hj 1 = ⟨2 * j.1, by omega⟩ := rfl
  have he2 : modeEmb j hj 2 = ⟨2 * j.1 + 1, by omega⟩ := rfl
  have h3 : unitaryEquiv (Circuit.matrix sGateCircuit) (ket (x ∘ modeEmb j hj)) =
      sGatePhase (x ⟨0, by omega⟩) (x ⟨2 * j.1, by omega⟩) (x ⟨2 * j.1 + 1, by omega⟩) •
        ket (sGateOutBits (x ∘ modeEmb j hj)) := by
    rw [← Circuit.eval]
    simpa only [Function.comp_apply, he0, he1, he2] using sGateCircuit_eval_ket (x ∘ modeEmb j hj)
  rw [place_eval_ket_of_monomial (modeEmb j hj) (Circuit.matrix sGateCircuit) x _ _ h3]
  congr 1
  congr 1
  funext k
  by_cases hk0 : k = modeEmb j hj 0
  · subst hk0
    rw [splitEquiv_symm_apply_wire]
    simp only [sGateOutBits, applySGateBits, Function.comp_apply, ↓reduceIte, he0]
    have hne1 : (0 : ℕ) ≠ 2 * j.1 := by omega
    simp [hne1]
  · by_cases hk1 : k = modeEmb j hj 1
    · subst hk1
      rw [splitEquiv_symm_apply_wire]
      simp [sGateOutBits, applySGateBits, he0, he1, he2]
    · by_cases hk2 : k = modeEmb j hj 2
      · subst hk2
        rw [splitEquiv_symm_apply_wire]
        simp [sGateOutBits, applySGateBits, he0, he1, he2]
      · have hnot : ¬ ∃ i : Fin 3, modeEmb j hj i = k := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hk0 hi.symm
          · exact hk1 hi.symm
          · exact hk2 hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ k hnot, splitEquiv_apply_snd]
        have hne1 : k.1 ≠ 2 * j.1 := fun h ↦ hk1 (Fin.ext h)
        have hne2 : k.1 ≠ 2 * j.1 + 1 := fun h ↦ hk2 (Fin.ext h)
        simp [applySGateBits, hne1, hne2]

/-- The tail product `∏_{j=1}^{m-1} S_j` built iteratively for `r ≤ m - 1` modes `1, …, r`. -/
noncomputable def sGateChain (m : ℕ) (hm : 1 ≤ m) : (r : ℕ) → r ≤ m - 1 → Circuit (2 * m)
  | 0, _ => []
  | r + 1, hr =>
      sGateChain m hm r (by omega) ++ sGateModeCircuit ⟨r + 1, by omega⟩ (by simp)

theorem cnotCount_sGateChain (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ m - 1) :
    cnotCount (sGateChain m hm r hr) = 4 * r := by
  induction r with
  | zero => simp [sGateChain]
  | succ r ih =>
    simp only [sGateChain, cnotCount_append, ih (by omega), cnotCount_sGateModeCircuit]
    omega

theorem isSingleQubitOrCNOT_sGateChain (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ m - 1) :
    IsSingleQubitOrCNOTCircuit (sGateChain m hm r hr) := by
  induction r with
  | zero => exact isSingleQubitOrCNOT_nil
  | succ r ih =>
    exact isSingleQubitOrCNOT_append (ih (by omega)) (isSingleQubitOrCNOT_sGateModeCircuit _ _)

/-- **Basis-transformation circuit `U_m`** (`main.tex:382`, eq. `transf_basis`):
`CX(q_0, q_1)` together with `∏_{j=1}^{m-1} S_j`, using `4m - 3` CNOT gates and `m - 1` `RTOF`
gates. -/
noncomputable def basisTransformCircuit (m : ℕ) (hm : 1 ≤ m) : Circuit (2 * m) :=
  placeCNOT ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; simp [Fin.ext_iff] at h) ::
    sGateChain m hm (m - 1) le_rfl

/-- **Exact CNOT count of `U_m`**: `cnotCount (basisTransformCircuit m hm) = 4 * m - 3`. -/
theorem cnotCount_basisTransformCircuit (m : ℕ) (hm : 1 ≤ m) :
    cnotCount (basisTransformCircuit m hm) = 4 * m - 3 := by
  rw [basisTransformCircuit, cnotCount_cons_placeCNOT, cnotCount_sGateChain]
  omega

theorem isSingleQubitOrCNOT_basisTransformCircuit (m : ℕ) (hm : 1 ≤ m) :
    IsSingleQubitOrCNOTCircuit (basisTransformCircuit m hm) :=
  isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_placeCNOT _ _ _)
    (isSingleQubitOrCNOT_sGateChain m hm (m - 1) le_rfl)

/-- Closed-form bitstring image of `x` under `sGateChain m hm r hr`: modes `1, …, r` are updated
by `sGateOutPair` conditioned on `x 0`, while mode `0` and modes `> r` are untouched. -/
def sGateChainBits (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (x : Fin (2 * m) → Bool) : Fin (2 * m) → Bool :=
  fun k ↦
    if 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r then
      let j : ℕ := k.1 / 2
      if k.1 % 2 = 0 then
        (sGateOutPair (x ⟨0, by omega⟩) (x ⟨2 * j, by omega⟩) (x ⟨2 * j + 1, by omega⟩)).1
      else
        (sGateOutPair (x ⟨0, by omega⟩) (x ⟨2 * j, by omega⟩) (x ⟨2 * j + 1, by omega⟩)).2
    else x k

/-- Closed-form phase factor of `sGateChain m hm r hr` on basis state `x`. -/
def sGateChainPhase (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ m - 1) (x : Fin (2 * m) → Bool) : ℂ :=
  ∏ i : Fin r,
    sGatePhase (x ⟨0, by omega⟩) (x ⟨2 * (i.1 + 1), by omega⟩) (x ⟨2 * (i.1 + 1) + 1, by omega⟩)

theorem sGateChain_eval_ket (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ m - 1)
    (x : Fin (2 * m) → Bool) :
    Circuit.eval (sGateChain m hm r hr) (ket x) =
      sGateChainPhase m hm r hr x • ket (sGateChainBits m hm r x) := by
  induction r with
  | zero =>
    have hb : sGateChainBits m hm 0 x = x := by
      funext k
      simp only [sGateChainBits]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    simp [sGateChain, sGateChainPhase, hb]
  | succ r ih =>
    rw [sGateChain, Circuit.eval_append, ih (by omega), map_smul, sGateModeCircuit_eval_ket hm,
      smul_smul]
    have h0 : sGateChainBits m hm r x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
      simp [sGateChainBits]
    have hev : sGateChainBits m hm r x ⟨2 * (r + 1), by omega⟩ = x ⟨2 * (r + 1), by omega⟩ := by
      have hd : (2 * (r + 1)) / 2 = r + 1 := by omega
      simp [sGateChainBits, hd]
    have hodd :
        sGateChainBits m hm r x ⟨2 * (r + 1) + 1, by omega⟩ = x ⟨2 * (r + 1) + 1, by omega⟩ := by
      have hd : (2 * (r + 1) + 1) / 2 = r + 1 := by omega
      simp [sGateChainBits, hd]
    congr 1
    · rw [h0, hev, hodd]
      simp only [sGateChainPhase, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    · congr 1
      funext k
      simp only [applySGateBits]
      by_cases hk1 : k.1 = 2 * (r + 1)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk1 hn, h0, hev, hodd]
        simp only [sGateChainBits]
        have hcond : 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r + 1 := by omega
        have hm2 : k.1 % 2 = 0 := by omega
        have hd : k.1 / 2 = r + 1 := by omega
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hm2 hn]
        simp only [hd]
      · by_cases hk2 : k.1 = 2 * (r + 1) + 1
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
            ite_eq_left_iff.mpr fun hn ↦ absurd hk2 hn, h0, hev, hodd]
          simp only [sGateChainBits]
          have hcond : 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r + 1 := by omega
          have hm2 : k.1 % 2 ≠ 0 := by omega
          have hd : k.1 / 2 = r + 1 := by omega
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn,
            ite_eq_right_iff.mpr fun h ↦ absurd h hm2]
          simp only [hd]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk2]
          simp only [sGateChainBits]
          have hle : (1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r + 1) ↔ (1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r) := by omega
          rw [if_congr hle rfl rfl]

/-- Closed-form bitstring image of `x` under `basisTransformCircuit m hm` (`U_m`). -/
def basisTransformBits (m : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → Bool) : Fin (2 * m) → Bool :=
  sGateChainBits m hm (m - 1) (Function.update x ⟨1, by omega⟩ (x ⟨1, by omega⟩ ^^ x ⟨0, by omega⟩))

/-- Closed-form phase factor of `basisTransformCircuit m hm` (`U_m`) on basis state `x`. -/
def basisTransformPhase (m : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → Bool) : ℂ :=
  ∏ i : Fin (m - 1),
    sGatePhase (x ⟨0, by omega⟩) (x ⟨2 * (i.1 + 1), by omega⟩) (x ⟨2 * (i.1 + 1) + 1, by omega⟩)

/-- Exact action of `basisTransformCircuit m hm` on every `2m`-qubit computational basis state. -/
theorem basisTransformCircuit_eval_ket (m : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → Bool) :
    Circuit.eval (basisTransformCircuit m hm) (ket x) =
      basisTransformPhase m hm x • ket (basisTransformBits m hm x) := by
  rw [basisTransformCircuit, Circuit.eval_cons, placeCNOT_eval_ket, sGateChain_eval_ket]
  congr 1

/-- **Eq. `eq:Ustate-g` (`main.tex:409`)**:
`U_m |g_m⟩ = (-i)^{m-1} ⊗_{j=1}^{m-1} |11⟩_j |11⟩_0 = (-i)^{m-1} |1⋯1⟩`. -/
theorem basisTransform_eval_ground (m : ℕ) (hm : 1 ≤ m) :
    Circuit.eval (basisTransformCircuit m hm) (groundKet m) =
      (-Complex.I) ^ (m - 1) • ket (fun _ ↦ true) := by
  rw [groundKet_eq, basisTransformCircuit_eval_ket]
  have hph : basisTransformPhase m hm (groundBitstring m) = (-Complex.I) ^ (m - 1) := by
    simp only [basisTransformPhase]
    have hterm : ∀ i : Fin (m - 1),
        sGatePhase (groundBitstring m ⟨0, by omega⟩)
          (groundBitstring m ⟨2 * (i.1 + 1), by omega⟩)
          (groundBitstring m ⟨2 * (i.1 + 1) + 1, by omega⟩) = -Complex.I := by
      intro i
      have h0 : groundBitstring m ⟨0, by omega⟩ = true := by simp [groundBitstring_apply]
      have h1 : groundBitstring m ⟨2 * (i.1 + 1), by omega⟩ = true := by
        simp [groundBitstring_apply]
      have h2 : groundBitstring m ⟨2 * (i.1 + 1) + 1, by omega⟩ = false := by
        simp [groundBitstring_apply]
      rw [h0, h1, h2]
      rfl
    simp [hterm]
  have hbits : basisTransformBits m hm (groundBitstring m) = fun _ ↦ true := by
    funext k
    simp only [basisTransformBits, sGateChainBits]
    by_cases hk : 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ m - 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk hn]
      have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have h2 : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have h3 : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h; omega
      rw [Function.update_of_ne h0, Function.update_of_ne h2, Function.update_of_ne h3]
      have hg0 : groundBitstring m ⟨0, by omega⟩ = true := by simp [groundBitstring_apply]
      have hg2 : groundBitstring m ⟨2 * (k.1 / 2), by omega⟩ = true := by
        simp [groundBitstring_apply]
      have hg3 : groundBitstring m ⟨2 * (k.1 / 2) + 1, by omega⟩ = false := by
        simp [groundBitstring_apply]
      rw [hg0, hg2, hg3]
      split_ifs <;> rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hlt : k.1 = 0 ∨ k.1 = 1 := by omega
      rcases hlt with hk0 | hk1
      · have hkf : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hkf]
        have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h
        rw [Function.update_of_ne hne]
        simp [groundBitstring_apply]
      · have hkf : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hkf]
        rw [Function.update_self]
        simp [groundBitstring_apply]
  rw [hph, hbits]

/-- **Eq. `eq:Ustate-e` (`main.tex:413`)**:
`U_m |e_m⟩ = (-i)^{m-1} ⊗_{j=1}^{m-1} |11⟩_j |10⟩_0` (every qubit is `1` except `q_0 = 0`). -/
theorem basisTransform_eval_excited (m : ℕ) (hm : 1 ≤ m) :
    Circuit.eval (basisTransformCircuit m hm) (excitedKet m) =
      (-Complex.I) ^ (m - 1) • ket (fun k ↦ decide (k.1 ≠ 0)) := by
  rw [excitedKet_eq, basisTransformCircuit_eval_ket]
  have hph : basisTransformPhase m hm (excitedBitstring m) = (-Complex.I) ^ (m - 1) := by
    simp only [basisTransformPhase]
    have hterm : ∀ i : Fin (m - 1),
        sGatePhase (excitedBitstring m ⟨0, by omega⟩)
          (excitedBitstring m ⟨2 * (i.1 + 1), by omega⟩)
          (excitedBitstring m ⟨2 * (i.1 + 1) + 1, by omega⟩) = -Complex.I := by
      intro i
      have h0 : excitedBitstring m ⟨0, by omega⟩ = false := by simp [excitedBitstring_apply]
      have h1 : excitedBitstring m ⟨2 * (i.1 + 1), by omega⟩ = false := by
        simp [excitedBitstring_apply]
      have h2 : excitedBitstring m ⟨2 * (i.1 + 1) + 1, by omega⟩ = true := by
        simp [excitedBitstring_apply]
      rw [h0, h1, h2]
      rfl
    simp [hterm]
  have hbits : basisTransformBits m hm (excitedBitstring m) = fun k ↦ decide (k.1 ≠ 0) := by
    funext k
    simp only [basisTransformBits, sGateChainBits]
    by_cases hk : 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ m - 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hk hn]
      have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have h2 : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have h3 : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h; omega
      rw [Function.update_of_ne h0, Function.update_of_ne h2, Function.update_of_ne h3]
      have he0 : excitedBitstring m ⟨0, by omega⟩ = false := by simp [excitedBitstring_apply]
      have he2 : excitedBitstring m ⟨2 * (k.1 / 2), by omega⟩ = false := by
        simp [excitedBitstring_apply]
      have he3 : excitedBitstring m ⟨2 * (k.1 / 2) + 1, by omega⟩ = true := by
        simp [excitedBitstring_apply]
      rw [he0, he2, he3]
      have hkne : k.1 ≠ 0 := by omega
      simp only [hkne, ne_eq, not_false_eq_true, decide_true]
      split_ifs <;> rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hlt : k.1 = 0 ∨ k.1 = 1 := by omega
      rcases hlt with hk0 | hk1
      · have hkf : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hkf]
        have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h
        rw [Function.update_of_ne hne]
        simp [excitedBitstring_apply]
      · have hkf : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hkf]
        rw [Function.update_self]
        simp [excitedBitstring_apply]
  rw [hph, hbits]

/-- The `m`-element control set `{q_1, q_3, …, q_{2m-1}}` used by `eq:vib_U` (`main.tex:376`). -/
def oddQubits (m : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.image fun j : Fin m ↦ ⟨2 * j.1 + 1, by omega⟩

theorem card_oddQubits (m : ℕ) : (oddQubits m).card = m := by
  rw [oddQubits, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext (by omega)

theorem zero_notMem_oddQubits {m : ℕ} (hm : 1 ≤ m) :
    (⟨0, by omega⟩ : Fin (2 * m)) ∉ oddQubits m := by
  simp only [oddQubits, Finset.mem_image, Finset.mem_univ, true_and, Fin.mk.injEq]
  rintro ⟨j, hj⟩
  omega

theorem mem_oddQubits_iff {m : ℕ} (q : Fin (2 * m)) :
    q ∈ oddQubits m ↔ ∃ j : Fin m, ⟨2 * j.1 + 1, by omega⟩ = q := by
  simp [oddQubits]

/-- **Control-qubit sparsity on `physicalSubspace m`**: for any physical basis bitstring `x`, all
`m` odd-indexed qubits `{q_1, q_3, …, q_{2m-1}}` of `U_m |x⟩` are `1` if and only if
`x = g_m` or `x = e_m`. -/
theorem oddQubits_basisTransformBits_iff {m : ℕ} (hm : 1 ≤ m) {x : Fin (2 * m) → Bool}
    (hx : IsPhysicalBitstring m x) :
    (∀ c ∈ oddQubits m, basisTransformBits m hm x c = true) ↔
      x = groundBitstring m ∨ x = excitedBitstring m := by
  constructor
  · intro hall
    have hq1 : basisTransformBits m hm x ⟨1, by omega⟩ = true :=
      hall ⟨1, by omega⟩ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩)
    have hmode0 : x ⟨1, by omega⟩ ^^ x ⟨0, by omega⟩ = true := by
      simpa [basisTransformBits, sGateChainBits] using hq1
    have hphys0 : ¬ (x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = true) := hx ⟨0, by omega⟩
    have hmodej : ∀ j : Fin m, 1 ≤ j.1 →
        (sGateOutPair (x ⟨0, by omega⟩) (x ⟨2 * j.1, by omega⟩) (x ⟨2 * j.1 + 1, by omega⟩)).2 =
          true := by
      intro j hj
      have hc := hall ⟨2 * j.1 + 1, by omega⟩
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hle : j.1 ≤ m - 1 := by omega
      have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have h2 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have h3 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h; omega
      simp only [basisTransformBits, sGateChainBits, hdiv, hj, hle, and_self, ↓reduceIte, hmod,
        Function.update_of_ne h0, Function.update_of_ne h2, Function.update_of_ne h3] at hc
      exact hc
    cases hx0 : x ⟨0, by omega⟩
    · right
      have hx1 : x ⟨1, by omega⟩ = true := by cases h : x ⟨1, by omega⟩ <;> simp_all
      funext k
      by_cases hk0 : k.1 / 2 = 0
      · have hlt : k.1 = 0 ∨ k.1 = 1 := by omega
        rcases hlt with h | h
        · rw [show k = ⟨0, by omega⟩ from Fin.ext h, hx0]; simp [excitedBitstring_apply]
        · rw [show k = ⟨1, by omega⟩ from Fin.ext h, hx1]; simp [excitedBitstring_apply]
      · let j : Fin m := ⟨k.1 / 2, by omega⟩
        have hj : 1 ≤ j.1 := by dsimp [j]; omega
        have hmj := hmodej j hj
        have hphj := hx j
        rw [hx0] at hmj
        have hpair : x ⟨2 * j.1, by omega⟩ = false ∧ x ⟨2 * j.1 + 1, by omega⟩ = true := by
          cases ha : x ⟨2 * j.1, by omega⟩ <;> cases hb : x ⟨2 * j.1 + 1, by omega⟩ <;>
            simp [sGateOutPair, ha, hb] at hmj hphj ⊢
        by_cases hpar : k.1 % 2 = 0
        · rw [show k = ⟨2 * j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega), hpair.1]
          simp [excitedBitstring_apply]
        · rw [show k = ⟨2 * j.1 + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega), hpair.2]
          simp [excitedBitstring_apply]
    · left
      have hx1 : x ⟨1, by omega⟩ = false := by cases h : x ⟨1, by omega⟩ <;> simp_all
      funext k
      by_cases hk0 : k.1 / 2 = 0
      · have hlt : k.1 = 0 ∨ k.1 = 1 := by omega
        rcases hlt with h | h
        · rw [show k = ⟨0, by omega⟩ from Fin.ext h, hx0]; simp [groundBitstring_apply]
        · rw [show k = ⟨1, by omega⟩ from Fin.ext h, hx1]; simp [groundBitstring_apply]
      · let j : Fin m := ⟨k.1 / 2, by omega⟩
        have hj : 1 ≤ j.1 := by dsimp [j]; omega
        have hmj := hmodej j hj
        have hphj := hx j
        rw [hx0] at hmj
        have hpair : x ⟨2 * j.1, by omega⟩ = true ∧ x ⟨2 * j.1 + 1, by omega⟩ = false := by
          cases ha : x ⟨2 * j.1, by omega⟩ <;> cases hb : x ⟨2 * j.1 + 1, by omega⟩ <;>
            simp [sGateOutPair, ha, hb] at hmj hphj ⊢
        by_cases hpar : k.1 % 2 = 0
        · rw [show k = ⟨2 * j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega), hpair.1]
          simp [groundBitstring_apply]
        · rw [show k = ⟨2 * j.1 + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega), hpair.2]
          simp [groundBitstring_apply]
  · rintro (rfl | rfl)
    · have hG := basisTransform_eval_ground m hm
      rw [groundKet_eq, basisTransformCircuit_eval_ket] at hG
      intro c _
      have hne : (-Complex.I) ^ (m - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
      have heq : basisTransformBits m hm (groundBitstring m) = fun _ ↦ true := by
        by_contra hneq
        have h0 := congrArg (fun v : Qubits (2 * m) ↦ v.ofLp (fun _ ↦ true)) hG
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Ne.symm hneq,
          ↓reduceIte, mul_zero, mul_one] at h0
        exact hne h0.symm
      rw [heq]
    · have hE := basisTransform_eval_excited m hm
      rw [excitedKet_eq, basisTransformCircuit_eval_ket] at hE
      intro c hc
      have hne : (-Complex.I) ^ (m - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
      have heq : basisTransformBits m hm (excitedBitstring m) = fun k ↦ decide (k.1 ≠ 0) := by
        by_contra hneq
        have h0 := congrArg (fun v : Qubits (2 * m) ↦ v.ofLp (fun k ↦ decide (k.1 ≠ 0))) hE
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Ne.symm hneq,
          ↓reduceIte, mul_zero, mul_one] at h0
        exact hne h0.symm
      rw [heq]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      simp

/-- The proposed decomposed `m`-excitation unitary (`main.tex:376`, eq. `eq:vib_U`):
`U_m† · RY(-2θ, {q_1, q_3, …, q_{2m-1}}, q_0) · U_m`.
Here the rotation angle `-2θ` corresponds to the textbook convention `RY(φ) = exp(-i (φ/2) Y)`
so that `RY(-2θ) = exp(i θ Y)` maps `|1⟩ ↦ cos θ |1⟩ + sin θ |0⟩` and
`|0⟩ ↦ -sin θ |1⟩ + cos θ |0⟩`, matching `eq:rot1` and `eq:rot2` verbatim. -/
noncomputable def proposedUnitary (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    unitaryGroup (Fin (2 * m) → Bool) ℂ :=
  (Circuit.matrix (basisTransformCircuit m hm))⁻¹ *
    multiControlledRY (oddQubits m) ⟨0, by omega⟩ (zero_notMem_oddQubits hm) (-2 * θ) *
    Circuit.matrix (basisTransformCircuit m hm)

theorem proposedUnitary_eq (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    proposedUnitary m hm θ =
      (Circuit.matrix (basisTransformCircuit m hm))⁻¹ *
        multiControlledRY (oddQubits m) ⟨0, by omega⟩ (zero_notMem_oddQubits hm) (-2 * θ) *
        Circuit.matrix (basisTransformCircuit m hm) := by
  rfl

/-- **Main Theorem of Section 3 (`main.tex:376, 416`, eq. `eq:vib_U`)**: for every excitation
level `m ≥ 1`, every angle `θ : ℝ`, and every state `ψ ∈ physicalSubspace m` of the
`3^m`-dimensional direct-mapping physical subspace, the proposed unitary acts identically to the
exact `m`-excitation unitary `U_m(θ) = exp [θ (|e_m⟩⟨g_m| - |g_m⟩⟨e_m|)]`. -/
theorem proposedUnitary_eval_eq_on_physicalSubspace {m : ℕ} (hm : 1 ≤ m) (θ : ℝ)
    {ψ : Qubits (2 * m)} (hψ : ψ ∈ physicalSubspace m) :
    unitaryEquiv (proposedUnitary m hm θ) ψ = unitaryEquiv (excitationUnitary m θ) ψ := by
  let L₁ : Qubits (2 * m) →ₗ[ℂ] Qubits (2 * m) :=
    (unitaryEquiv (proposedUnitary m hm θ)).toLinearMap
  let L₂ : Qubits (2 * m) →ₗ[ℂ] Qubits (2 * m) :=
    (unitaryEquiv (excitationUnitary m θ)).toLinearMap
  change L₁ ψ = L₂ ψ
  refine (eqOn_physicalSubspace_iff L₁ L₂).mpr (fun x hx ↦ ?_) ψ hψ
  change unitaryEquiv (proposedUnitary m hm θ) (ket x) =
    unitaryEquiv (excitationUnitary m θ) (ket x)
  have hUinv : ∀ φ : Qubits (2 * m),
      unitaryEquiv (Circuit.matrix (basisTransformCircuit m hm))⁻¹
        (Circuit.eval (basisTransformCircuit m hm) φ) = φ := by
    intro φ
    rw [Circuit.eval, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]
  have hstep : unitaryEquiv (proposedUnitary m hm θ) (ket x) =
      unitaryEquiv (Circuit.matrix (basisTransformCircuit m hm))⁻¹
        (unitaryEquiv
          (multiControlledRY (oddQubits m) ⟨0, by omega⟩ (zero_notMem_oddQubits hm) (-2 * θ))
          (Circuit.eval (basisTransformCircuit m hm) (ket x))) := by
    simp only [proposedUnitary, Circuit.eval, unitaryEquiv_mul]
  rw [hstep]
  by_cases hxg : x = groundBitstring m
  · subst hxg
    have hG := basisTransform_eval_ground m hm
    have hE := basisTransform_eval_excited m hm
    have hinvG : unitaryEquiv (Circuit.matrix (basisTransformCircuit m hm))⁻¹
        ((-Complex.I) ^ (m - 1) • ket (fun _ ↦ true)) = groundKet m := by
      rw [← hG, hUinv]
    have hinvE : unitaryEquiv (Circuit.matrix (basisTransformCircuit m hm))⁻¹
        ((-Complex.I) ^ (m - 1) • ket (fun k ↦ decide (k.1 ≠ 0))) = excitedKet m := by
      rw [← hE, hUinv]
    have hupd : Function.update (fun _ : Fin (2 * m) ↦ true) ⟨0, by omega⟩ false =
        fun k ↦ decide (k.1 ≠ 0) := by
      funext k
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk; simp
      · have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [Function.update_of_ne hk, hk0]
    rw [← groundKet_eq, excitationUnitary_apply_ground hm θ,
      hG, map_smul, multiControlledRY_eval_ket_of_all _ _ _ _ (fun _ _ ↦ rfl)]
    simp only [show (-2 * θ) / 2 = -θ by ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      neg_neg, Bool.not_true, ↓reduceIte, hupd, smul_add, smul_smul, map_add]
    rw [mul_comm ((-Complex.I) ^ (m - 1)) _, mul_comm ((-Complex.I) ^ (m - 1)) _,
      mul_smul, mul_smul, map_smul, hinvG, map_smul, hinvE]
  · by_cases hxe : x = excitedBitstring m
    · subst hxe
      have hG := basisTransform_eval_ground m hm
      have hE := basisTransform_eval_excited m hm
      have hinvG : unitaryEquiv (Circuit.matrix (basisTransformCircuit m hm))⁻¹
          ((-Complex.I) ^ (m - 1) • ket (fun _ ↦ true)) = groundKet m := by
        rw [← hG, hUinv]
      have hinvE : unitaryEquiv (Circuit.matrix (basisTransformCircuit m hm))⁻¹
          ((-Complex.I) ^ (m - 1) • ket (fun k ↦ decide (k.1 ≠ 0))) = excitedKet m := by
        rw [← hE, hUinv]
      have hall : ∀ c ∈ oddQubits m, (fun k : Fin (2 * m) ↦ decide (k.1 ≠ 0)) c = true := by
        intro c hc
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
        simp
      have hupd : Function.update (fun k : Fin (2 * m) ↦ decide (k.1 ≠ 0)) ⟨0, by omega⟩ true =
          fun _ ↦ true := by
        funext k
        by_cases hk : k = ⟨0, by omega⟩
        · subst hk; simp
        · have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
          simp [Function.update_of_ne hk, hk0]
      have hd0 : decide ((⟨0, by omega⟩ : Fin (2 * m)).1 ≠ 0) = false := by simp
      rw [← excitedKet_eq,
        excitationUnitary_apply_excited hm θ, hE, map_smul,
        multiControlledRY_eval_ket_of_all _ _ _ _ hall]
      simp only [show (-2 * θ) / 2 = -θ by ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
        hd0, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hupd, smul_add, smul_smul, map_add]
      rw [mul_comm ((-Complex.I) ^ (m - 1)) _, mul_comm ((-Complex.I) ^ (m - 1)) _,
        mul_smul, mul_smul, map_smul, hinvE, map_smul, hinvG, add_comm, neg_smul]
    · rw [excitationUnitary_apply_ket_of_ne hm θ hxg hxe]
      have hnot : ¬ ∀ c ∈ oddQubits m, basisTransformBits m hm x c = true := by
        rw [oddQubits_basisTransformBits_iff hm hx]
        exact not_or.mpr ⟨hxg, hxe⟩
      have hUket := basisTransformCircuit_eval_ket m hm x
      rw [hUket, map_smul, multiControlledRY_eval_ket_of_not_all _ _ _ _ hnot, ← hUket, hUinv]

/-- For `m = 1` (single excitation), `proposedUnitary` agrees with `excitationUnitary` on the
entire 4-dimensional 2-qubit Hilbert space (not only on the 3-dimensional physical subspace). -/
theorem proposedUnitary_eq_excitationUnitary_one (θ : ℝ) :
    proposedUnitary 1 le_rfl θ = excitationUnitary 1 θ := by
  have hvec : ∀ x : Fin 2 → Bool,
      unitaryEquiv (proposedUnitary 1 le_rfl θ) (ket x) =
        unitaryEquiv (excitationUnitary 1 θ) (ket x) := by
    intro x
    by_cases hx : IsPhysicalBitstring 1 x
    · exact proposedUnitary_eval_eq_on_physicalSubspace le_rfl θ (ket_mem_physicalSubspace hx)
    · have h11 : x = fun _ ↦ true := by
        funext i
        have hnot : ∃ j : Fin 1,
            x ⟨2 * j.1, by omega⟩ = true ∧ x ⟨2 * j.1 + 1, by omega⟩ = true := by
          by_contra hall
          exact hx fun j hj ↦ hall ⟨j, hj⟩
        obtain ⟨j, hj0, hj1⟩ := hnot
        have hjz : j.1 = 0 := by omega
        fin_cases i
        · simpa [hjz] using hj0
        · simpa [hjz] using hj1
      subst h11
      have hng : (fun _ : Fin 2 ↦ true) ≠ groundBitstring 1 := by
        intro h; have := congrFun h 1; simp [groundBitstring_apply] at this
      have hne : (fun _ : Fin 2 ↦ true) ≠ excitedBitstring 1 := by
        intro h; have := congrFun h 0; simp [excitedBitstring_apply] at this
      rw [excitationUnitary_apply_ket_of_ne le_rfl θ hng hne]
      have hUinv : ∀ φ : Qubits 2,
          unitaryEquiv (Circuit.matrix (basisTransformCircuit 1 le_rfl))⁻¹
            (Circuit.eval (basisTransformCircuit 1 le_rfl) φ) = φ := by
        intro φ
        rw [Circuit.eval, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]
      have hstep : unitaryEquiv (proposedUnitary 1 le_rfl θ) (ket (fun _ ↦ true)) =
          unitaryEquiv (Circuit.matrix (basisTransformCircuit 1 le_rfl))⁻¹
            (unitaryEquiv
              (multiControlledRY (oddQubits 1) ⟨0, by omega⟩
                (zero_notMem_oddQubits le_rfl) (-2 * θ))
              (Circuit.eval (basisTransformCircuit 1 le_rfl) (ket (fun _ ↦ true)))) := by
        simp only [proposedUnitary, Circuit.eval, unitaryEquiv_mul]
      rw [hstep, basisTransformCircuit_eval_ket]
      have hnot : ¬ ∀ c ∈ oddQubits 1, basisTransformBits 1 le_rfl (fun _ ↦ true) c = true := by
        intro hall
        have h1 := hall ⟨1, by omega⟩
          (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩)
        simp [basisTransformBits, sGateChainBits] at h1
      rw [map_smul, multiControlledRY_eval_ket_of_not_all _ _ _ _ hnot,
        ← basisTransformCircuit_eval_ket, hUinv]
  apply Subtype.ext
  ext y x
  have h := congrArg (fun v : Qubits 2 ↦ v.ofLp y) (hvec x)
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h

/-- **Strict subspace restriction for `m ≥ 2` (`main.tex:369`)**: for every `m ≥ 2` and every `θ`
with `sin θ ≠ 0`, the proposed unitary differs from `excitationUnitary m θ` on the unphysical
subspace (witnessed by placing mode `1` in the forbidden state `|11⟩_1` and all other modes in
`|01⟩_j`). -/
theorem proposedUnitary_ne_excitationUnitary_of_two_le {m : ℕ} (hm : 2 ≤ m) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    proposedUnitary m (by omega) θ ≠ excitationUnitary m θ := by
  let xBad : Fin (2 * m) → Bool := fun k ↦
    if k.1 = 2 ∨ k.1 = 3 then true else groundBitstring m k
  have hng : xBad ≠ groundBitstring m := by
    intro h
    have h3 := congrFun h ⟨3, by omega⟩
    simp [xBad, groundBitstring_apply] at h3
  have hne : xBad ≠ excitedBitstring m := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [xBad, excitedBitstring_apply, groundBitstring_apply] at h0
  have hall : ∀ c ∈ oddQubits m, basisTransformBits m (by omega) xBad c = true := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases hj0 : j.1 = 0
    · simp [basisTransformBits, sGateChainBits, xBad, groundBitstring_apply, hj0]
    · have h1 : 1 ≤ j.1 := by omega
      have hle : j.1 ≤ m - 1 := by omega
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hu0 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have hu2 : (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h
      have hu3 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := by
        intro h; simp [Fin.ext_iff] at h; omega
      simp only [basisTransformBits, sGateChainBits, hdiv, h1, hle, and_self, ↓reduceIte, hmod,
        Function.update_of_ne hu0, Function.update_of_ne hu2, Function.update_of_ne hu3]
      by_cases hj1 : j.1 = 1
      · simp [xBad, groundBitstring_apply, hj1, sGateOutPair]
      · have hne2 : 2 * j.1 ≠ 2 ∧ 2 * j.1 ≠ 3 := by omega
        have hne3 : 2 * j.1 + 1 ≠ 2 ∧ 2 * j.1 + 1 ≠ 3 := by omega
        simp [xBad, groundBitstring_apply, hne2.1, hne2.2, hne3.1, hne3.2, sGateOutPair]
  intro heq
  have hact := congrArg (fun U ↦ unitaryEquiv U (ket xBad)) heq
  rw [excitationUnitary_apply_ket_of_ne (by omega) θ hng hne] at hact
  have hstep :
      unitaryEquiv
          (multiControlledRY (oddQubits m) ⟨0, by omega⟩
            (zero_notMem_oddQubits (by omega)) (-2 * θ))
          (Circuit.eval (basisTransformCircuit m (by omega)) (ket xBad)) =
        Circuit.eval (basisTransformCircuit m (by omega)) (ket xBad) := by
    have hmul := congrArg (Circuit.eval (basisTransformCircuit m (by omega))) hact
    simpa only [proposedUnitary, Circuit.eval, ← unitaryEquiv_mul, mul_assoc, mul_inv_cancel_left]
      using hmul
  rw [basisTransformCircuit_eval_ket, map_smul,
    multiControlledRY_eval_ket_of_all _ _ _ _ hall] at hstep
  have hph_ne : basisTransformPhase m (by omega) xBad ≠ 0 := by
    simp only [basisTransformPhase]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    cases xBad ⟨0, by omega⟩ <;> cases xBad ⟨2 * (i.1 + 1), by omega⟩ <;>
      cases xBad ⟨2 * (i.1 + 1) + 1, by omega⟩ <;>
      simp [sGatePhase, rtofPhase, Complex.I_ne_zero]
  have hket_eq := smul_right_injective (Qubits (2 * m)) hph_ne hstep
  have hflip := congrArg
    (fun v : Qubits (2 * m) ↦
      v.ofLp (Function.update (basisTransformBits m (by omega) xBad) ⟨0, by omega⟩
        (!basisTransformBits m (by omega) xBad ⟨0, by omega⟩))) hket_eq
  have hne_upd :
      Function.update (basisTransformBits m (by omega) xBad) ⟨0, by omega⟩
        (!basisTransformBits m (by omega) xBad ⟨0, by omega⟩) ≠
      basisTransformBits m (by omega) xBad := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply, hne_upd, ↓reduceIte, mul_zero, zero_add, mul_one,
    show (-2 * θ) / 2 = -θ by ring, Real.sin_neg, Complex.ofReal_neg, neg_neg] at hflip
  cases hb : basisTransformBits m (by omega) xBad ⟨0, by omega⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, neg_eq_zero, Complex.ofReal_eq_zero] at hflip
    exact hsin hflip
  · simp only [hb, ↓reduceIte, Complex.ofReal_eq_zero] at hflip
    exact hsin hflip

end Papers.arxiv_2412_03955
