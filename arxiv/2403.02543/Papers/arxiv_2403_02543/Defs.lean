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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for PDQMA, DQMA, PCP over General Alphabets, and Hidden-Variable Theories

This module formalizes all core mathematical definitions from *PDQMA = DQMA = NEXP: QMA With
Hidden Variables and Non-collapsing Measurements* (`arXiv:2403.02543`):

- General-alphabet PCP verifiers and classes `PCPAlpha` and `PCPAlphaPoly`.
- Quantum circuits with `{CNOT, R_y(π/8), Measure}` gates, exact branching semantics,
  `PDQPVerifier`, and `PDQMA`.
- Hidden-variable theories `HiddenVariableTheory`, the Marginalization, Indifference, and
  Robustness axioms, hidden-variable history distributions `hiddenVariableHistoryProb`,
  `DQPVerifier`, `DQMA`, `DQPQPoly`, and `ALL`.
- Pairwise independent hash families (`PairwiseIndependentHash`, referencing
  `Cslib.Probability.IsPairwiseIndependentHash`).

## Main definitions

* `Papers.arxiv_2403_02543.PCPAlphaVerifier`, `PCPAlpha`, `PCPAlphaPoly`:
  probabilistically checkable proofs over an arbitrary finite alphabet `Γ`.
* `Papers.arxiv_2403_02543.PDQPGate`, `evalBranches`, `PDQPVerifier`, `PDQMA`:
  two-phase quantum verifiers with non-collapsing computational-basis sampling.
* `Papers.arxiv_2403_02543.HiddenVariableTheory`, `MarginalizationAxiom`, `IndifferenceAxiom`,
  `RobustnessAxiom`, `IsValidHiddenVariableTheory`: hidden-variable theories and axioms.
* `Papers.arxiv_2403_02543.DQPGate`, `hiddenVariableHistoryProb`, `DQPVerifier`, `DQMA`,
  `DQPQPoly`, `ALL`: dynamical quantum Merlin–Arthur and dynamical quantum advice classes.
* `Papers.arxiv_2403_02543.PairwiseIndependentHash`: 1-to-1 alias of
  `Cslib.Probability.IsPairwiseIndependentHash`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM
open Finset Matrix Real
open scoped ComplexOrder

/-! ### General-Alphabet Probabilistically Checkable Proofs (Definition `def:pcp`) -/

/-- Canonical binary encoding of `Fin k` via `encNat ∘ Fin.val`. -/
@[expose] def encFin (k : ℕ) : Fin k ↪ List Bool :=
  ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

theorem encFin_apply (k : ℕ) (i : Fin k) : encFin k i = encNat i.val := rfl

/-- A nonadaptive PCP verifier making queries to an oracle over alphabet `Γ`. -/
structure PCPAlphaVerifier (α Γ : Type) where
  /-- Number of random bits used on instance `a`. -/
  coins : α → ℕ
  /-- Oracle query positions as a function of the instance and random bitstring. -/
  queries : α × List Bool → List ℕ
  /-- Boolean verdict given instance, random bitstring, and oracle responses. -/
  verdict : (α × List Bool) × List Γ → Bool

namespace PCPAlphaVerifier

variable {α Γ : Type}

/-- Responses of an oracle `pf : ℕ → Γ` at the queried positions `is`. -/
@[expose] def answers (pf : ℕ → Γ) (is : List ℕ) : List Γ :=
  is.map pf

theorem answers_eq (pf : ℕ → Γ) (is : List ℕ) : answers pf is = is.map pf := rfl

@[simp] theorem length_answers (pf : ℕ → Γ) (is : List ℕ) :
    (answers pf is).length = is.length :=
  List.length_map _

/-- Whether `V` accepts instance `a` with oracle `pf` on random string `ρ`. -/
@[expose] def accepts (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) (ρ : List Bool) : Bool :=
  V.verdict ((a, ρ), answers pf (V.queries (a, ρ)))

theorem accepts_eq (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) (ρ : List Bool) :
    V.accepts a pf ρ = V.verdict ((a, ρ), answers pf (V.queries (a, ρ))) := rfl

/-- Number of random strings of length `V.coins a` on which `V` accepts `(a, pf)`. -/
@[expose] def acceptCount (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) : ℕ :=
  Cslib.Complexity.acceptCount (fun x => V.accepts x.1 pf x.2) a (V.coins a)

theorem acceptCount_eq (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) :
    V.acceptCount a pf =
      Cslib.Complexity.acceptCount (fun x => V.accepts x.1 pf x.2) a (V.coins a) := rfl

/-- Acceptance probability of `V` on `(a, pf)` over uniform coins of length `V.coins a`. -/
@[expose] noncomputable def acceptProb (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) : ℝ :=
  (V.acceptCount a pf : ℝ) / 2 ^ V.coins a

theorem acceptProb_eq (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) :
    V.acceptProb a pf = (V.acceptCount a pf : ℝ) / 2 ^ V.coins a := rfl

theorem acceptCount_le_two_pow (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) :
    V.acceptCount a pf ≤ 2 ^ V.coins a :=
  Cslib.Complexity.acceptCount_le_two_pow

theorem acceptProb_nonneg (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) :
    0 ≤ V.acceptProb a pf := by
  unfold acceptProb
  positivity

theorem acceptProb_le_one (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) :
    V.acceptProb a pf ≤ 1 := by
  rw [acceptProb, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast V.acceptCount_le_two_pow a pf

theorem one_le_acceptProb_iff (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) :
    1 ≤ V.acceptProb a pf ↔
      ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a pf ρ = true := by
  have hcnt : V.acceptCount a pf = 2 ^ V.coins a ↔
      ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a pf ρ = true := by
    unfold acceptCount Cslib.Complexity.acceptCount
    rw [← BitString.countP_enumList (V.coins a) (fun ρ => V.accepts a pf ρ),
      ← BitString.length_enumList (V.coins a), List.countP_eq_length]
    simp only [BitString.mem_enumList]
  rw [← hcnt, acceptProb, le_div_iff₀ (by positivity), one_mul]
  exact ⟨fun h => le_antisymm (V.acceptCount_le_two_pow a pf) (mod_cast h),
    fun h => mod_cast h.ge⟩

/-- Polynomial-time computability of a general-alphabet PCP verifier. -/
structure PolyTime (enc : α ↪ List Bool) (encΓ : Γ ↪ List Bool)
    (V : PCPAlphaVerifier α Γ) : Prop where
  /-- Coin count computable in polynomial time (binary). -/
  coins : ComputableInPolyTime V.coins enc encNat
  /-- Query list computable in polynomial time (binary addresses). -/
  queries : ComputableInPolyTime V.queries (encPair enc encBits) (encList encNat)
  /-- Verdict computable in polynomial time. -/
  verdict : ComputableInPolyTime V.verdict (encPair (encPair enc encBits) (encList encΓ)) encBool

end PCPAlphaVerifier

/-- Exact verifier specification for `PCP_{c, s}[r, q]_Γ`: at most `r n` coins, at most `q n`
queries, completeness `≥ c`, soundness `≤ s`. -/
structure IsPCPAlphaVerifier {α Γ : Type} (enc : α ↪ List Bool) (c s : ℝ) (r q : ℕ → ℕ)
    (V : PCPAlphaVerifier α Γ) (A : Set α) : Prop where
  /-- Randomness bound on instances of encoded length `n`. -/
  coins_le : ∀ a, V.coins a ≤ r (enc a).length
  /-- Exact query bound on instances of encoded length `n`. -/
  length_queries_le :
    ∀ a (ρ : List Bool), ρ.length = V.coins a → (V.queries (a, ρ)).length ≤ q (enc a).length
  /-- Completeness: every yes-instance has an oracle accepted with probability at least `c`. -/
  complete : ∀ a ∈ A, ∃ pf : ℕ → Γ, c ≤ V.acceptProb a pf
  /-- Soundness: every no-instance accepts every oracle with probability at most `s`. -/
  sound : ∀ a ∉ A, ∀ pf : ℕ → Γ, V.acceptProb a pf ≤ s

/-- The complexity class `PCP_{c, s}[r, q]_Γ` with explicit randomness and query bounds. -/
@[expose] def PCPAlpha {α Γ : Type} (c s : ℝ) (r q : ℕ → ℕ)
    (encΓ : Γ ↪ List Bool) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ V : PCPAlphaVerifier α Γ, V.PolyTime enc encΓ ∧ IsPCPAlphaVerifier enc c s r q V A}

/-- The complexity class `PCP_{c, s}[poly(n), q]_Γ` with polynomially many random bits and
at most `q` oracle queries over alphabet `Γ`. -/
@[expose] def PCPAlphaPoly {α Γ : Type} (c s : ℝ) (q : ℕ)
    (encΓ : Γ ↪ List Bool) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (V : PCPAlphaVerifier α Γ) (k d : ℕ),
    V.PolyTime enc encΓ ∧
    IsPCPAlphaVerifier enc c s (fun n => k * (n + 1) ^ d) (fun _ => q) V A}

theorem PCPAlphaPoly_mono_thresholds {α Γ : Type} {c c' s s' : ℝ} {q : ℕ}
    {encΓ : Γ ↪ List Bool} {enc : α ↪ List Bool} (hc : c' ≤ c) (hs : s ≤ s') :
    PCPAlphaPoly c s q encΓ enc ⊆ PCPAlphaPoly c' s' q encΓ enc := by
  rintro A ⟨V, k, d, hpt, hV⟩
  exact ⟨V, k, d, hpt, ⟨hV.coins_le, hV.length_queries_le,
    fun a ha => let ⟨pf, hpf⟩ := hV.complete a ha; ⟨pf, hc.trans hpf⟩,
    fun a ha pf => (hV.sound a ha pf).trans hs⟩⟩

/-! ### PDQMA and Non-Collapsing Measurement Verifiers (Definition `def:pdqma`) -/

/-- The single-qubit real rotation by angle `θ`:
`[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
@[expose] noncomputable def rotGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = false ∧ x 0 = false then (cos θ : ℂ)
      else if y 0 = false ∧ x 0 = true then -(sin θ : ℂ)
      else if y 0 = true ∧ x 0 = false then (sin θ : ℂ)
      else (cos θ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = false ∧ z 0 = false then (cos θ : ℂ)
          else if y 0 = false ∧ z 0 = true then -(sin θ : ℂ)
          else if y 0 = true ∧ z 0 = false then (sin θ : ℂ)
          else (cos θ : ℂ)) *
        star (if x 0 = false ∧ z 0 = false then (cos θ : ℂ)
          else if x 0 = false ∧ z 0 = true then -(sin θ : ℂ)
          else if x 0 = true ∧ z 0 = false then (sin θ : ℂ)
          else (cos θ : ℂ))) =
        ∑ b : Bool,
          (if y 0 = false ∧ b = false then (cos θ : ℂ)
            else if y 0 = false ∧ b = true then -(sin θ : ℂ)
            else if y 0 = true ∧ b = false then (sin θ : ℂ)
            else (cos θ : ℂ)) *
          star (if x 0 = false ∧ b = false then (cos θ : ℂ)
            else if x 0 = false ∧ b = true then -(sin θ : ℂ)
            else if x 0 = true ∧ b = false then (sin θ : ℂ)
            else (cos θ : ℂ)) :=
      Fintype.sum_equiv eqv1 _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    have hcs : (cos θ : ℂ) * (cos θ : ℂ) + (sin θ : ℂ) * (sin θ : ℂ) = 1 := by
      exact_mod_cast (by nlinarith [cos_sq_add_sin_sq θ] : cos θ * cos θ + sin θ * sin θ = 1)
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
        star_neg, Complex.star_def, Complex.conj_ofReal]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs⟩

@[simp] theorem rotGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = false ∧ x 0 = false then (cos θ : ℂ)
      else if y 0 = false ∧ x 0 = true then -(sin θ : ℂ)
      else if y 0 = true ∧ x 0 = false then (sin θ : ℂ)
      else (cos θ : ℂ) := by
  rfl

/-- The single-qubit `π / 8` rotation gate used in `PDQMA`. -/
@[expose] noncomputable def rotPi8Gate : Gate 1 := rotGate (π / 8)

theorem rotPi8Gate_eq : rotPi8Gate = rotGate (π / 8) := rfl

theorem rotGate_add (θ₁ θ₂ : ℝ) : rotGate θ₁ * rotGate θ₂ = rotGate (θ₁ + θ₂) := by
  apply Subtype.ext
  ext y x
  change ((rotGate θ₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rotGate θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x =
    (rotGate (θ₁ + θ₂) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  rw [Matrix.mul_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv eqv1 _ (fun b =>
    (rotGate θ₁ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ => b) *
      (rotGate θ₂ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) x)
    (fun z => by
      have hz : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Fin.eq_zero i]
      simp [eqv1, hz]), Fintype.sum_bool]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [rotGate_apply, hy, hx, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      false_and, ↓reduceIte, Real.cos_add, Real.sin_add, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul] <;> ring

/-- Operations allowed in Phase 1 of a `PDQP` verifier: `CNOT`, `1`-qubit `π / 8` rotation,
and computational-basis measurement on a single qubit. -/
inductive PDQPGate : Type
  | cnot (ctrl tgt : ℕ)
  | rotPi8 (tgt : ℕ)
  | measure (tgt : ℕ)
  deriving DecidableEq

/-- Canonical encoding of `PDQPGate` into `List Bool` using unary wire indices. -/
@[expose] def encPDQPGateAux : PDQPGate → ℕ × ℕ × ℕ
  | .cnot c t => (0, c, t)
  | .rotPi8 t => (1, t, 0)
  | .measure t => (2, t, 0)

theorem encPDQPGateAux_cnot (c t : ℕ) : encPDQPGateAux (.cnot c t) = (0, c, t) := rfl
theorem encPDQPGateAux_rotPi8 (t : ℕ) : encPDQPGateAux (.rotPi8 t) = (1, t, 0) := rfl
theorem encPDQPGateAux_measure (t : ℕ) : encPDQPGateAux (.measure t) = (2, t, 0) := rfl

theorem encPDQPGateAux_injective : Function.Injective encPDQPGateAux := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [encPDQPGateAux]

/-- Polynomial-time friendly embedding of `PDQPGate` into bitstrings. -/
@[expose] def encPDQPGate : PDQPGate ↪ List Bool :=
  let e := encPair encUnary (encPair encUnary encUnary)
  ⟨fun g => e (encPDQPGateAux g), fun _ _ h => encPDQPGateAux_injective (e.injective h)⟩

/-- Well-formedness of a `PDQPGate` on an `m`-qubit register. -/
@[expose] def PDQPGate.WellFormed (m : ℕ) : PDQPGate → Prop
  | .cnot c t => c < m ∧ t < m ∧ c ≠ t
  | .rotPi8 t => t < m
  | .measure t => t < m

theorem PDQPGate.wellFormed_cnot (m c t : ℕ) :
    PDQPGate.WellFormed m (.cnot c t) ↔ c < m ∧ t < m ∧ c ≠ t := Iff.rfl

theorem PDQPGate.wellFormed_rotPi8 (m t : ℕ) :
    PDQPGate.WellFormed m (.rotPi8 t) ↔ t < m := Iff.rfl

theorem PDQPGate.wellFormed_measure (m t : ℕ) :
    PDQPGate.WellFormed m (.measure t) ↔ t < m := Iff.rfl

/-- Orthogonal projection of an `m`-qubit state onto basis strings whose `t`-th bit equals `b`. -/
@[expose] noncomputable def projBit (m t : ℕ) (b : Bool) (ψ : Qubits m) : Qubits m :=
  WithLp.toLp 2 fun x : Fin m → Bool =>
    if h : t < m then (if x ⟨t, h⟩ = b then ψ.ofLp x else 0) else ψ.ofLp x

theorem projBit_apply (m t : ℕ) (b : Bool) (ψ : Qubits m) (x : Fin m → Bool) :
    (projBit m t b ψ).ofLp x =
      if h : t < m then (if x ⟨t, h⟩ = b then ψ.ofLp x else 0) else ψ.ofLp x := by
  rfl

theorem norm_sq_projBit_add (m t : ℕ) (ht : t < m) (ψ : Qubits m) :
    ‖projBit m t false ψ‖ ^ 2 + ‖projBit m t true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, projBit_apply, ht, ↓reduceDIte, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x ⟨t, ht⟩ <;> simp

theorem projBit_sub (m t : ℕ) (b : Bool) (ψ φ : Qubits m) :
    projBit m t b (ψ - φ) = projBit m t b ψ - projBit m t b φ := by
  ext x
  simp only [projBit_apply, PiLp.sub_apply]
  split_ifs <;> simp

/-- Apply a single-qubit gate `G` to wire `t < m` (identity if `t ≥ m`). -/
@[expose] noncomputable def applySingleGate (m : ℕ) (G : Gate 1) (t : ℕ) (ψ : Qubits m)
  : Qubits m :=
  if ht : t < m then
    (PlacedGate.mk 1 G ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩).eval ψ
  else ψ

theorem applySingleGate_of_lt {m : ℕ} (G : Gate 1) {t : ℕ} (ht : t < m) (ψ : Qubits m) :
    applySingleGate m G t ψ =
      (PlacedGate.mk 1 G ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩).eval ψ := by
  simp [applySingleGate, ht]

theorem applySingleGate_eq (m : ℕ) (G : Gate 1) (t : ℕ) (ψ : Qubits m) :
    applySingleGate m G t ψ =
      if ht : t < m then
        (PlacedGate.mk 1 G ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩).eval ψ
      else ψ := rfl

/-- Apply a `CNOT` gate on distinct wires `c, t < m` (identity if malformed). -/
@[expose] noncomputable def applyCNOT (m c t : ℕ) (ψ : Qubits m) : Qubits m :=
  if h : c < m ∧ t < m ∧ c ≠ t then
    (PlacedGate.mk 2 Gate.cnot
      ⟨fun i => if i = 0 then ⟨c, h.1⟩ else ⟨t, h.2.1⟩, by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩).eval ψ
  else ψ

theorem applyCNOT_eq (m c t : ℕ) (ψ : Qubits m) :
    applyCNOT m c t ψ =
      if h : c < m ∧ t < m ∧ c ≠ t then
        (PlacedGate.mk 2 Gate.cnot
          ⟨fun i => if i = 0 then ⟨c, h.1⟩ else ⟨t, h.2.1⟩, by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩).eval ψ
      else ψ := rfl

theorem norm_applySingleGate (m : ℕ) (G : Gate 1) (t : ℕ) (ψ : Qubits m) :
    ‖applySingleGate m G t ψ‖ = ‖ψ‖ := by
  unfold applySingleGate
  split_ifs with ht
  · exact LinearIsometryEquiv.norm_map _ ψ
  · rfl

theorem norm_applyCNOT (m c t : ℕ) (ψ : Qubits m) :
    ‖applyCNOT m c t ψ‖ = ‖ψ‖ := by
  unfold applyCNOT
  split_ifs with h
  · exact LinearIsometryEquiv.norm_map _ ψ
  · rfl

theorem applySingleGate_sub (m : ℕ) (G : Gate 1) (t : ℕ) (ψ φ : Qubits m) :
    applySingleGate m G t (ψ - φ) = applySingleGate m G t ψ - applySingleGate m G t φ := by
  unfold applySingleGate
  split_ifs with ht
  · exact map_sub _ ψ φ
  · rfl

theorem applyCNOT_sub (m c t : ℕ) (ψ φ : Qubits m) :
    applyCNOT m c t (ψ - φ) = applyCNOT m c t ψ - applyCNOT m c t φ := by
  unfold applyCNOT
  split_ifs with h
  · exact map_sub _ ψ φ
  · rfl

/-- Exact unnormalized state-vector branches produced by executing a `List PDQPGate` on `ψ`.
Each `measure` gate splits into the `|0⟩`-projected and `|1⟩`-projected branches. -/
@[expose] noncomputable def evalBranches (m : ℕ) : List PDQPGate → Qubits m → List (Qubits m)
  | [], ψ => [ψ]
  | .cnot c t :: gs, ψ => evalBranches m gs (applyCNOT m c t ψ)
  | .rotPi8 t :: gs, ψ => evalBranches m gs (applySingleGate m rotPi8Gate t ψ)
  | .measure t :: gs, ψ =>
      evalBranches m gs (projBit m t false ψ) ++ evalBranches m gs (projBit m t true ψ)

@[simp]
theorem evalBranches_nil (m : ℕ) (ψ : Qubits m) : evalBranches m [] ψ = [ψ] := rfl

@[simp]
theorem evalBranches_cnot (m c t : ℕ) (gs : List PDQPGate) (ψ : Qubits m) :
    evalBranches m (.cnot c t :: gs) ψ = evalBranches m gs (applyCNOT m c t ψ) := rfl

@[simp]
theorem evalBranches_rotPi8 (m t : ℕ) (gs : List PDQPGate) (ψ : Qubits m) :
    evalBranches m (.rotPi8 t :: gs) ψ =
      evalBranches m gs (applySingleGate m rotPi8Gate t ψ) := rfl

@[simp]
theorem evalBranches_measure (m t : ℕ) (gs : List PDQPGate) (ψ : Qubits m) :
    evalBranches m (.measure t :: gs) ψ =
      evalBranches m gs (projBit m t false ψ) ++ evalBranches m gs (projBit m t true ψ) := rfl

/-- Exact norm-squared conservation across all Phase-1 measurement branches. -/
theorem sum_norm_sq_evalBranches (m : ℕ) (gs : List PDQPGate) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (ψ : Qubits m) :
    ((evalBranches m gs ψ).map fun φ => ‖φ‖ ^ 2).sum = ‖ψ‖ ^ 2 := by
  induction gs generalizing ψ with
  | nil => simp [evalBranches]
  | cons g gs ih =>
    have hg : g.WellFormed m := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.WellFormed m := fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    cases g with
    | cnot c t =>
      simp only [evalBranches, ih hrest, norm_applyCNOT]
    | rotPi8 t =>
      simp only [evalBranches, ih hrest, norm_applySingleGate]
    | measure t =>
      simp only [evalBranches, List.map_append, List.sum_append, ih hrest]
      exact norm_sq_projBit_add m t hg ψ

/-- Phase-2 weighted acceptance contribution of a single unnormalized branch `φ : Qubits m`:
branch probability `‖φ‖ ^ 2` times the probability that `A` accepts `q` independent
computational-basis samples from the normalized state `φ / ‖φ‖` (or `0` when `φ = 0`). -/
@[expose] noncomputable def branchAcceptWeight {m q : ℕ} (A : List Bool × List (List Bool) → Bool)
    (x : List Bool) (φ : Qubits m) : ℝ :=
  if ‖φ‖ = 0 then 0
  else ‖φ‖ ^ 2 *
    ∑ s : Fin q → (Fin m → Bool),
      (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
        ∏ j : Fin q, ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2

theorem branchAcceptWeight_eq {m q : ℕ} (A : List Bool × List (List Bool) → Bool)
    (x : List Bool) (φ : Qubits m) :
    branchAcceptWeight (q := q) A x φ =
      if ‖φ‖ = 0 then 0
      else ‖φ‖ ^ 2 *
        ∑ s : Fin q → (Fin m → Bool),
          (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
            ∏ j : Fin q, ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2 := rfl

theorem branchAcceptWeight_nonneg {m q : ℕ} (A : List Bool × List (List Bool) → Bool)
    (x : List Bool) (φ : Qubits m) :
    0 ≤ branchAcceptWeight (q := q) A x φ := by
  unfold branchAcceptWeight
  split_ifs with h0
  · exact le_rfl
  · refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun s _ => mul_nonneg ?_ ?_)
    · split_ifs <;> norm_num
    · exact Finset.prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem branchAcceptWeight_le_norm_sq {m q : ℕ} (A : List Bool × List (List Bool) → Bool)
    (x : List Bool) (φ : Qubits m) :
    branchAcceptWeight (q := q) A x φ ≤ ‖φ‖ ^ 2 := by
  unfold branchAcceptWeight
  split_ifs with h0
  · exact sq_nonneg _
  · have hsum_one :
        (∑ s : Fin q → (Fin m → Bool), ∏ j : Fin q, ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2) = 1 := by
      rw [← Fintype.prod_sum fun (_ : Fin q) (y : Fin m → Bool) => ‖φ.ofLp y‖ ^ 2 / ‖φ‖ ^ 2]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [← Finset.sum_div, ← EuclideanSpace.norm_sq_eq, div_self (pow_ne_zero 2 h0)]
    calc ‖φ‖ ^ 2 * ∑ s : Fin q → (Fin m → Bool),
          (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
            ∏ j : Fin q, ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2
        ≤ ‖φ‖ ^ 2 * ∑ s : Fin q → (Fin m → Bool),
            ∏ j : Fin q, ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (sq_nonneg _)
          have hprod : 0 ≤ ∏ j : Fin q, ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2 :=
            Finset.prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
          split_ifs <;> linarith
      _ = ‖φ‖ ^ 2 := by rw [hsum_one, mul_one]

/-- Initial state `|φ⟩ ⊗ |0^{anc}⟩` on `w + anc` qubits. -/
@[expose] noncomputable def witnessInitState {w anc : ℕ} (φ : Qubits w) : Qubits (w + anc) :=
  embedState (Fin.castLEEmb (Nat.le_add_right w anc)) (fun _ => false) φ

theorem witnessInitState_eq {w anc : ℕ} (φ : Qubits w) :
    witnessInitState (anc := anc) φ =
      embedState (Fin.castLEEmb (Nat.le_add_right w anc)) (fun _ => false) φ := rfl

theorem norm_witnessInitState {w anc : ℕ} (φ : Qubits w) :
    ‖witnessInitState (anc := anc) φ‖ = ‖φ‖ :=
  LinearIsometry.norm_map _ φ

/-- A polynomial-time uniform `PDQP` verifier (Definition `def:pdqma`):
Phase 1 applies a P-uniform circuit `C_x` over `{CNOT, R(π/8), Measure}` to `|φ⟩|0^{p(n)}⟩`;
Phase 2 runs a classical P-time algorithm `A` on `x` and `q(n)` independent computational-basis
samples from the final state `|ψ⟩`. -/
structure PDQPVerifier where
  /-- Number of witness qubits on inputs of length `n`. -/
  witnessLength : ℕ → ℕ
  /-- Number of zero-initialized ancilla qubits on inputs of length `n`. -/
  ancillaLength : ℕ → ℕ
  /-- Phase-1 circuit gates depending on input `x`. -/
  gates : List Bool → List PDQPGate
  /-- Number of independent computational-basis samples drawn in Phase 2. -/
  samples : ℕ → ℕ
  /-- Classical Phase-2 decision algorithm given `x` and the list of sample bitstrings. -/
  accept : List Bool × List (List Bool) → Bool
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  computableInPolyTime_ancillaLength : ComputableInPolyTime ancillaLength encUnary encUnary
  computableInPolyTime_gates : ComputableInPolyTime gates encBits (encList encPDQPGate)
  computableInPolyTime_samples : ComputableInPolyTime samples encUnary encUnary
  computableInPolyTime_accept :
    ComputableInPolyTime accept (encPair encBits (encList encBits)) encBool
  wellFormed : ∀ x, ∀ g ∈ gates x, g.WellFormed (witnessLength x.length + ancillaLength x.length)

namespace PDQPVerifier

/-- Total register width `witnessLength n + ancillaLength n`. -/
abbrev width (V : PDQPVerifier) (n : ℕ) : ℕ :=
  V.witnessLength n + V.ancillaLength n

/-- Total acceptance probability of `V` on input `x` and pure witness state `φ`. -/
@[expose] noncomputable def acceptProb (V : PDQPVerifier) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) : ℝ :=
  ((evalBranches (V.width x.length) (V.gates x)
      (witnessInitState (anc := V.ancillaLength x.length) φ)).map
    (branchAcceptWeight (q := V.samples x.length) V.accept x)).sum

theorem acceptProb_eq (V : PDQPVerifier) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x φ =
      ((evalBranches (V.width x.length) (V.gates x)
          (witnessInitState (anc := V.ancillaLength x.length) φ)).map
        (branchAcceptWeight (q := V.samples x.length) V.accept x)).sum := rfl

theorem acceptProb_nonneg (V : PDQPVerifier) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) :
    0 ≤ V.acceptProb x φ := by
  unfold acceptProb
  exact List.sum_nonneg fun r hr => by
    obtain ⟨ψ, -, rfl⟩ := List.mem_map.mp hr
    exact branchAcceptWeight_nonneg _ _ _

theorem acceptProb_le_norm_sq (V : PDQPVerifier) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x φ ≤ ‖φ‖ ^ 2 := by
  unfold acceptProb
  have hle :
      ((evalBranches (V.width x.length) (V.gates x)
          (witnessInitState (anc := V.ancillaLength x.length) φ)).map
        (branchAcceptWeight (q := V.samples x.length) V.accept x)).sum ≤
      ((evalBranches (V.width x.length) (V.gates x)
          (witnessInitState (anc := V.ancillaLength x.length) φ)).map
        fun ψ => ‖ψ‖ ^ 2).sum := by
    generalize evalBranches (V.width x.length) (V.gates x)
        (witnessInitState (anc := V.ancillaLength x.length) φ) = bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (branchAcceptWeight_le_norm_sq _ _ _) ih
  calc V.acceptProb x φ
      ≤ ((evalBranches (V.width x.length) (V.gates x)
            (witnessInitState (anc := V.ancillaLength x.length) φ)).map
          fun ψ => ‖ψ‖ ^ 2).sum := hle
    _ = ‖witnessInitState (anc := V.ancillaLength x.length) φ‖ ^ 2 :=
        sum_norm_sq_evalBranches _ _ (V.wellFormed x) _
    _ = ‖φ‖ ^ 2 := by rw [norm_witnessInitState]

theorem acceptProb_le_one (V : PDQPVerifier) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) (hφ : ‖φ‖ = 1) :
    V.acceptProb x φ ≤ 1 := by
  simpa [hφ] using V.acceptProb_le_norm_sq x φ

end PDQPVerifier

/-- The complexity class `PDQMA_{c, s}` (Definition `def:pdqma`). -/
@[expose] def PDQMA (c s : ℝ) : Set (Set (List Bool)) :=
  {L | ∃ V : PDQPVerifier, ∀ x : List Bool,
    (x ∈ L → ∃ φ : Qubits (V.witnessLength x.length), ‖φ‖ = 1 ∧ c ≤ V.acceptProb x φ) ∧
    (x ∉ L → ∀ φ : Qubits (V.witnessLength x.length), ‖φ‖ = 1 → V.acceptProb x φ ≤ s)}

/-- Standard `PDQMA = PDQMA_{2/3, 1/3}`. -/
noncomputable abbrev PDQMA_std : Set (Set (List Bool)) := PDQMA (2 / 3) (1 / 3)

/-! ### Hidden-Variable Theories and Axioms (Definitions `def:marg-axiom`–`def:robust-axiom`) -/

/-- A `d`-dimensional quantum mixed state (density matrix): positive semidefinite with trace `1`. -/
@[expose] def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A `d × d` real matrix `S` is row-stochastic: nonnegative entries and each row sums to `1`. -/
@[expose] def IsRowStochastic {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, 0 ≤ S i j) ∧ (∀ i, ∑ j : Fin d, S i j = 1)

/-- Pure-state density matrix `|ψ⟩⟨ψ|` indexed by `Fin (2 ^ m)` via `BitString.equivFin`. -/
@[expose] noncomputable def pureDensity {m : ℕ} (ψ : Qubits m) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.of fun i j =>
    ψ.ofLp ((BitString.equivFin m).symm i) * star (ψ.ofLp ((BitString.equivFin m).symm j))

theorem pureDensity_apply {m : ℕ} (ψ : Qubits m) (i j : Fin (2 ^ m)) :
    pureDensity ψ i j =
      ψ.ofLp ((BitString.equivFin m).symm i) * star (ψ.ofLp ((BitString.equivFin m).symm j)) := rfl

theorem isDensityMatrix_pureDensity {m : ℕ} {ψ : Qubits m} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (pureDensity ψ) := by
  constructor
  · let v : Fin (2 ^ m) → ℂ := fun i => ψ.ofLp ((BitString.equivFin m).symm i)
    have hEq : pureDensity ψ = Matrix.vecMulVec v (star v) := by
      ext i j; rfl
    rw [hEq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, pureDensity, Matrix.of_apply]
    have hsum :
        (∑ i : Fin (2 ^ m),
          ψ.ofLp ((BitString.equivFin m).symm i) *
            star (ψ.ofLp ((BitString.equivFin m).symm i))) =
        ∑ x : Fin m → Bool, ψ.ofLp x * star (ψ.ofLp x) :=
      Fintype.sum_equiv (BitString.equivFin m).symm _ _ fun _ => rfl
    rw [hsum]
    have hnorm : (∑ x : Fin m → Bool, ‖ψ.ofLp x‖ ^ 2 : ℝ) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    have hmul : ∀ x : Fin m → Bool, ψ.ofLp x * star (ψ.ofLp x) = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hmul, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

/-- A hidden-variable theory: a family `{S_d}_{d ∈ ℕ}` mapping each `d`-dimensional density matrix
`ρ` and `d × d` unitary `U` to a row-stochastic transition matrix `S_d(ρ, U)`. -/
structure HiddenVariableTheory where
  /-- Transition matrix `S_d(ρ, U)` whose `(i, j)` entry is the probability of transitioning from
  basis state `|i⟩` to `|j⟩`. -/
  S : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℂ → unitaryGroup (Fin d) ℂ → Matrix (Fin d) (Fin d) ℝ
  /-- On every valid density matrix `ρ`, `S_d(ρ, U)` is row-stochastic. -/
  rowStochastic : ∀ d ρ U, IsDensityMatrix ρ → IsRowStochastic (S d ρ U)

/-- Marginalization axiom (Definition `def:marg-axiom`): for all `d`, density matrices `ρ`,
unitaries `U`, and basis indices `j`, `∑_i S(ρ, U)_{i, j} ρ_{i, i} = (U ρ U†)_{j, j}`. -/
@[expose] def MarginalizationAxiom (T : HiddenVariableTheory) : Prop :=
  ∀ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (U : unitaryGroup (Fin d) ℂ),
    IsDensityMatrix ρ →
    ∀ j : Fin d,
      ∑ i : Fin d, T.S d ρ U i j * (ρ i i).re =
        (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re

/-- A subset `B ⊆ Fin d` is a block of matrix `M` if `M_{i, j} = 0` whenever one of `i, j` lies in
`B` and the other lies outside `B`. -/
@[expose] def IsMatrixBlock {R : Type*} [Zero R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (B : Set (Fin d)) : Prop :=
  ∀ i j : Fin d, ((i ∈ B ∧ j ∉ B) ∨ (i ∉ B ∧ j ∈ B)) → M i j = 0

/-- Indifference axiom (Definition `def:indiff-axiom`): every block of `U` is a block of
`S_d(ρ, U)`. -/
@[expose] def IndifferenceAxiom (T : HiddenVariableTheory) : Prop :=
  ∀ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (U : unitaryGroup (Fin d) ℂ),
    IsDensityMatrix ρ →
    ∀ B : Set (Fin d), IsMatrixBlock (U : Matrix (Fin d) (Fin d) ℂ) B →
      IsMatrixBlock (T.S d ρ U) B

/-- Joint probability matrix `P(ρ, U)_{i, j} := S(ρ, U)_{i, j} * (ρ_{i, i}).re`. -/
@[expose] def HiddenVariableTheory.jointProb (T : HiddenVariableTheory) {d : ℕ}
    (ρ : Matrix (Fin d) (Fin d) ℂ) (U : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => T.S d ρ U i j * (ρ i i).re

theorem HiddenVariableTheory.jointProb_apply (T : HiddenVariableTheory) {d : ℕ}
    (ρ : Matrix (Fin d) (Fin d) ℂ) (U : unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    T.jointProb ρ U i j = T.S d ρ U i j * (ρ i i).re := rfl

/-- Entrywise max norm `‖M‖_∞ = max_{i, j} ‖M_{i, j}‖` (totalized to `0` when `d = 0`). -/
@[expose] noncomputable def maxEntryNorm {R : Type*} [SeminormedAddCommGroup R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' (by
      have : Nonempty (Fin d) := ⟨⟨0, h⟩⟩
      exact Finset.univ_nonempty) (fun p : Fin d × Fin d => ‖M p.1 p.2‖)
  else 0

theorem maxEntryNorm_nonneg {R : Type*} [SeminormedAddCommGroup R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) : 0 ≤ maxEntryNorm M := by
  unfold maxEntryNorm
  split_ifs with h
  · exact le_trans (norm_nonneg (M ⟨0, h⟩ ⟨0, h⟩))
      (Finset.le_sup' (f := fun p : Fin d × Fin d => ‖M p.1 p.2‖)
        (Finset.mem_univ (⟨0, h⟩, ⟨0, h⟩)))
  · exact le_rfl

theorem norm_entry_le_maxEntryNorm {R : Type*} [SeminormedAddCommGroup R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    ‖M i j‖ ≤ maxEntryNorm M := by
  have hd : 0 < d := Nat.pos_of_ne_zero (Fin.pos i).ne'
  unfold maxEntryNorm
  simp only [hd, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p : Fin d × Fin d => ‖M p.1 p.2‖) (Finset.mem_univ (i, j))

theorem maxEntryNorm_le_iff {R : Type*} [SeminormedAddCommGroup R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) {c : ℝ} (hc : 0 ≤ c) :
    maxEntryNorm M ≤ c ↔ ∀ i j : Fin d, ‖M i j‖ ≤ c := by
  constructor
  · intro h i j
    exact (norm_entry_le_maxEntryNorm M i j).trans h
  · intro h
    unfold maxEntryNorm
    split_ifs with hd
    · rw [Finset.sup'_le_iff]
      intro p _
      exact h p.1 p.2
    · exact hc

/-- Robustness axiom (Definition `def:robust-axiom`): for every positive polynomial `p`, there
exists a positive polynomial `q` such that `‖P(ρ', U') - P(ρ, U)‖_∞ ≤ 1 / p(d)` whenever
`‖ρ' - ρ‖_∞ ≤ 1 / q(d)` and `‖U' - U‖_∞ ≤ 1 / q(d)`. -/
@[expose] def RobustnessAxiom (T : HiddenVariableTheory) : Prop :=
  ∀ p : Polynomial ℕ, (∀ d, 0 < p.eval d) →
    ∃ q : Polynomial ℕ, (∀ d, 0 < q.eval d) ∧
      ∀ (d : ℕ) (ρ ρ' : Matrix (Fin d) (Fin d) ℂ) (U U' : unitaryGroup (Fin d) ℂ),
        IsDensityMatrix ρ → IsDensityMatrix ρ' →
        maxEntryNorm (ρ' - ρ) ≤ 1 / ((q.eval d : ℕ) : ℝ) →
        maxEntryNorm ((U' : Matrix (Fin d) (Fin d) ℂ) - (U : Matrix (Fin d) (Fin d) ℂ)) ≤
          1 / ((q.eval d : ℕ) : ℝ) →
        maxEntryNorm (T.jointProb ρ' U' - T.jointProb ρ U) ≤ 1 / ((p.eval d : ℕ) : ℝ)

/-- A hidden-variable theory is valid if it satisfies Marginalization, Indifference, and
Robustness. -/
@[expose] def IsValidHiddenVariableTheory (T : HiddenVariableTheory) : Prop :=
  MarginalizationAxiom T ∧ IndifferenceAxiom T ∧ RobustnessAxiom T

/-! ### Hidden-Variable Histories, `DQMA`, and `DQP/qpoly` -/

/-- Finite universal gate set for `DQP` / `DQMA` verifiers: `NOT`, `CNOT`, `Toffoli`, `Hadamard`,
and `T` (`π / 4` phase gate). -/
inductive DQPGate : Type
  | not (tgt : ℕ)
  | cnot (ctrl tgt : ℕ)
  | toffoli (c₁ c₂ tgt : ℕ)
  | hadamard (tgt : ℕ)
  | phaseT (tgt : ℕ)
  deriving DecidableEq

/-- Auxiliary tuple encoding for `DQPGate`. -/
@[expose] def encDQPGateAux : DQPGate → ℕ × ℕ × ℕ × ℕ
  | .not t => (0, t, 0, 0)
  | .cnot c t => (1, c, t, 0)
  | .toffoli c₁ c₂ t => (2, c₁, c₂, t)
  | .hadamard t => (3, t, 0, 0)
  | .phaseT t => (4, t, 0, 0)

theorem encDQPGateAux_not (t : ℕ) : encDQPGateAux (.not t) = (0, t, 0, 0) := rfl
theorem encDQPGateAux_cnot (c t : ℕ) : encDQPGateAux (.cnot c t) = (1, c, t, 0) := rfl
theorem encDQPGateAux_toffoli (c₁ c₂ t : ℕ) :
    encDQPGateAux (.toffoli c₁ c₂ t) = (2, c₁, c₂, t) := rfl
theorem encDQPGateAux_hadamard (t : ℕ) : encDQPGateAux (.hadamard t) = (3, t, 0, 0) := rfl
theorem encDQPGateAux_phaseT (t : ℕ) : encDQPGateAux (.phaseT t) = (4, t, 0, 0) := rfl

theorem encDQPGateAux_injective : Function.Injective encDQPGateAux := by
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all [encDQPGateAux]

/-- Polynomial-time friendly embedding of `DQPGate` using unary wire indices. -/
@[expose] def encDQPGate : DQPGate ↪ List Bool :=
  let e := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  ⟨fun g => e (encDQPGateAux g), fun _ _ h => encDQPGateAux_injective (e.injective h)⟩

/-- Well-formedness of a `DQPGate` on an `m`-qubit register. -/
@[expose] def DQPGate.WellFormed (m : ℕ) : DQPGate → Prop
  | .not t => t < m
  | .cnot c t => c < m ∧ t < m ∧ c ≠ t
  | .toffoli c₁ c₂ t => c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .hadamard t => t < m
  | .phaseT t => t < m

theorem DQPGate.wellFormed_not (m t : ℕ) : DQPGate.WellFormed m (.not t) ↔ t < m := Iff.rfl

theorem DQPGate.wellFormed_cnot (m c t : ℕ) :
    DQPGate.WellFormed m (.cnot c t) ↔ c < m ∧ t < m ∧ c ≠ t := Iff.rfl

theorem DQPGate.wellFormed_toffoli (m c₁ c₂ t : ℕ) :
    DQPGate.WellFormed m (.toffoli c₁ c₂ t) ↔
      c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t := Iff.rfl

theorem DQPGate.wellFormed_hadamard (m t : ℕ) :
    DQPGate.WellFormed m (.hadamard t) ↔ t < m := Iff.rfl

theorem DQPGate.wellFormed_phaseT (m t : ℕ) :
    DQPGate.WellFormed m (.phaseT t) ↔ t < m := Iff.rfl

/-- Convert a well-formed `DQPGate` into its `PlacedGate m` (or `none` if malformed). -/
@[expose] noncomputable def DQPGate.toPlacedGate (m : ℕ) : DQPGate → Option (PlacedGate m)
  | .not t =>
      if ht : t < m then
        some (PlacedGate.mk 1 Gate.not ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩)
      else none
  | .cnot c t =>
      if h : c < m ∧ t < m ∧ c ≠ t then
        some (PlacedGate.mk 2 Gate.cnot
          ⟨fun i => if i = 0 then ⟨c, h.1⟩ else ⟨t, h.2.1⟩, by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩)
      else none
  | .toffoli c₁ c₂ t =>
      if h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
        some (PlacedGate.mk 3 Gate.toffoli
          ⟨fun i => match i with
            | ⟨0, _⟩ => ⟨c₁, h.1⟩
            | ⟨1, _⟩ => ⟨c₂, h.2.1⟩
            | ⟨2, _⟩ => ⟨t, h.2.2.1⟩, by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩)
      else none
  | .hadamard t =>
      if ht : t < m then
        some (PlacedGate.mk 1 Gate.hadamard
          ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩)
      else none
  | .phaseT t =>
      if ht : t < m then
        some (PlacedGate.mk 1 Gate.phaseT ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩)
      else none

theorem DQPGate.toPlacedGate_not (m t : ℕ) :
    DQPGate.toPlacedGate m (.not t) =
      if ht : t < m then
        some (PlacedGate.mk 1 Gate.not ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩)
      else none := rfl

theorem DQPGate.toPlacedGate_cnot (m c t : ℕ) :
    DQPGate.toPlacedGate m (.cnot c t) =
      if h : c < m ∧ t < m ∧ c ≠ t then
        some (PlacedGate.mk 2 Gate.cnot
          ⟨fun i => if i = 0 then ⟨c, h.1⟩ else ⟨t, h.2.1⟩, by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩)
      else none := rfl

theorem DQPGate.toPlacedGate_toffoli (m c₁ c₂ t : ℕ) :
    DQPGate.toPlacedGate m (.toffoli c₁ c₂ t) =
      if h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
        some (PlacedGate.mk 3 Gate.toffoli
          ⟨fun i => match i with
            | ⟨0, _⟩ => ⟨c₁, h.1⟩
            | ⟨1, _⟩ => ⟨c₂, h.2.1⟩
            | ⟨2, _⟩ => ⟨t, h.2.2.1⟩, by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩)
      else none := rfl

theorem DQPGate.toPlacedGate_hadamard (m t : ℕ) :
    DQPGate.toPlacedGate m (.hadamard t) =
      if ht : t < m then
        some (PlacedGate.mk 1 Gate.hadamard
          ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩)
      else none := rfl

theorem DQPGate.toPlacedGate_phaseT (m t : ℕ) :
    DQPGate.toPlacedGate m (.phaseT t) =
      if ht : t < m then
        some (PlacedGate.mk 1 Gate.phaseT ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩)
      else none := rfl

/-- Reindex a unitary matrix on `Fin m → Bool` to `Fin (2 ^ m)` via `BitString.equivFin m`. -/
@[expose] noncomputable def reindexUnitary (m : ℕ) (U : unitaryGroup (Fin m → Bool) ℂ) :
    unitaryGroup (Fin (2 ^ m)) ℂ :=
  ⟨(U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ).submatrix
      (BitString.equivFin m).symm (BitString.equivFin m).symm,
    Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩

theorem reindexUnitary_apply (m : ℕ) (U : unitaryGroup (Fin m → Bool) ℂ) (i j : Fin (2 ^ m)) :
    (reindexUnitary m U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) i j =
      (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
        ((BitString.equivFin m).symm i) ((BitString.equivFin m).symm j) := rfl

/-- The `2^m × 2^m` unitary matrix of a `DQPGate` on `m` qubits (identity if malformed). -/
@[expose] noncomputable def DQPGate.unitary (m : ℕ) (g : DQPGate) : unitaryGroup (Fin (2 ^ m)) ℂ :=
  match g.toPlacedGate m with
  | some p => reindexUnitary m p.matrix
  | none => 1

theorem DQPGate.unitary_eq (m : ℕ) (g : DQPGate) :
    g.unitary m = match g.toPlacedGate m with
      | some p => reindexUnitary m p.matrix
      | none => 1 := rfl

/-- Apply a `DQPGate` to an `m`-qubit state vector. -/
@[expose] noncomputable def DQPGate.eval (m : ℕ) (g : DQPGate) (ψ : Qubits m) : Qubits m :=
  match g.toPlacedGate m with
  | some p => p.eval ψ
  | none => ψ

theorem DQPGate.eval_eq (m : ℕ) (g : DQPGate) (ψ : Qubits m) :
    g.eval m ψ = match g.toPlacedGate m with
      | some p => p.eval ψ
      | none => ψ := rfl

theorem norm_DQPGate_eval (m : ℕ) (g : DQPGate) (ψ : Qubits m) :
    ‖g.eval m ψ‖ = ‖ψ‖ := by
  unfold DQPGate.eval
  cases g.toPlacedGate m with
  | none => rfl
  | some p => exact LinearIsometryEquiv.norm_map _ ψ

/-- State trajectory `ψ_0, ψ_1, …, ψ_T` along a circuit `gs : List DQPGate`. -/
@[expose] noncomputable def stateAt (m : ℕ) (gs : List DQPGate) (ψ₀ : Qubits m) : ℕ → Qubits m
  | 0 => ψ₀
  | t + 1 =>
      match gs[t]? with
      | some g => g.eval m (stateAt m gs ψ₀ t)
      | none => stateAt m gs ψ₀ t

@[simp]
theorem stateAt_zero (m : ℕ) (gs : List DQPGate) (ψ₀ : Qubits m) :
    stateAt m gs ψ₀ 0 = ψ₀ := rfl

theorem stateAt_succ (m : ℕ) (gs : List DQPGate) (ψ₀ : Qubits m) (t : ℕ) :
    stateAt m gs ψ₀ (t + 1) =
      match gs[t]? with
      | some g => g.eval m (stateAt m gs ψ₀ t)
      | none => stateAt m gs ψ₀ t := rfl

theorem norm_stateAt (m : ℕ) (gs : List DQPGate) (ψ₀ : Qubits m) (t : ℕ) :
    ‖stateAt m gs ψ₀ t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateAt]
    cases gs[t]? with
    | none => exact ih
    | some g => rw [norm_DQPGate_eval, ih]

/-- Probability of observing hidden-variable history `h : Fin (gs.length + 1) → Fin (2 ^ m)`
under hidden-variable theory `T`, gate sequence `gs`, and initial pure state `ψ₀`
(Definition `def:hidden-variable-history`). -/
@[expose] noncomputable def hiddenVariableHistoryProb (T : HiddenVariableTheory) (m : ℕ)
    (gs : List DQPGate) (ψ₀ : Qubits m) (h : Fin (gs.length + 1) → Fin (2 ^ m)) : ℝ :=
  ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 *
    ∏ t : Fin gs.length,
      T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ t.val))
        ((gs[t.val]).unitary m) (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)

theorem hiddenVariableHistoryProb_eq (T : HiddenVariableTheory) (m : ℕ)
    (gs : List DQPGate) (ψ₀ : Qubits m) (h : Fin (gs.length + 1) → Fin (2 ^ m)) :
    hiddenVariableHistoryProb T m gs ψ₀ h =
      ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 *
        ∏ t : Fin gs.length,
          T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ t.val))
            ((gs[t.val]).unitary m) (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩) := rfl

theorem hiddenVariableHistoryProb_nonneg (T : HiddenVariableTheory) (m : ℕ)
    (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    (h : Fin (gs.length + 1) → Fin (2 ^ m)) :
    0 ≤ hiddenVariableHistoryProb T m gs ψ₀ h := by
  unfold hiddenVariableHistoryProb
  refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun t _ => ?_)
  have hρ : IsDensityMatrix (pureDensity (stateAt m gs ψ₀ t.val)) :=
    isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ₀])
  exact (T.rowStochastic (2 ^ m) _ _ hρ).1 _ _

/-- A polynomial-time uniform `DQP` verifier (Section 4.1):
given input `x` and a witness/advice state `φ` on `witnessLength |x|` qubits, applies a
P-uniform circuit `C_x` over `DQPGate` to `|φ⟩|0^{ancillaLength |x|}⟩`, samples one
hidden-variable history `H = (v_0, …, v_T)` from `Ω(T, C_x, |φ⟩|0^{p(n)}⟩)`, and runs a
classical P-time algorithm `accept` on `(x, H)`. -/
structure DQPVerifier where
  /-- Number of witness (or advice) qubits on inputs of length `n`. -/
  witnessLength : ℕ → ℕ
  /-- Number of zero-initialized ancilla qubits on inputs of length `n`. -/
  ancillaLength : ℕ → ℕ
  /-- P-uniform quantum circuit depending on `x`. -/
  gates : List Bool → List DQPGate
  /-- Classical P-time postprocessor reading `x` and the list of `T + 1` basis bitstrings. -/
  accept : List Bool × List (List Bool) → Bool
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  computableInPolyTime_ancillaLength : ComputableInPolyTime ancillaLength encUnary encUnary
  computableInPolyTime_gates : ComputableInPolyTime gates encBits (encList encDQPGate)
  computableInPolyTime_accept :
    ComputableInPolyTime accept (encPair encBits (encList encBits)) encBool
  wellFormed : ∀ x, ∀ g ∈ gates x, g.WellFormed (witnessLength x.length + ancillaLength x.length)

namespace DQPVerifier

/-- Total register width `witnessLength n + ancillaLength n`. -/
abbrev width (V : DQPVerifier) (n : ℕ) : ℕ :=
  V.witnessLength n + V.ancillaLength n

theorem width_eq (V : DQPVerifier) (n : ℕ) :
    V.width n = V.witnessLength n + V.ancillaLength n := rfl

/-- Convert a history over `Fin (2 ^ m)` into a list of bitstrings of length `m`. -/
@[expose] def decodeHistory (m k : ℕ) (h : Fin k → Fin (2 ^ m)) : List (List Bool) :=
  List.ofFn fun t : Fin k => List.ofFn ((BitString.equivFin m).symm (h t))

theorem decodeHistory_eq (m k : ℕ) (h : Fin k → Fin (2 ^ m)) :
    decodeHistory m k h =
      List.ofFn fun t : Fin k => List.ofFn ((BitString.equivFin m).symm (h t)) := rfl

/-- Acceptance probability of `V` under hidden-variable theory `T` on input `x` and witness `φ`. -/
@[expose] noncomputable def acceptProb (V : DQPVerifier) (T : HiddenVariableTheory) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) : ℝ :=
  ∑ h : Fin ((V.gates x).length + 1) → Fin (2 ^ V.width x.length),
    if V.accept (x, decodeHistory (V.width x.length) ((V.gates x).length + 1) h) then
      hiddenVariableHistoryProb T (V.width x.length) (V.gates x)
        (witnessInitState (anc := V.ancillaLength x.length) φ) h
    else 0

theorem acceptProb_eq (V : DQPVerifier) (T : HiddenVariableTheory) (x : List Bool)
    (φ : Qubits (V.witnessLength x.length)) :
    V.acceptProb T x φ =
      ∑ h : Fin ((V.gates x).length + 1) → Fin (2 ^ V.width x.length),
        if V.accept (x, decodeHistory (V.width x.length) ((V.gates x).length + 1) h) then
          hiddenVariableHistoryProb T (V.width x.length) (V.gates x)
            (witnessInitState (anc := V.ancillaLength x.length) φ) h
        else 0 := rfl

theorem acceptProb_nonneg (V : DQPVerifier) (T : HiddenVariableTheory) (x : List Bool)
    {φ : Qubits (V.witnessLength x.length)} (hφ : ‖φ‖ = 1) :
    0 ≤ V.acceptProb T x φ := by
  unfold acceptProb
  refine Finset.sum_nonneg fun h _ => ?_
  split_ifs
  · exact hiddenVariableHistoryProb_nonneg T (V.width x.length) (V.gates x)
      (by rw [norm_witnessInitState, hφ]) h
  · exact le_rfl

end DQPVerifier

/-- The complexity class `DQMA(c, s)` (Section 4.1): universally valid over all hidden-variable
theories satisfying Marginalization, Indifference, and Robustness. -/
@[expose] def DQMA (c s : ℝ) : Set (Set (List Bool)) :=
  {L | ∃ V : DQPVerifier, ∀ T : HiddenVariableTheory, IsValidHiddenVariableTheory T →
    ∀ x : List Bool,
      (x ∈ L → ∃ φ : Qubits (V.witnessLength x.length), ‖φ‖ = 1 ∧ c ≤ V.acceptProb T x φ) ∧
      (x ∉ L → ∀ φ : Qubits (V.witnessLength x.length), ‖φ‖ = 1 → V.acceptProb T x φ ≤ s)}

/-- Standard `DQMA = DQMA(2/3, 1/3)`. -/
noncomputable abbrev DQMA_std : Set (Set (List Bool)) := DQMA (2 / 3) (1 / 3)

/-- The complexity class `DQP/qpoly` with completeness `c` and soundness `s`: a single quantum
advice state `|ψ_n⟩` of `poly(n)` qubits depending only on `n = |x|` works for all inputs of
length `n` and all valid hidden-variable theories. -/
@[expose] def DQPQPoly (c s : ℝ) : Set (Set (List Bool)) :=
  {L | ∃ (V : DQPVerifier) (ψ : ∀ n : ℕ, Qubits (V.witnessLength n)),
    (∀ n, ‖ψ n‖ = 1) ∧
    ∀ T : HiddenVariableTheory, IsValidHiddenVariableTheory T →
      ∀ x : List Bool,
        (x ∈ L → c ≤ V.acceptProb T x (ψ x.length)) ∧
        (x ∉ L → V.acceptProb T x (ψ x.length) ≤ s)}

/-- Standard `DQP/qpoly = DQPQPoly (2/3) (1/3)`. -/
noncomputable abbrev DQPQPoly_std : Set (Set (List Bool)) := DQPQPoly (2 / 3) (1 / 3)

/-- The class `ALL` of all decision languages over `{0, 1}^*`. -/
abbrev ALL : Set (Set (List Bool)) := Set.univ

/-- Pairwise independent family of hash functions (1-to-1 reference to
`Cslib.Probability.IsPairwiseIndependentHash`). -/
abbrev PairwiseIndependentHash {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] (h : ι → X → Y) : Prop :=
  Cslib.Probability.IsPairwiseIndependentHash h

end Papers.arxiv_2403_02543
