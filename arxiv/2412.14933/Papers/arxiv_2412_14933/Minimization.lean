module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Tatiana Belova, Gregory
   Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov,
   Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev, "Cirbo: A New Tool for
   Boolean Circuit Analysis and Synthesis", arXiv:2412.14933, https://arxiv.org/abs/2412.14933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14933.Analysis

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Hybrid Synthesis and Circuit Minimization (`arXiv:2412.14933`, §§3.2–3.3)

This module formalizes Section 3.2 ("Synthesis") and Section 3.3 ("Minimization") of
`arXiv:2412.14933` (`main.tex:573-677`).

## Main definitions

* `maj6Formula`: the formula `(b₀ ∧ b₁) ∨ b₂` from `main.tex:584`.
* `cleanupDangling`, `cleanupDuplicates`: low-effort dangling-gate and duplicate-gate elimination
  passes on arbitrary `Cslib.Circuits.Circuit`s (`main.tex:632-640`).
* `composeWithSub`: subcircuit insertion context for high-effort subcircuit minimization
  (`main.tex:659-667`).
* `sum5BlockXAIG`, `sum5MinXAIG`: size-12 (`2 FA + 1 HA`) and size-11 minimized XAIG circuits
  for `SUM₅` (`main.tex:668-671`, Table 3).

## Main results

* `hybrid_partial_synthesis_sound`: soundness of hybrid synthesis with partial functions /
  don't-cares (`main.tex:609-620`).
* `maj6_formula_strict_counterexample`, `maj6_formula_eq_nonstrict_majority`,
  `maj6_strict_eq_msb`, `sumFun_six_ne_all_ones`: formalization note, counterexample, and exact
  characterizations for `MAJ₆` (`main.tex:272, 582-585, 616-619`).
* `eval_cleanupDangling`, `binarySize_cleanupDangling_le`, `eval_cleanupDuplicates`,
  `binarySize_cleanupDuplicates_le`: soundness and non-increasing size of low-effort cleanup.
* `maj7_eq_sum7_msb`, `maj7_cleanup_removes_two_gates`: `MAJ₇` MSB identity and removal of
  two unnecessary gates by `cleanupDangling` (`main.tex:635-640`).
* `subcircuit_replace_sound`, `sum5MinXAIG_computes`, `xaigComplexity_sumFun_five_le`:
  subcircuit replacement soundness and size-11 `SUM₅` circuit (`main.tex:659-671`).
-/

public section

namespace Papers.arxiv_2412_14933

open Cslib Cslib.BitString Cslib.Circuits

/-! ### Section 3.2: Hybrid Partial-Function Synthesis and `MAJ₆` (`main.tex:573-626`) -/

/-- **Hybrid partial-function synthesis soundness (`main.tex:609-620`)**: if `c₁` computes `f`,
`p` is a partial function whose defined entries on `Set.range f` agree with `g`, and `c₂` agrees
with `p`, then `c₂.comp c₁` computes `g ∘ f`. -/
theorem hybrid_partial_synthesis_sound {σ : Signature} {n m k : ℕ}
    {I : Interpretation σ Bool} {c₁ : Circuit σ n m} {c₂ : Circuit σ m k}
    {f : BitString n → BitString m} {g : BitString m → BitString k}
    {p : PartialBooleanFunction m k}
    (hc₁ : c₁.Computes I f)
    (hdef : ∀ x j, p (f x) j = some (g (f x) j))
    (hc₂ : CircuitComputesPartial c₂ I p) :
    (c₂.comp c₁).Computes I (g ∘ f) := by
  intro x
  funext j
  rw [Circuit.eval_comp, hc₁ x]
  exact (circuitComputesPartial_iff.mp hc₂) (f x) j (g (f x) j) (hdef x j)

/-- The formula `(b₀ ∧ b₁) ∨ b₂` applied to `(b₀, b₁, b₂) = SUM₆(x)` in `main.tex:584`. -/
@[expose] def maj6Formula (b : BitString 3) : Bool :=
  (b 0 && b 1) || b 2

/-- **Counterexample (`main.tex:272` vs. `main.tex:582-585`)**: on the balanced 6-bit input
`x = (1, 1, 1, 0, 0, 0)` of weight `3`, `(b₀ ∧ b₁) ∨ b₂` evaluates to `true`, whereas the strict
majority `MAJ₆(x) = [sum(x) > 6 / 2]` (`main.tex:272`) evaluates to `false`. -/
theorem maj6_formula_strict_counterexample :
    ∃ x : BitString 6,
      maj6Formula (fun i => sumFun 6 x (Fin.cast (by decide : 3 = sumWidth 6) i)) = true ∧
      majFun 6 x = false := by
  refine ⟨![true, true, true, false, false, false], ?_, ?_⟩
  · decide
  · decide

/-- **Exact characterization 1 (`main.tex:582-585`)**: `(b₀ ∧ b₁) ∨ b₂` applied to
`SUM₆(x)` computes the non-strict majority `[sum(x) ≥ 3]` (`Cslib.majority 6`). -/
theorem maj6_formula_eq_nonstrict_majority (x : BitString 6) :
    maj6Formula (fun i => sumFun 6 x (Fin.cast (by decide : 3 = sumWidth 6) i)) =
      Cslib.majority 6 x := by
  have hw : weight x ≤ 6 := BitString.weight_le_length x
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.majority_eq_true_iff]
  simp only [maj6Formula, sumFun_testBit, Fin.val_cast, Bool.or_eq_true, Bool.and_eq_true]
  generalize weight x = w at hw ⊢
  interval_cases w <;> decide

/-- **Exact characterization 2 (`main.tex:272`)**: the strict majority
`MAJ₆(x) = [sum(x) > 3]` equals the most significant bit `b₂` of `SUM₆(x)` alone. -/
theorem maj6_strict_eq_msb (x : BitString 6) :
    sumFun 6 x ⟨2, by decide⟩ = majFun 6 x := by
  have hw : weight x ≤ 6 := BitString.weight_le_length x
  apply Bool.eq_iff_iff.mpr
  rw [majFun_eq_true_iff]
  simp only [sumFun_testBit]
  generalize weight x = w at hw ⊢
  interval_cases w <;> decide

/-- **Unreachability of `(1, 1, 1)` for `SUM₆` (`main.tex:618-619`)**: the sum of six input bits
can never equal `7`, justifying the don't-care entry `*` at `(1, 1, 1)` in Listing 8. -/
theorem sumFun_six_ne_all_ones (x : BitString 6) :
    (fun i : Fin 3 => sumFun 6 x (Fin.cast (by decide : 3 = sumWidth 6) i)) ≠ fun _ => true := by
  intro h
  have h0 : (weight x).testBit 0 = true := by simpa [sumFun_testBit] using congrFun h 0
  have h1 : (weight x).testBit 1 = true := by simpa [sumFun_testBit] using congrFun h 1
  have h2 : (weight x).testBit 2 = true := by simpa [sumFun_testBit] using congrFun h 2
  have hw : weight x ≤ 6 := BitString.weight_le_length x
  generalize weight x = w at hw h0 h1 h2
  interval_cases w <;>
    first
    | exact absurd h0 (by decide)
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)

/-! ### Section 3.3.1: Low-Effort Minimization (`cleanupDangling` & `cleanupDuplicates`) -/

/-- Pure structural existential over `Fin k` avoiding `Finset.univ` in kernel reduction. -/
private def anyFin : {k : ℕ} → (Fin k → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => f (Fin.last _) || anyFin (fun i => f i.castSucc)

private theorem anyFin_eq_true {k : ℕ} (f : Fin k → Bool) :
    anyFin f = true ↔ ∃ i : Fin k, f i = true := by
  induction k with
  | zero => simp [anyFin]
  | succ k ih =>
    simp only [anyFin, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨Fin.last k, h⟩
      · exact ⟨i.castSucc, hi⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro h; exact Or.inl h
      · intro h; exact Or.inr ⟨j, h⟩

/-- Snoc-indexed strict Boolean vector for linear-time kernel reduction in backward passes. -/
private inductive BVec : ℕ → Type
  | nil : BVec 0
  | snoc {n : ℕ} : BVec n → Bool → BVec (n + 1)

private def BVec.ofFn : {n : ℕ} → (Fin n → Bool) → BVec n
  | 0, _ => .nil
  | _ + 1, f => .snoc (BVec.ofFn (fun i => f i.castSucc)) (f (Fin.last _))

private def BVec.get : {n : ℕ} → BVec n → Fin n → Bool
  | _ + 1, .snoc v b, i => Fin.lastCases b v.get i

private theorem BVec.get_ofFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (BVec.ofFn f).get i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [BVec.ofFn, BVec.get]
    · simp [BVec.ofFn, BVec.get, ih]

private def BVec.mapWithFin : {n : ℕ} → (Fin n → Bool → Bool) → BVec n → BVec n
  | 0, _, .nil => .nil
  | _ + 1, f, .snoc v b =>
    .snoc (v.mapWithFin (fun j x => f j.castSucc x)) (f (Fin.last _) b)

private theorem BVec.get_mapWithFin {n : ℕ} (f : Fin n → Bool → Bool) (v : BVec n) (i : Fin n) :
    (v.mapWithFin f).get i = f i (v.get i) := by
  induction v with
  | nil => exact Fin.elim0 i
  | snoc v b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [BVec.mapWithFin, BVec.get]
    · simp [BVec.mapWithFin, BVec.get, ih]

/-- Non-dependent wire dependency predicate: `line` reads gate `j`. -/
private def lineUsesGate {σ : Signature} {n g : ℕ} (line : Line σ n g) (j : Fin g) : Prop :=
  ∃ a : Fin (σ.Arity line.op), line.wires a = Wire.gate j

private theorem lineUsesGate_mapWires_castSucc {σ : Signature} {n g : ℕ}
    (line : Line σ n g) (j : Fin (g + 1)) :
    lineUsesGate (line.mapWires Wire.Renaming.castSucc) j ↔
      ∃ j0 : Fin g, j = j0.castSucc ∧ lineUsesGate line j0 := by
  constructor
  · rintro ⟨a, ha⟩
    change Wire.Renaming.castSucc.apply (line.wires a) = Wire.gate j at ha
    cases hw : line.wires a with
    | input i =>
      rw [hw, Wire.Renaming.castSucc_apply, Wire.castSucc_input] at ha
      exact absurd ha (by simp)
    | gate j0 =>
      rw [hw, Wire.Renaming.castSucc_apply, Wire.castSucc_gate] at ha
      exact ⟨j0, by cases ha; rfl, a, hw⟩
  · rintro ⟨j0, rfl, a, ha⟩
    refine ⟨a, ?_⟩
    change Wire.Renaming.castSucc.apply (line.wires a) = Wire.gate j0.castSucc
    rw [ha, Wire.Renaming.castSucc_apply, Wire.castSucc_gate]

/-- Strict backward reachability pass marking every gate reachable from `used`. -/
private def markUsedVec {σ : Signature} {n : ℕ} :
    {g : ℕ} → Program σ n g → BVec g → BVec g
  | 0, .empty, .nil => .nil
  | _, .gate p line, .snoc v lastUsed =>
    let priorUsed :=
      if lastUsed then
        v.mapWithFin (fun j b =>
          b || anyFin (fun a => decide (line.wires a = Wire.gate j)))
      else v
    .snoc (markUsedVec p priorUsed) lastUsed

private theorem markUsedVec_mono {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (v : BVec g) (j : Fin g) (hj : v.get j = true) :
    (markUsedVec p v).get j = true := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    cases v with
    | snoc v b =>
      refine Fin.lastCases
        (motive := fun j => (v.snoc b).get j = true →
          (markUsedVec (p.gate line) (v.snoc b)).get j = true)
        ?_ (fun j' => ?_) j hj
      · intro hb
        simpa [markUsedVec, BVec.get] using hb
      · intro hj'
        simp only [markUsedVec, BVec.get, Fin.lastCases_castSucc]
        apply ih
        cases b
        · simpa [BVec.get] using hj'
        · simp only [↓reduceIte, BVec.get_mapWithFin, Bool.or_eq_true]
          left
          simpa [BVec.get] using hj'

private theorem markUsedVec_closed {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (v : BVec g) (k : Fin g) (hk : (markUsedVec p v).get k = true)
    (j : Fin g) (huse : lineUsesGate (p.lines k) j) :
    (markUsedVec p v).get j = true := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    cases v with
    | snoc v b =>
      refine Fin.lastCases
        (motive := fun k => (markUsedVec (p.gate line) (v.snoc b)).get k = true →
          lineUsesGate ((p.gate line).lines k) j →
          (markUsedVec (p.gate line) (v.snoc b)).get j = true)
        ?_ (fun k' => ?_) k hk huse
      · intro hk huse
        have hb : b = true := by simpa [markUsedVec, BVec.get] using hk
        rw [Program.lines_gate_last, lineUsesGate_mapWires_castSucc] at huse
        rcases huse with ⟨j0, rfl, a, ha⟩
        simp only [markUsedVec, hb, ↓reduceIte, BVec.get, Fin.lastCases_castSucc]
        apply markUsedVec_mono
        simp only [BVec.get_mapWithFin, Bool.or_eq_true, anyFin_eq_true, decide_eq_true_eq]
        right
        exact ⟨a, ha⟩
      · intro hk huse
        simp only [markUsedVec, BVec.get, Fin.lastCases_castSucc] at hk
        rw [Program.lines_gate_castSucc, lineUsesGate_mapWires_castSucc] at huse
        rcases huse with ⟨j0, rfl, huse'⟩
        simp only [markUsedVec, BVec.get, Fin.lastCases_castSucc]
        exact ih _ k' hk j0 huse'

private def remapOutputWire {n g k : ℕ} (keep : Fin g → Bool)
    (wireOf : (j : Fin g) → keep j = true → Wire n k)
    (w : Wire n g) (hw : ∀ j, w = Wire.gate j → keep j = true) : Wire n k :=
  match w with
  | .input i => .input i
  | .gate j => wireOf j (hw j rfl)

private theorem trace_remapOutputWire {σ : Signature} {n g k : ℕ} {U : Type*}
    {p : Program σ n g} {q : Program σ n k} (I : Interpretation σ U) (x : Fin n → U)
    (keep : Fin g → Bool) (wireOf : (j : Fin g) → keep j = true → Wire n k)
    (heval : ∀ j hj, q.trace I x (wireOf j hj) = p.eval I x j)
    (w : Wire n g) (hw : ∀ j, w = Wire.gate j → keep j = true) :
    q.trace I x (remapOutputWire keep wireOf w hw) = p.trace I x w := by
  cases w with
  | input i => rfl
  | gate j => exact heval j (hw j rfl)

/-- Forward compaction keeping only gates marked `true` in a dependency-closed `BVec`. -/
private def filterProgramClosed {σ : Signature} {n : ℕ} :
    {g : ℕ} → (p : Program σ n g) → (v : BVec g) →
      (∀ k, v.get k = true → ∀ j, lineUsesGate (p.lines k) j → v.get j = true) →
      Σ k : ℕ, Program σ n k × ((j : Fin g) → v.get j = true → Wire n k)
  | 0, .empty, .nil, _ => ⟨0, .empty, fun j => Fin.elim0 j⟩
  | g + 1, .gate p line, .snoc v true, hclosed =>
    have hclosed' : ∀ k : Fin g, v.get k = true →
        ∀ j : Fin g, lineUsesGate (p.lines k) j → v.get j = true := by
      intro k hk j huse
      have := hclosed k.castSucc (by simpa [BVec.get] using hk) j.castSucc (by
        rw [Program.lines_gate_castSucc, lineUsesGate_mapWires_castSucc]
        exact ⟨j, rfl, huse⟩)
      simpa [BVec.get] using this
    let res := filterProgramClosed p v hclosed'
    let mapW (a : Fin (σ.Arity line.op)) : Wire n res.1 :=
      remapOutputWire v.get res.2.2 (line.wires a) (fun j hw => by
        have := hclosed (Fin.last g) (by simp [BVec.get]) j.castSucc (by
          rw [Program.lines_gate_last, lineUsesGate_mapWires_castSucc]
          exact ⟨j, rfl, a, hw⟩)
        simpa [BVec.get] using this)
    ⟨res.1 + 1, res.2.1.gate ⟨line.op, mapW⟩, fun j hj =>
      Fin.lastCases
        (motive := fun x => (v.snoc true).get x = true → Wire n (res.1 + 1))
        (fun _ => Wire.gate (Fin.last res.1))
        (fun j' hj' => (res.2.2 j' (by simpa [BVec.get] using hj')).castSucc) j hj⟩
  | g + 1, .gate p line, .snoc v false, hclosed =>
    have hclosed' : ∀ k : Fin g, v.get k = true →
        ∀ j : Fin g, lineUsesGate (p.lines k) j → v.get j = true := by
      intro k hk j huse
      have := hclosed k.castSucc (by simpa [BVec.get] using hk) j.castSucc (by
        rw [Program.lines_gate_castSucc, lineUsesGate_mapWires_castSucc]
        exact ⟨j, rfl, huse⟩)
      simpa [BVec.get] using this
    let res := filterProgramClosed p v hclosed'
    ⟨res.1, res.2.1, fun j hj =>
      Fin.lastCases
        (motive := fun x => (v.snoc false).get x = true → Wire n res.1)
        (fun h => by simp [BVec.get] at h)
        (fun j' hj' => res.2.2 j' (by simpa [BVec.get] using hj')) j hj⟩

private theorem filterProgramClosed_size_le {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (v : BVec g)
    (hclosed : ∀ k, v.get k = true → ∀ j, lineUsesGate (p.lines k) j → v.get j = true) :
    (filterProgramClosed p v hclosed).1 ≤ g := by
  induction p with
  | empty => cases v; exact le_rfl
  | @gate g p line ih =>
    cases v with
    | snoc v b =>
      cases b
      · rw [filterProgramClosed]
        exact (ih v _).trans (Nat.le_succ g)
      · rw [filterProgramClosed]
        exact Nat.succ_le_succ (ih v _)

private theorem filterProgramClosed_cost_le {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (v : BVec g)
    (hclosed : ∀ k, v.get k = true → ∀ j, lineUsesGate (p.lines k) j → v.get j = true)
    (cost : σ.Op → ℕ) :
    (filterProgramClosed p v hclosed).2.1.cost cost ≤ p.cost cost := by
  induction p with
  | empty => cases v; exact le_rfl
  | @gate g p line ih =>
    cases v with
    | snoc v b =>
      cases b
      · rw [filterProgramClosed, Program.cost_gate]
        exact (ih v _).trans (Nat.le_add_right _ _)
      · rw [filterProgramClosed, Program.cost_gate, Program.cost_gate]
        exact Nat.add_le_add_right (ih v _) (cost line.op)

private theorem filterProgramClosed_eval {σ : Signature} {n g : ℕ} {U : Type*}
    (p : Program σ n g) (I : Interpretation σ U) (x : Fin n → U)
    (v : BVec g)
    (hclosed : ∀ k, v.get k = true → ∀ j, lineUsesGate (p.lines k) j → v.get j = true)
    (j : Fin g) (hj : v.get j = true) :
    (filterProgramClosed p v hclosed).2.1.trace I x
        ((filterProgramClosed p v hclosed).2.2 j hj) =
      p.eval I x j := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    cases v with
    | snoc v b =>
      cases b
      · refine Fin.lastCases
          (motive := fun j => (hj : (v.snoc false).get j = true) →
            (filterProgramClosed (p.gate line) (v.snoc false) hclosed).2.1.trace I x
              ((filterProgramClosed (p.gate line) (v.snoc false) hclosed).2.2 j hj) =
            (p.gate line).eval I x j)
          ?_ (fun j' => ?_) j hj
        · intro h
          simp [BVec.get] at h
        · intro hj'
          rw [filterProgramClosed]
          simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
          exact ih v _ j' (by simpa [BVec.get] using hj')
      · refine Fin.lastCases
          (motive := fun j => (hj : (v.snoc true).get j = true) →
            (filterProgramClosed (p.gate line) (v.snoc true) hclosed).2.1.trace I x
              ((filterProgramClosed (p.gate line) (v.snoc true) hclosed).2.2 j hj) =
            (p.gate line).eval I x j)
          ?_ (fun j' => ?_) j hj
        · intro _
          rw [filterProgramClosed]
          simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_apply,
            Program.eval_gate_last, Line.eval]
          congr 1
          funext a
          exact trace_remapOutputWire I x v.get _ (fun j0 hj0 => ih v _ j0 hj0) (line.wires a) _
        · intro hj'
          rw [filterProgramClosed]
          simp only [Fin.lastCases_castSucc, Program.trace_gate_castSucc,
            Program.eval_gate_castSucc]
          exact ih v _ j' (by simpa [BVec.get] using hj')

/-- **Low-effort dangling-gate elimination (`main.tex:633-634`)**: removes every internal gate
unreachable from the circuit's designated outputs. -/
def cleanupDangling {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : Circuit σ n m :=
  let initVec : BVec c.size := BVec.ofFn fun j =>
    anyFin fun o => decide (c.outputs o = Wire.gate j)
  let usedVec := markUsedVec c.program initVec
  have hclosed : ∀ k, usedVec.get k = true →
      ∀ j, lineUsesGate (c.program.lines k) j → usedVec.get j = true :=
    fun k hk j huse => markUsedVec_closed c.program initVec k hk j huse
  let res := filterProgramClosed c.program usedVec hclosed
  ⟨res.2.1, fun o => remapOutputWire usedVec.get res.2.2 (c.outputs o) (fun j ho =>
    markUsedVec_mono c.program initVec j (by
      rw [BVec.get_ofFn, anyFin_eq_true]
      exact ⟨o, by rw [decide_eq_true_eq]; exact ho⟩))⟩

/-- `cleanupDangling` preserves the function computed by any circuit (`main.tex:633-634`). -/
@[simp] theorem eval_cleanupDangling {σ : Signature} {n m : ℕ} {U : Type*}
    (c : Circuit σ n m) (I : Interpretation σ U) (x : Fin n → U) :
    (cleanupDangling c).eval I x = c.eval I x := by
  funext o
  exact trace_remapOutputWire I x _ _
    (fun j hj => filterProgramClosed_eval c.program I x _ _ j hj) (c.outputs o) _

/-- `cleanupDangling` never increases total gate count. -/
theorem size_cleanupDangling_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    (cleanupDangling c).size ≤ c.size :=
  filterProgramClosed_size_le c.program _ _

private def filterCost {σ : Signature} {n : ℕ} (cost : σ.Op → ℕ) :
    {g : ℕ} → Program σ n g → BVec g → ℕ
  | 0, .empty, .nil => 0
  | _, .gate p line, .snoc v b =>
    filterCost cost p v + if b then cost line.op else 0

private theorem filterProgramClosed_cost_eq_filterCost {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (v : BVec g)
    (hclosed : ∀ k, v.get k = true → ∀ j, lineUsesGate (p.lines k) j → v.get j = true)
    (cost : σ.Op → ℕ) :
    (filterProgramClosed p v hclosed).2.1.cost cost = filterCost cost p v := by
  induction p with
  | empty => cases v; rfl
  | @gate g p line ih =>
    cases v with
    | snoc v b =>
      cases b
      · rw [filterProgramClosed, filterCost]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih v _
      · rw [filterProgramClosed, filterCost, Program.cost_gate]
        simp only [↓reduceIte]
        rw [ih v _]

/-- `cleanupDangling` never increases binary-gate size (`main.tex:633-634`). -/
theorem binarySize_cleanupDangling_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    binarySize (cleanupDangling c) ≤ binarySize c :=
  filterProgramClosed_cost_le c.program _ _ (binaryCost σ)

private theorem binarySize_cleanupDangling_eq {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    binarySize (cleanupDangling c) =
      filterCost (binaryCost σ) c.program
        (markUsedVec c.program (BVec.ofFn fun j =>
          anyFin fun o => decide (c.outputs o = Wire.gate j))) :=
  filterProgramClosed_cost_eq_filterCost c.program _ _ (binaryCost σ)

/-- Boolean equality test on `Cslib.Circuits.Line` without introducing an orphan instance. -/
private def lineEqb {σ : Signature} [DecidableEq σ.Op] {n g : ℕ} :
    Line σ n g → Line σ n g → Bool
  | ⟨op₁, w₁⟩, ⟨op₂, w₂⟩ =>
    if h : op₁ = op₂ then
      decide (∀ a : Fin (σ.Arity op₁), w₁ a = w₂ (Fin.cast (congrArg σ.Arity h) a))
    else false

private theorem lineEqb_eq_true {σ : Signature} [DecidableEq σ.Op] {n g : ℕ}
    {l₁ l₂ : Line σ n g} (h : lineEqb l₁ l₂ = true) : l₁ = l₂ := by
  cases l₁ with
  | mk op₁ w₁ =>
    cases l₂ with
    | mk op₂ w₂ =>
      simp only [lineEqb] at h
      by_cases hop : op₁ = op₂
      · subst hop
        simp only [↓reduceDIte, Fin.cast_refl, decide_eq_true_eq] at h
        congr 1
        funext a
        exact h a
      · simp only [hop, ↓reduceDIte] at h
        exact absurd h (by decide)

/-- Find an existing gate in `p` whose widened line equals `target`. -/
private def findDuplicateLine {σ : Signature} [DecidableEq σ.Op] {n g : ℕ}
    (p : Program σ n g) (target : Line σ n g) : Option (Fin g) :=
  (List.finRange g).find? fun j => lineEqb (p.lines j) target

private theorem findDuplicateLine_spec {σ : Signature} [DecidableEq σ.Op] {n g : ℕ}
    {p : Program σ n g} {target : Line σ n g} {j : Fin g}
    (h : findDuplicateLine p target = some j) :
    p.lines j = target :=
  lineEqb_eq_true (List.find?_some (p := fun j => lineEqb (p.lines j) target) h)

private def dedupProgram {σ : Signature} [DecidableEq σ.Op] {n : ℕ} :
    {g : ℕ} → Program σ n g → Σ k : ℕ, Program σ n k × (Fin g → Wire n k)
  | 0, .empty => ⟨0, .empty, Fin.elim0⟩
  | _ + 1, .gate p line =>
    let res := dedupProgram p
    let mapW : Wire n _ → Wire n res.1
      | .input i => .input i
      | .gate j => res.2.2 j
    let normLine : Line σ n res.1 := line.mapWires mapW
    match findDuplicateLine res.2.1 normLine with
    | some j => ⟨res.1, res.2.1, Fin.lastCases (.gate j) res.2.2⟩
    | none =>
      ⟨res.1 + 1, res.2.1.gate normLine,
        Fin.lastCases (.gate (Fin.last res.1)) (fun j => (res.2.2 j).castSucc)⟩

private theorem dedupProgram_cost_le {σ : Signature} [DecidableEq σ.Op] {n g : ℕ}
    (p : Program σ n g) (cost : σ.Op → ℕ) :
    (dedupProgram p).2.1.cost cost ≤ p.cost cost := by
  induction p with
  | empty => exact le_rfl
  | gate p line ih =>
    rw [dedupProgram]
    cases findDuplicateLine (dedupProgram p).2.1 _ with
    | some j =>
      simp only [Program.cost_gate]
      exact ih.trans (Nat.le_add_right _ _)
    | none =>
      simp only [Program.cost_gate, Line.mapWires_op]
      exact Nat.add_le_add_right ih (cost line.op)

private theorem dedupProgram_size_le {σ : Signature} [DecidableEq σ.Op] {n g : ℕ}
    (p : Program σ n g) : (dedupProgram p).1 ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate p line ih =>
    rw [dedupProgram]
    cases findDuplicateLine (dedupProgram p).2.1 _ with
    | some j => exact ih.trans (Nat.le_succ _)
    | none => exact Nat.succ_le_succ ih

private theorem dedupProgram_eval {σ : Signature} [DecidableEq σ.Op] {n g : ℕ} {U : Type*}
    (p : Program σ n g) (I : Interpretation σ U) (x : Fin n → U) (j : Fin g) :
    (dedupProgram p).2.1.trace I x ((dedupProgram p).2.2 j) = p.eval I x j := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    have hmap (w : Wire n g) :
        (dedupProgram p).2.1.trace I x
            (match w with | .input i => .input i | .gate j => (dedupProgram p).2.2 j) =
          Wire.elim x (p.eval I x) w := by
      cases w with
      | input i => rfl
      | gate j' => exact ih j'
    rw [dedupProgram]
    cases hfind : findDuplicateLine (dedupProgram p).2.1
        (line.mapWires fun w =>
          match w with | .input i => .input i | .gate j => (dedupProgram p).2.2 j) with
    | some j0 =>
      have hlineEq := findDuplicateLine_spec hfind
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_apply,
          Program.eval_gate_last]
        rw [← (dedupProgram p).2.1.lines_eval I x j0, hlineEq]
        exact Line.eval_mapWires line _ I x x (p.eval I x) ((dedupProgram p).2.1.eval I x) hmap
      · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
        exact ih j'
    | none =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_apply,
          Program.eval_gate_last]
        exact Line.eval_mapWires line _ I x x (p.eval I x) ((dedupProgram p).2.1.eval I x) hmap
      · simp only [Fin.lastCases_castSucc, Program.trace_gate_castSucc, Program.eval_gate_castSucc]
        exact ih j'

/-- **Low-effort duplicate-gate elimination (`main.tex:634`)**: merges identical gates
(common-subexpression elimination) across any circuit. -/
def cleanupDuplicates {σ : Signature} {n m : ℕ} (c : Circuit σ n m) [DecidableEq σ.Op] :
    Circuit σ n m :=
  let res := dedupProgram c.program
  ⟨res.2.1, fun o => match c.outputs o with
    | .input i => .input i
    | .gate j => res.2.2 j⟩

/-- `cleanupDuplicates` preserves circuit evaluation (`main.tex:634`). -/
@[simp] theorem eval_cleanupDuplicates {σ : Signature} {n m : ℕ} {U : Type*}
    (c : Circuit σ n m) [DecidableEq σ.Op] (I : Interpretation σ U) (x : Fin n → U) :
    (cleanupDuplicates c).eval I x = c.eval I x := by
  funext o
  simp only [cleanupDuplicates, circuit_eval_apply]
  cases ho : c.outputs o with
  | input i => rfl
  | gate j =>
    simpa [Program.trace] using dedupProgram_eval c.program I x j

/-- `cleanupDuplicates` never increases total gate count. -/
theorem size_cleanupDuplicates_le {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) [DecidableEq σ.Op] : (cleanupDuplicates c).size ≤ c.size :=
  dedupProgram_size_le c.program

/-- `cleanupDuplicates` never increases binary-gate size (`main.tex:634`). -/
theorem binarySize_cleanupDuplicates_le {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) [DecidableEq σ.Op] : binarySize (cleanupDuplicates c) ≤ binarySize c :=
  dedupProgram_cost_le c.program (binaryCost σ)

/-! ### `MAJ₇` MSB Identity and Dangling-Gate Cleanup (`main.tex:635-640`) -/

/-- **`MAJ₇` equals the MSB of `SUM₇` (`main.tex:635-637`)**: for every 7-bit string `x`,
`MAJ₇(x) = (SUM₇(x))₂`. -/
theorem maj7_eq_sum7_msb (x : BitString 7) :
    majFun 7 x = sumFun 7 x ⟨2, by decide⟩ := by
  have hw : weight x ≤ 7 := BitString.weight_le_length x
  apply Bool.eq_iff_iff.mpr
  rw [majFun_eq_true_iff]
  simp only [sumFun_testBit]
  generalize weight x = w at hw ⊢
  interval_cases w <;> decide

private theorem eval_gate_lt {σ : Signature} {n g : ℕ} {U : Type*}
    (p : Program σ n g) (line : Line σ n g) (I : Interpretation σ U) (x : Fin n → U)
    (i : ℕ) (hi : i < g) :
    (p.gate line).eval I x ⟨i, Nat.lt_succ_of_lt hi⟩ = p.eval I x ⟨i, hi⟩ :=
  Program.eval_gate_castSucc p line I x ⟨i, hi⟩

private theorem eval_gate_eq {σ : Signature} {n g : ℕ} {U : Type*}
    (p : Program σ n g) (line : Line σ n g) (I : Interpretation σ U) (x : Fin n → U) :
    (p.gate line).eval I x ⟨g, Nat.lt_succ_self g⟩ = line.eval I x (p.eval I x) :=
  Program.eval_gate_last p line I x

/-- Append one carry-independent 5-binary-gate XAIG Full Adder on wires `(w0, w1, w2)` directly to
a program `p`, placing `sum` at gate `g + 3` and `carry` at gate `g + 7`. -/
private def appendFACarryIndep {n g : ℕ} (p : Program xaigSignature n g)
    (w0 w1 w2 : Wire n g) : Program xaigSignature n (g + 8) :=
  let w0₁ := w0.castSucc
  let w1₁ := w1.castSucc
  let w2₂ := w2.castSucc.castSucc
  let p1 : Program xaigSignature n (g + 1) := p.gate ⟨.xor, ![w0, w1]⟩
  let p2 : Program xaigSignature n (g + 2) := p1.gate ⟨.and, ![w0₁, w1₁]⟩
  let p3 : Program xaigSignature n (g + 3) := p2.gate ⟨.and, ![.gate ⟨g, by omega⟩, w2₂]⟩
  let p4 : Program xaigSignature n (g + 4) :=
    p3.gate ⟨.xor, ![.gate ⟨g, by omega⟩, w2₂.castSucc]⟩
  let p5 : Program xaigSignature n (g + 5) := p4.gate ⟨.not, ![.gate ⟨g + 1, by omega⟩]⟩
  let p6 : Program xaigSignature n (g + 6) := p5.gate ⟨.not, ![.gate ⟨g + 2, by omega⟩]⟩
  let p7 : Program xaigSignature n (g + 7) :=
    p6.gate ⟨.and, ![.gate ⟨g + 4, by omega⟩, .gate ⟨g + 5, by omega⟩]⟩
  p7.gate ⟨.not, ![.gate ⟨g + 6, by omega⟩]⟩

private theorem eval_appendFACarryIndep_old {n g : ℕ} (p : Program xaigSignature n g)
    (w0 w1 w2 : Wire n g) (x : BitString n) (j : Fin g) :
    (appendFACarryIndep p w0 w1 w2).eval xaigInterpretation x ⟨j.val, by omega⟩ =
      p.eval xaigInterpretation x j := by
  dsimp only [appendFACarryIndep]
  rw [eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega),
    eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega),
    eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega),
    eval_gate_lt (hi := by omega), eval_gate_lt (hi := j.isLt)]

private theorem eval_appendFACarryIndep_arith {n g : ℕ} (p : Program xaigSignature n g)
    (w0 w1 w2 : Wire n g) (x : BitString n) :
    ((appendFACarryIndep p w0 w1 w2).eval xaigInterpretation x ⟨g + 3, by omega⟩).toNat +
      2 * ((appendFACarryIndep p w0 w1 w2).eval xaigInterpretation x ⟨g + 7, by omega⟩).toNat =
    (p.trace xaigInterpretation x w0).toNat + (p.trace xaigInterpretation x w1).toNat +
      (p.trace xaigInterpretation x w2).toNat := by
  set a := p.trace xaigInterpretation x w0
  set b := p.trace xaigInterpretation x w1
  set c := p.trace xaigInterpretation x w2
  let p1 : Program xaigSignature n (g + 1) := p.gate ⟨.xor, ![w0, w1]⟩
  let p2 : Program xaigSignature n (g + 2) := p1.gate ⟨.and, ![w0.castSucc, w1.castSucc]⟩
  let p3 : Program xaigSignature n (g + 3) :=
    p2.gate ⟨.and, ![.gate ⟨g, by omega⟩, w2.castSucc.castSucc]⟩
  let p4 : Program xaigSignature n (g + 4) :=
    p3.gate ⟨.xor, ![.gate ⟨g, by omega⟩, w2.castSucc.castSucc.castSucc]⟩
  let p5 : Program xaigSignature n (g + 5) := p4.gate ⟨.not, ![.gate ⟨g + 1, by omega⟩]⟩
  let p6 : Program xaigSignature n (g + 6) := p5.gate ⟨.not, ![.gate ⟨g + 2, by omega⟩]⟩
  let p7 : Program xaigSignature n (g + 7) :=
    p6.gate ⟨.and, ![.gate ⟨g + 4, by omega⟩, .gate ⟨g + 5, by omega⟩]⟩
  let p8 : Program xaigSignature n (g + 8) := p7.gate ⟨.not, ![.gate ⟨g + 6, by omega⟩]⟩
  have hw0₁ : p1.trace xaigInterpretation x w0.castSucc = a :=
    Program.trace_gate_castSucc p _ xaigInterpretation x w0
  have hw1₁ : p1.trace xaigInterpretation x w1.castSucc = b :=
    Program.trace_gate_castSucc p _ xaigInterpretation x w1
  have hw2₁ : p1.trace xaigInterpretation x w2.castSucc = c :=
    Program.trace_gate_castSucc p _ xaigInterpretation x w2
  have hw2₂ : p2.trace xaigInterpretation x w2.castSucc.castSucc = c :=
    (Program.trace_gate_castSucc p1 _ xaigInterpretation x w2.castSucc).trans hw2₁
  have hw2₃ : p3.trace xaigInterpretation x w2.castSucc.castSucc.castSucc = c :=
    (Program.trace_gate_castSucc p2 _ xaigInterpretation x w2.castSucc.castSucc).trans hw2₂
  have hg0 : p1.eval xaigInterpretation x ⟨g, by omega⟩ = (a ^^ b) := by
    rw [eval_gate_eq]
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  have hg1 : p2.eval xaigInterpretation x ⟨g + 1, by omega⟩ = (a && b) := by
    rw [eval_gate_eq]
    simp only [Line.eval, xaigInterpretation_and, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact congrArg₂ (· && ·) hw0₁ hw1₁
  have hg2 : p3.eval xaigInterpretation x ⟨g + 2, by omega⟩ = ((a ^^ b) && c) := by
    rw [eval_gate_eq]
    have h0 : p2.eval xaigInterpretation x ⟨g, by omega⟩ = (a ^^ b) := by
      rw [eval_gate_lt (hi := by omega)]; exact hg0
    simp only [Line.eval, xaigInterpretation_and, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h0]
    exact congrArg (((a ^^ b) && ·)) hw2₂
  have hg3 : p4.eval xaigInterpretation x ⟨g + 3, by omega⟩ = ((a ^^ b) ^^ c) := by
    rw [eval_gate_eq]
    have h0 : p3.eval xaigInterpretation x ⟨g, by omega⟩ = (a ^^ b) := by
      rw [eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega)]; exact hg0
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h0]
    exact congrArg (((a ^^ b) ^^ ·)) hw2₃
  have hg4 : p5.eval xaigInterpretation x ⟨g + 4, by omega⟩ = !(a && b) := by
    rw [eval_gate_eq]
    have h1 : p4.eval xaigInterpretation x ⟨g + 1, by omega⟩ = (a && b) := by
      rw [eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega)]; exact hg1
    simp only [Line.eval, xaigInterpretation_not, Function.comp_apply, Matrix.cons_val_zero,
      Wire.elim_gate, h1]
  have hg5 : p6.eval xaigInterpretation x ⟨g + 5, by omega⟩ = !((a ^^ b) && c) := by
    rw [eval_gate_eq]
    have h2 : p5.eval xaigInterpretation x ⟨g + 2, by omega⟩ = ((a ^^ b) && c) := by
      rw [eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega)]; exact hg2
    simp only [Line.eval, xaigInterpretation_not, Function.comp_apply, Matrix.cons_val_zero,
      Wire.elim_gate, h2]
  have hg6 : p7.eval xaigInterpretation x ⟨g + 6, by omega⟩ = (!(a && b) && !((a ^^ b) && c)) := by
    rw [eval_gate_eq]
    have h4 : p6.eval xaigInterpretation x ⟨g + 4, by omega⟩ = !(a && b) := by
      rw [eval_gate_lt (hi := by omega)]; exact hg4
    simp only [Line.eval, xaigInterpretation_and, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h4, hg5]
  have hg7 : p8.eval xaigInterpretation x ⟨g + 7, by omega⟩ = !(!(a && b) && !((a ^^ b) && c)) := by
    rw [eval_gate_eq]
    simp only [Line.eval, xaigInterpretation_not, Function.comp_apply, Matrix.cons_val_zero,
      Wire.elim_gate, hg6]
  have hs : p8.eval xaigInterpretation x ⟨g + 3, by omega⟩ = ((a ^^ b) ^^ c) := by
    rw [eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega),
      eval_gate_lt (hi := by omega), eval_gate_lt (hi := by omega)]
    exact hg3
  change (p8.eval xaigInterpretation x ⟨g + 3, by omega⟩).toNat +
      2 * (p8.eval xaigInterpretation x ⟨g + 7, by omega⟩).toNat =
    a.toNat + b.toNat + c.toNat
  rw [hs, hg7]
  cases a <;> cases b <;> cases c <;> decide

private def sum7Prog1 : Program xaigSignature 7 8 :=
  appendFACarryIndep Program.empty (.input 0) (.input 1) (.input 2)

private def sum7Prog2 : Program xaigSignature 7 16 :=
  appendFACarryIndep sum7Prog1 (.input 3) (.input 4) (.input 5)

private def sum7Prog3 : Program xaigSignature 7 24 :=
  appendFACarryIndep sum7Prog2 (.gate ⟨3, by decide⟩) (.gate ⟨11, by decide⟩) (.input 6)

private def sum7Prog4 : Program xaigSignature 7 32 :=
  appendFACarryIndep sum7Prog3
    (.gate ⟨7, by decide⟩) (.gate ⟨15, by decide⟩) (.gate ⟨23, by decide⟩)

/-- A 4-Full-Adder (size-20) XAIG circuit for `SUM₇`, built from four carry-independent Full
Adder blocks (`main.tex:635-640`). -/
def sum7FourFAXAIG : Circuit xaigSignature 7 3 :=
  ⟨sum7Prog4, ![.gate ⟨19, by decide⟩, .gate ⟨27, by decide⟩, .gate ⟨31, by decide⟩]⟩

/-- `sum7FourFAXAIG` has binary-gate size `20`. -/
@[simp] theorem binarySize_sum7FourFAXAIG : binarySize sum7FourFAXAIG = 20 := by
  rfl

/-- `sum7FourFAXAIG` computes `SUM₇`. -/
theorem sum7FourFAXAIG_computes :
    sum7FourFAXAIG.Computes xaigInterpretation
      (fun x => fun i : Fin 3 => sumFun 7 x (Fin.cast (by decide : 3 = sumWidth 7) i)) := by
  intro x
  have h1 := eval_appendFACarryIndep_arith Program.empty (.input 0) (.input 1) (.input 2) x
  have h2 := eval_appendFACarryIndep_arith sum7Prog1 (.input 3) (.input 4) (.input 5) x
  have h3 := eval_appendFACarryIndep_arith sum7Prog2
    (.gate ⟨3, by decide⟩) (.gate ⟨11, by decide⟩) (.input 6) x
  have h4 := eval_appendFACarryIndep_arith sum7Prog3
    (.gate ⟨7, by decide⟩) (.gate ⟨15, by decide⟩) (.gate ⟨23, by decide⟩) x
  have hq2_3 : sum7Prog2.eval xaigInterpretation x ⟨3, by decide⟩ =
      sum7Prog1.eval xaigInterpretation x ⟨3, by decide⟩ :=
    eval_appendFACarryIndep_old sum7Prog1 (.input 3) (.input 4) (.input 5) x ⟨3, by decide⟩
  have hq2_7 : sum7Prog2.eval xaigInterpretation x ⟨7, by decide⟩ =
      sum7Prog1.eval xaigInterpretation x ⟨7, by decide⟩ :=
    eval_appendFACarryIndep_old sum7Prog1 (.input 3) (.input 4) (.input 5) x ⟨7, by decide⟩
  have hq3_7 : sum7Prog3.eval xaigInterpretation x ⟨7, by decide⟩ =
      sum7Prog1.eval xaigInterpretation x ⟨7, by decide⟩ :=
    (eval_appendFACarryIndep_old sum7Prog2 (.gate ⟨3, by decide⟩) (.gate ⟨11, by decide⟩)
      (.input 6) x ⟨7, by decide⟩).trans hq2_7
  have hq3_15 : sum7Prog3.eval xaigInterpretation x ⟨15, by decide⟩ =
      sum7Prog2.eval xaigInterpretation x ⟨15, by decide⟩ :=
    eval_appendFACarryIndep_old sum7Prog2 (.gate ⟨3, by decide⟩) (.gate ⟨11, by decide⟩)
      (.input 6) x ⟨15, by decide⟩
  have hq4_19 : sum7Prog4.eval xaigInterpretation x ⟨19, by decide⟩ =
      sum7Prog3.eval xaigInterpretation x ⟨19, by decide⟩ :=
    eval_appendFACarryIndep_old sum7Prog3 (.gate ⟨7, by decide⟩) (.gate ⟨15, by decide⟩)
      (.gate ⟨23, by decide⟩) x ⟨19, by decide⟩
  have hp1 : appendFACarryIndep Program.empty (.input 0) (.input 1) (.input 2) = sum7Prog1 := rfl
  have hp2 : appendFACarryIndep sum7Prog1 (.input 3) (.input 4) (.input 5) = sum7Prog2 := rfl
  have hp3 : appendFACarryIndep sum7Prog2 (.gate ⟨3, by decide⟩) (.gate ⟨11, by decide⟩)
      (.input 6) = sum7Prog3 := rfl
  have hp4 : appendFACarryIndep sum7Prog3 (.gate ⟨7, by decide⟩) (.gate ⟨15, by decide⟩)
      (.gate ⟨23, by decide⟩) = sum7Prog4 := rfl
  rw [hp1] at h1
  rw [hp2] at h2
  rw [hp3] at h3
  rw [hp4] at h4
  simp only [Program.trace_gateWire, Program.gateFunction_apply, Program.trace_input] at h1 h2 h3 h4
  rw [hq2_3] at h3
  rw [hq3_7, hq3_15] at h4
  set b0 := sum7Prog3.eval xaigInterpretation x ⟨19, by decide⟩
  set b1 := sum7Prog4.eval xaigInterpretation x ⟨27, by decide⟩
  set b2 := sum7Prog4.eval xaigInterpretation x ⟨31, by decide⟩
  have heval : sum7FourFAXAIG.eval xaigInterpretation x = ![b0, b1, b2] := by
    have ho0 : sum7FourFAXAIG.outputs ⟨0, by decide⟩ = Wire.gate ⟨19, by decide⟩ := rfl
    have ho1 : sum7FourFAXAIG.outputs ⟨1, by decide⟩ = Wire.gate ⟨27, by decide⟩ := rfl
    have ho2 : sum7FourFAXAIG.outputs ⟨2, by decide⟩ = Wire.gate ⟨31, by decide⟩ := rfl
    have hv0 : ∀ a b c : Bool, (![a, b, c] : Fin 3 → Bool) ⟨0, by decide⟩ = a := fun _ _ _ => rfl
    have hv1 : ∀ a b c : Bool, (![a, b, c] : Fin 3 → Bool) ⟨1, by decide⟩ = b := fun _ _ _ => rfl
    have hv2 : ∀ a b c : Bool, (![a, b, c] : Fin 3 → Bool) ⟨2, by decide⟩ = c := fun _ _ _ => rfl
    funext i
    fin_cases i
    · rw [circuit_eval_apply, ho0, Program.trace_gateWire,
        Program.gateFunction_apply, hv0]
      exact hq4_19
    · rw [circuit_eval_apply, ho1, Program.trace_gateWire,
        Program.gateFunction_apply, hv1]
      rfl
    · rw [circuit_eval_apply, ho2, Program.trace_gateWire,
        Program.gateFunction_apply, hv2]
      rfl
  rw [heval]
  have hw : weight x = (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat +
      (x 4).toNat + (x 5).toNat + (x 6).toNat := by
    rw [weight_eq_sum_toNat]
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  have htot : b0.toNat + 2 * b1.toNat + 4 * b2.toNat = weight x := by
    have hs1 : (sum7Prog1.eval xaigInterpretation x ⟨3, by decide⟩).toNat +
        2 * (sum7Prog1.eval xaigInterpretation x ⟨7, by decide⟩).toNat =
        (x 0).toNat + (x 1).toNat + (x 2).toNat := h1
    have hs2 : (sum7Prog2.eval xaigInterpretation x ⟨11, by decide⟩).toNat +
        2 * (sum7Prog2.eval xaigInterpretation x ⟨15, by decide⟩).toNat =
        (x 3).toNat + (x 4).toNat + (x 5).toNat := h2
    have hs3 : b0.toNat + 2 * (sum7Prog3.eval xaigInterpretation x ⟨23, by decide⟩).toNat =
        (sum7Prog1.eval xaigInterpretation x ⟨3, by decide⟩).toNat +
          (sum7Prog2.eval xaigInterpretation x ⟨11, by decide⟩).toNat + (x 6).toNat := h3
    have hs4 : b1.toNat + 2 * b2.toNat =
        (sum7Prog1.eval xaigInterpretation x ⟨7, by decide⟩).toNat +
          (sum7Prog2.eval xaigInterpretation x ⟨15, by decide⟩).toNat +
          (sum7Prog3.eval xaigInterpretation x ⟨23, by decide⟩).toNat := h4
    omega
  have hbits3 : ∀ (a b c : Bool) (w : ℕ),
      a.toNat + 2 * b.toNat + 4 * c.toNat = w → ![a, b, c] = binOfNat 3 w := by
    intro a b c w h
    have hnat : natOfBits ![a, b, c] = w := by
      rw [natOfBits_eq_sum]
      simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
        Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      omega
    rw [← hnat, binOfNat_natOfBits]
  have hbits : ![b0, b1, b2] = binOfNat 3 (weight x) := hbits3 b0 b1 b2 (weight x) htot
  funext i
  have hi := congrFun hbits i
  simpa [sumFun_testBit, binOfNat_apply] using hi

/-- Uncleaned `MAJ₇` circuit obtained by projecting `sum7FourFAXAIG` to its MSB (`main.tex:636`). -/
def maj7RawXAIG : Circuit xaigSignature 7 1 :=
  sum7FourFAXAIG.comapOutputs (fun _ => 2)

/-- **`MAJ₇` low-effort cleanup theorem (`main.tex:635-640`)**: projecting `sum7FourFAXAIG` (size
`20`) to its MSB and running `cleanupDangling` removes **exactly 2** unnecessary binary gates
(the unused sum gates of the last two Full Adders), yielding an `18`-gate XAIG circuit for
`MAJ₇`. -/
theorem maj7_cleanup_removes_two_gates :
    (cleanupDangling maj7RawXAIG).Computes xaigInterpretation (single (majFun 7)) ∧
      binarySize maj7RawXAIG = 20 ∧
      binarySize (cleanupDangling maj7RawXAIG) = 18 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    funext j
    fin_cases j
    rw [eval_cleanupDangling, maj7RawXAIG, Circuit.eval_comapOutputs]
    simp only [single_apply, Function.comp_apply]
    have h2 := congrFun (sum7FourFAXAIG_computes x) 2
    rw [maj7_eq_sum7_msb, h2]
    congr 1
  · simp [maj7RawXAIG]
  · rw [binarySize_cleanupDangling_eq]
    decide

/-! ### Section 3.3.2: High-Effort Subcircuit Replacement and Size-11 `SUM₅` (`main.tex:659-677`) -/

/-- A circuit containing a subcircuit `sub` fed by `inner` and consumed by `outer`. -/
def composeWithSub {σ : Signature} {n p k m : ℕ}
    (outer : Circuit σ (n + k) m) (sub : Circuit σ p k) (inner : Circuit σ n p) :
    Circuit σ n m :=
  outer.comp ((Circuit.id σ n).append (sub.comp inner))

/-- **High-effort subcircuit replacement soundness (`main.tex:659-667`)**: replacing a subcircuit
`sub` by any `sub'` agreeing with `sub` on the reachable inputs `Set.range (inner.eval I)`
preserves the function computed by the full circuit and adjusts binary-gate size by the exact
difference `binarySize sub' - binarySize sub`. -/
theorem subcircuit_replace_sound {σ : Signature} {n p k m : ℕ}
    {I : Interpretation σ Bool}
    (outer : Circuit σ (n + k) m) (sub sub' : Circuit σ p k) (inner : Circuit σ n p)
    (hagree : Set.EqOn (sub'.eval I) (sub.eval I) (Set.range (inner.eval I))) :
    (composeWithSub outer sub' inner).eval I = (composeWithSub outer sub inner).eval I ∧
      binarySize (composeWithSub outer sub' inner) + binarySize sub =
        binarySize (composeWithSub outer sub inner) + binarySize sub' := by
  constructor
  · funext x
    simp only [composeWithSub, Circuit.eval_comp, Circuit.eval_append]
    rw [hagree ⟨x, rfl⟩]
  · simp only [composeWithSub, binarySize_comp, binarySize_append, binarySize_id, zero_add]
    omega

/-- Block-composed **size-12** XAIG circuit for `SUM₅` out of two Full Adders and one Half Adder
(`main.tex:668-669`). -/
def sum5BlockXAIG : Circuit xaigSignature 5 3 :=
  let fa1 : Circuit xaigSignature 5 2 := fullAdderXAIG.mapInputs ![0, 1, 2]
  let stage1 : Circuit xaigSignature 5 4 :=
    fa1.append (Circuit.wiring xaigSignature ![3, 4])
  let fa2 : Circuit xaigSignature 4 2 := fullAdderXAIG.mapInputs ![0, 2, 3]
  let stage2 : Circuit xaigSignature 4 3 :=
    fa2.append (Circuit.wiring xaigSignature ![1])
  let ha : Circuit xaigSignature 3 2 := halfAdderXAIG.mapInputs ![2, 1]
  let stage3 : Circuit xaigSignature 3 3 :=
    (Circuit.wiring xaigSignature ![0]).append ha
  (stage3.comp stage2).comp stage1

/-- `sum5BlockXAIG` has binary-gate size `12` (`2 * 5 + 2`, `main.tex:669`). -/
@[simp] theorem binarySize_sum5BlockXAIG : binarySize sum5BlockXAIG = 12 := by
  simp [sum5BlockXAIG]

/-- `sum5BlockXAIG` computes `SUM₅` (`main.tex:668-669`). -/
theorem sum5BlockXAIG_computes :
    sum5BlockXAIG.Computes xaigInterpretation
      (fun x => fun i : Fin 3 => sumFun 5 x (Fin.cast (by decide : 3 = sumWidth 5) i)) := by
  intro x
  set r1 := fullAdderXAIG.eval xaigInterpretation ![x 0, x 1, x 2]
  set r2 := fullAdderXAIG.eval xaigInterpretation ![r1 0, x 3, x 4]
  set r3 := halfAdderXAIG.eval xaigInterpretation ![r1 1, r2 1]
  have h1in : x ∘ ![0, 1, 2] = ![x 0, x 1, x 2] := by funext k; fin_cases k <;> rfl
  let s1 : BitString 4 := ![r1 0, r1 1, x 3, x 4]
  have hs1 :
      ((fullAdderXAIG.mapInputs ![0, 1, 2]).append
          (Circuit.wiring xaigSignature ![3, 4])).eval xaigInterpretation x = s1 := by
    rw [Circuit.eval_append, Circuit.eval_mapInputs, Circuit.eval_wiring, h1in]
    funext i
    fin_cases i <;> rfl
  have h2in : s1 ∘ ![0, 2, 3] = ![r1 0, x 3, x 4] := by funext k; fin_cases k <;> rfl
  let s2 : BitString 3 := ![r2 0, r2 1, r1 1]
  have hs2 :
      ((fullAdderXAIG.mapInputs ![0, 2, 3]).append
          (Circuit.wiring xaigSignature ![1])).eval xaigInterpretation s1 = s2 := by
    rw [Circuit.eval_append, Circuit.eval_mapInputs, Circuit.eval_wiring, h2in]
    funext i
    fin_cases i <;> rfl
  have h3in : s2 ∘ ![2, 1] = ![r1 1, r2 1] := by funext k; fin_cases k <;> rfl
  have hs3 :
      ((Circuit.wiring xaigSignature ![0]).append
          (halfAdderXAIG.mapInputs ![2, 1])).eval xaigInterpretation s2 = ![r2 0, r3 0, r3 1] := by
    rw [Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_mapInputs, h3in]
    funext i
    fin_cases i <;> rfl
  have heval : sum5BlockXAIG.eval xaigInterpretation x = ![r2 0, r3 0, r3 1] := by
    dsimp only [sum5BlockXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comp, hs1, hs2, hs3]
  rw [heval]
  have h1 : (r1 0).toNat + 2 * (r1 1).toNat = (x 0).toNat + (x 1).toNat + (x 2).toNat :=
    fullAdderXAIG_arith (x 0) (x 1) (x 2)
  have h2 : (r2 0).toNat + 2 * (r2 1).toNat = (r1 0).toNat + (x 3).toNat + (x 4).toNat :=
    fullAdderXAIG_arith (r1 0) (x 3) (x 4)
  have h3 : (r3 0).toNat + 2 * (r3 1).toNat = (r1 1).toNat + (r2 1).toNat :=
    halfAdderXAIG_arith (r1 1) (r2 1)
  have hw : weight x = (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat := by
    rw [weight_eq_sum_toNat]
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  have hnat : natOfBits ![r2 0, r3 0, r3 1] = weight x := by
    rw [natOfBits_eq_sum]
    simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
      Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change (r2 0).toNat + (r3 0).toNat * 2 + (r3 1).toNat * 4 = _
    omega
  have hbits : ![r2 0, r3 0, r3 1] = binOfNat 3 (weight x) := by
    rw [← hnat, binOfNat_natOfBits]
  funext i
  have hi := congrFun hbits i
  simpa [sumFun_testBit, binOfNat_apply] using hi

private def sum5P0 : Program xaigSignature 5 1 :=
  Program.empty.gate ⟨.xor, ![.input 0, .input 1]⟩
private def sum5P1 : Program xaigSignature 5 2 :=
  sum5P0.gate ⟨.xor, ![.input 1, .input 2]⟩
private def sum5P2 : Program xaigSignature 5 3 :=
  sum5P1.gate ⟨.not, ![.gate ⟨0, by decide⟩]⟩
private def sum5P3 : Program xaigSignature 5 4 :=
  sum5P2.gate ⟨.not, ![.gate ⟨1, by decide⟩]⟩
private def sum5P4 : Program xaigSignature 5 5 :=
  sum5P3.gate ⟨.and, ![.gate ⟨2, by decide⟩, .gate ⟨3, by decide⟩]⟩
private def sum5P5 : Program xaigSignature 5 6 :=
  sum5P4.gate ⟨.not, ![.gate ⟨4, by decide⟩]⟩
private def sum5P6 : Program xaigSignature 5 7 :=
  sum5P5.gate ⟨.xor, ![.gate ⟨0, by decide⟩, .input 2]⟩
private def sum5P7 : Program xaigSignature 5 8 :=
  sum5P6.gate ⟨.xor, ![.gate ⟨6, by decide⟩, .input 3]⟩
private def sum5P8 : Program xaigSignature 5 9 :=
  sum5P7.gate ⟨.xor, ![.gate ⟨6, by decide⟩, .input 4]⟩
private def sum5P9 : Program xaigSignature 5 10 :=
  sum5P8.gate ⟨.and, ![.gate ⟨7, by decide⟩, .gate ⟨8, by decide⟩]⟩
private def sum5P10 : Program xaigSignature 5 11 :=
  sum5P9.gate ⟨.xor, ![.gate ⟨7, by decide⟩, .input 4]⟩
private def sum5P11 : Program xaigSignature 5 12 :=
  sum5P10.gate ⟨.xor, ![.gate ⟨5, by decide⟩, .gate ⟨9, by decide⟩]⟩
private def sum5P12 : Program xaigSignature 5 13 :=
  sum5P11.gate ⟨.xor, ![.gate ⟨6, by decide⟩, .gate ⟨5, by decide⟩]⟩
private def sum5P13 : Program xaigSignature 5 14 :=
  sum5P12.gate ⟨.not, ![.gate ⟨11, by decide⟩]⟩
private def sum5P14 : Program xaigSignature 5 15 :=
  sum5P13.gate ⟨.and, ![.gate ⟨12, by decide⟩, .gate ⟨13, by decide⟩]⟩

/-- Minimized **size-11** XAIG circuit for `SUM₅` (`main.tex:670-671`, Table 3), improving the
size-12 block circuit by one gate via shared pivot `s₁ = x₀ ⊕ x₁ ⊕ x₂`:
`g0 = x₀ ⊕ x₁`, `g1 = x₁ ⊕ x₂`, `d1 = g0 ∨ g1`, `s1 = g0 ⊕ x₂`, `g5 = s1 ⊕ x₃`, `g6 = s1 ⊕ x₄`,
`d2 = g5 ∧ g6`, `b0 = g5 ⊕ x₄`, `b1 = d1 ⊕ d2`, `c1 = s1 ⊕ d1`, `b2 = c1 ∧ ¬b1`. -/
def sum5MinXAIG : Circuit xaigSignature 5 3 :=
  ⟨sum5P14, ![.gate ⟨10, by decide⟩, .gate ⟨11, by decide⟩, .gate ⟨14, by decide⟩]⟩

/-- `sum5MinXAIG` has binary-gate size `11` (`main.tex:670-671`, Table 3). -/
@[simp] theorem binarySize_sum5MinXAIG : binarySize sum5MinXAIG = 11 := by
  rfl

/-- `sum5MinXAIG` computes `SUM₅` (`main.tex:670-671`, Table 3). -/
theorem sum5MinXAIG_computes :
    sum5MinXAIG.Computes xaigInterpretation
      (fun x => fun i : Fin 3 => sumFun 5 x (Fin.cast (by decide : 3 = sumWidth 5) i)) := by
  intro x
  have hwt : weight x =
      (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat := by
    rw [weight_eq_sum_toNat, Fin.sum_univ_five]
  let b0 := x 0; let b1 := x 1; let b2 := x 2; let b3 := x 3; let b4 := x 4
  let g0 := b0 ^^ b1
  let g1 := b1 ^^ b2
  let g2 := !g0
  let g3 := !g1
  let g4 := g2 && g3
  let g5 := !g4
  let g6 := g0 ^^ b2
  let g7 := g6 ^^ b3
  let g8 := g6 ^^ b4
  let g9 := g7 && g8
  let g10 := g7 ^^ b4
  let g11 := g5 ^^ g9
  let g12 := g6 ^^ g5
  let g13 := !g11
  let g14 := g12 && g13
  have e0 : sum5P0.eval xaigInterpretation x ⟨0, by decide⟩ = g0 := by
    rw [sum5P0, eval_gate_eq]; rfl
  have e1 : sum5P1.eval xaigInterpretation x ⟨1, by decide⟩ = g1 := by
    rw [sum5P1, eval_gate_eq]; rfl
  have e2 : sum5P2.eval xaigInterpretation x ⟨2, by decide⟩ = g2 := by
    rw [sum5P2, eval_gate_eq]
    have h0 : sum5P1.eval xaigInterpretation x ⟨0, by decide⟩ = g0 := by
      rw [sum5P1, eval_gate_lt (hi := by decide)]; exact e0
    simp only [Line.eval, xaigInterpretation_not, Function.comp_apply, Matrix.cons_val_zero,
      Wire.elim_gate, h0, g2]
  have e3 : sum5P3.eval xaigInterpretation x ⟨3, by decide⟩ = g3 := by
    rw [sum5P3, eval_gate_eq]
    have h1 : sum5P2.eval xaigInterpretation x ⟨1, by decide⟩ = g1 := by
      rw [sum5P2, eval_gate_lt (hi := by decide)]; exact e1
    simp only [Line.eval, xaigInterpretation_not, Function.comp_apply, Matrix.cons_val_zero,
      Wire.elim_gate, h1, g3]
  have e4 : sum5P4.eval xaigInterpretation x ⟨4, by decide⟩ = g4 := by
    rw [sum5P4, eval_gate_eq]
    have h2 : sum5P3.eval xaigInterpretation x ⟨2, by decide⟩ = g2 := by
      rw [sum5P3, eval_gate_lt (hi := by decide)]; exact e2
    simp only [Line.eval, xaigInterpretation_and, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h2, e3, g4]
  have e5 : sum5P5.eval xaigInterpretation x ⟨5, by decide⟩ = g5 := by
    rw [sum5P5, eval_gate_eq]
    simp only [Line.eval, xaigInterpretation_not, Function.comp_apply, Matrix.cons_val_zero,
      Wire.elim_gate, e4, g5]
  have e6 : sum5P6.eval xaigInterpretation x ⟨6, by decide⟩ = g6 := by
    rw [sum5P6, eval_gate_eq]
    have h0 : sum5P5.eval xaigInterpretation x ⟨0, by decide⟩ = g0 := by
      rw [sum5P5, eval_gate_lt (hi := by decide), sum5P4, eval_gate_lt (hi := by decide),
        sum5P3, eval_gate_lt (hi := by decide), sum5P2, eval_gate_lt (hi := by decide),
        sum5P1, eval_gate_lt (hi := by decide)]
      exact e0
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, Wire.elim_input, h0, g6, b2]
  have e7 : sum5P7.eval xaigInterpretation x ⟨7, by decide⟩ = g7 := by
    rw [sum5P7, eval_gate_eq]
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, Wire.elim_input, e6, g7, b3]
  have e8 : sum5P8.eval xaigInterpretation x ⟨8, by decide⟩ = g8 := by
    rw [sum5P8, eval_gate_eq]
    have h6 : sum5P7.eval xaigInterpretation x ⟨6, by decide⟩ = g6 := by
      rw [sum5P7, eval_gate_lt (hi := by decide)]; exact e6
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, Wire.elim_input, h6, g8, b4]
  have e9 : sum5P9.eval xaigInterpretation x ⟨9, by decide⟩ = g9 := by
    rw [sum5P9, eval_gate_eq]
    have h7 : sum5P8.eval xaigInterpretation x ⟨7, by decide⟩ = g7 := by
      rw [sum5P8, eval_gate_lt (hi := by decide)]; exact e7
    simp only [Line.eval, xaigInterpretation_and, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h7, e8, g9]
  have e10 : sum5P10.eval xaigInterpretation x ⟨10, by decide⟩ = g10 := by
    rw [sum5P10, eval_gate_eq]
    have h7 : sum5P9.eval xaigInterpretation x ⟨7, by decide⟩ = g7 := by
      rw [sum5P9, eval_gate_lt (hi := by decide), sum5P8, eval_gate_lt (hi := by decide)]; exact e7
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, Wire.elim_input, h7, g10, b4]
  have e11 : sum5P11.eval xaigInterpretation x ⟨11, by decide⟩ = g11 := by
    rw [sum5P11, eval_gate_eq]
    have h5 : sum5P10.eval xaigInterpretation x ⟨5, by decide⟩ = g5 := by
      rw [sum5P10, eval_gate_lt (hi := by decide), sum5P9, eval_gate_lt (hi := by decide),
        sum5P8, eval_gate_lt (hi := by decide), sum5P7, eval_gate_lt (hi := by decide),
        sum5P6, eval_gate_lt (hi := by decide)]
      exact e5
    have h9 : sum5P10.eval xaigInterpretation x ⟨9, by decide⟩ = g9 := by
      rw [sum5P10, eval_gate_lt (hi := by decide)]; exact e9
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h5, h9, g11]
  have e12 : sum5P12.eval xaigInterpretation x ⟨12, by decide⟩ = g12 := by
    rw [sum5P12, eval_gate_eq]
    have h6 : sum5P11.eval xaigInterpretation x ⟨6, by decide⟩ = g6 := by
      rw [sum5P11, eval_gate_lt (hi := by decide), sum5P10, eval_gate_lt (hi := by decide),
        sum5P9, eval_gate_lt (hi := by decide), sum5P8, eval_gate_lt (hi := by decide),
        sum5P7, eval_gate_lt (hi := by decide)]
      exact e6
    have h5 : sum5P11.eval xaigInterpretation x ⟨5, by decide⟩ = g5 := by
      rw [sum5P11, eval_gate_lt (hi := by decide), sum5P10, eval_gate_lt (hi := by decide),
        sum5P9, eval_gate_lt (hi := by decide), sum5P8, eval_gate_lt (hi := by decide),
        sum5P7, eval_gate_lt (hi := by decide), sum5P6, eval_gate_lt (hi := by decide)]
      exact e5
    simp only [Line.eval, xaigInterpretation_xor, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h6, h5, g12]
  have e13 : sum5P13.eval xaigInterpretation x ⟨13, by decide⟩ = g13 := by
    rw [sum5P13, eval_gate_eq]
    have h11 : sum5P12.eval xaigInterpretation x ⟨11, by decide⟩ = g11 := by
      rw [sum5P12, eval_gate_lt (hi := by decide)]; exact e11
    simp only [Line.eval, xaigInterpretation_not, Function.comp_apply, Matrix.cons_val_zero,
      Wire.elim_gate, h11, g13]
  have e14 : sum5P14.eval xaigInterpretation x ⟨14, by decide⟩ = g14 := by
    rw [sum5P14, eval_gate_eq]
    have h12 : sum5P13.eval xaigInterpretation x ⟨12, by decide⟩ = g12 := by
      rw [sum5P13, eval_gate_lt (hi := by decide)]; exact e12
    simp only [Line.eval, xaigInterpretation_and, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate, h12, e13, g14]
  have hev0 : sum5P14.eval xaigInterpretation x ⟨10, by decide⟩ = g10 := by
    rw [sum5P14, eval_gate_lt (hi := by decide), sum5P13, eval_gate_lt (hi := by decide),
      sum5P12, eval_gate_lt (hi := by decide), sum5P11, eval_gate_lt (hi := by decide)]
    exact e10
  have hev1 : sum5P14.eval xaigInterpretation x ⟨11, by decide⟩ = g11 := by
    rw [sum5P14, eval_gate_lt (hi := by decide), sum5P13, eval_gate_lt (hi := by decide),
      sum5P12, eval_gate_lt (hi := by decide)]
    exact e11
  have ho0 : sum5MinXAIG.outputs ⟨0, by decide⟩ = Wire.gate ⟨10, by decide⟩ := rfl
  have ho1 : sum5MinXAIG.outputs ⟨1, by decide⟩ = Wire.gate ⟨11, by decide⟩ := rfl
  have ho2 : sum5MinXAIG.outputs ⟨2, by decide⟩ = Wire.gate ⟨14, by decide⟩ := rfl
  funext j
  simp only [sumFun_testBit, Fin.val_cast, hwt]
  fin_cases j
  · simp only [circuit_eval_apply, ho0, Program.trace_gateWire,
      Program.gateFunction_apply]
    change sum5P14.eval xaigInterpretation x ⟨10, by decide⟩ = _
    rw [hev0]
    dsimp only [g10, g7, g6, g0, b0, b1, b2, b3, b4]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> rfl
  · simp only [circuit_eval_apply, ho1, Program.trace_gateWire,
      Program.gateFunction_apply]
    change sum5P14.eval xaigInterpretation x ⟨11, by decide⟩ = _
    rw [hev1]
    dsimp only [g11, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0, b0, b1, b2, b3, b4]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> rfl
  · simp only [circuit_eval_apply, ho2, Program.trace_gateWire,
      Program.gateFunction_apply]
    change sum5P14.eval xaigInterpretation x ⟨14, by decide⟩ = _
    rw [e14]
    dsimp only [g14, g13, g12, g11, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0, b0, b1, b2, b3, b4]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> rfl

/-- Corollary: `size_XAIG(SUM₅) ≤ 11` (Table 3, `main.tex:773`). -/
theorem xaigComplexity_sumFun_five_le : xaigComplexity (sumFun 5) ≤ 11 := by
  have hcast : sumWidth 5 = 3 := by decide
  let c : Circuit xaigSignature 5 (sumWidth 5) := sum5MinXAIG.comapOutputs (Fin.cast hcast)
  have hc : c.Computes xaigInterpretation (sumFun 5) := by
    intro x
    funext i
    simp only [c, Circuit.eval_comapOutputs, Function.comp_apply]
    have h := congrFun (sum5MinXAIG_computes x) (Fin.cast hcast i)
    simpa using h
  exact (binaryComplexity_le_of_computes c hc).trans_eq (by simp [c])

end Papers.arxiv_2412_14933
