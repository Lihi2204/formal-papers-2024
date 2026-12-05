module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei
   Zhang, Xin Wang, "Quantum Algorithm for Reversing Unknown Unitary Evolutions",
   arXiv:2403.04704, https://arxiv.org/abs/2403.04704. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04704.Amplifier
public import Papers.arxiv_2403_04704.ComplexConjugation
import Mathlib.Tactic.Ring

/-!
# Parallel-Oracle Quantum Circuit Model and QURA Register Lifting

This module defines the $U$-independent parallel-oracle quantum circuit model
(`QuditOracleLayer`, `QuditOracleCircuit`, `queryCount`, `oracleDepth`, `evalCircuit`), the QURA
ancilla register `QuraAncilla d` of dimension $2 d^d$ ($d \ge 2$), the register-splitting
equivalence `quraSplitEquiv d`, and the wire-0 lifting and embedding operators `liftAmpToWire0`
and `embedAmp` with their intertwining laws.

## Main definitions

* `Papers.arxiv_2403_04704.parallelWireOp`: parallel application of an oracle $U$ on a subset of
  wires in `Fin k → ZMod d`.
* `Papers.arxiv_2403_04704.QuditOracleLayer`, `QuditOracleCircuit`: $U$-independent quantum
  circuit layers (fixed unitaries and parallel oracle calls).
* `Papers.arxiv_2403_04704.queryCount`, `oracleDepth`, `evalCircuit`: total query count,
  parallel oracle depth, and unitary matrix semantics.
* `Papers.arxiv_2403_04704.QuraCtrlAnc`, `QuraAncilla`, `quraInitAnc`, `quraSplitEquiv`: QURA
  ancilla space of dimension $2 d^d$ ($d \ge 2$) and its canonical split into ancilla $\times$
  data qudit.
* `Papers.arxiv_2403_04704.liftAmpToWire0`, `embedAmp`: lifting amplifier gates to wire `0` and
  embedding the single-qudit amplifier space into the full QURA register.

## Main results

* `Papers.arxiv_2403_04704.parallelWireOp_mem_unitaryGroup`, `evalCircuit_mem_unitaryGroup`:
  unitarity of parallel oracle layers and circuits.
* `Papers.arxiv_2403_04704.rem_qura_ancilla_card`: `Fintype.card (QuraAncilla d) = 2 * d ^ d`
  for $d \ge 2$ (Remark 1, $O(d \log d)$ ancilla qubits).
* `Papers.arxiv_2403_04704.liftAmpToWire0_mul_embedAmp`, `kronecker_one_mul_embedAmp`,
  `embedAmp_mul_init_eq_quraInitAnc`: intertwining laws between the full QURA register and the
  single-qudit amplifier space.
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix Finset
open scoped Kronecker

/-! ### Parallel-oracle quantum circuit model -/

section OracleCircuitModel

/-- Apply a single-qudit operator `U` in parallel on the wires in `wires : Finset (Fin k)` and
the identity on all other wires of `Fin k → ZMod d`. -/
def parallelWireOp {d k : ℕ} (wires : Finset (Fin k))
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (Fin k → ZMod d) (Fin k → ZMod d) ℂ :=
  fun x y ↦ ∏ r : Fin k, if r ∈ wires then U (x r) (y r) else if x r = y r then 1 else 0

theorem parallelWireOp_apply {d k : ℕ} (wires : Finset (Fin k))
    (U : Matrix (ZMod d) (ZMod d) ℂ) (x y : Fin k → ZMod d) :
    parallelWireOp wires U x y =
      ∏ r : Fin k, if r ∈ wires then U (x r) (y r) else if x r = y r then 1 else 0 := by
  rfl

theorem parallelWireOp_univ {d k : ℕ} (U : Matrix (ZMod d) (ZMod d) ℂ) :
    parallelWireOp (Finset.univ : Finset (Fin k)) U = tensorPowMatrix k U := by
  ext x y
  simp [parallelWireOp_apply, tensorPowMatrix_apply]

theorem parallelWireOp_mul {d k : ℕ} [NeZero d] (wires : Finset (Fin k))
    (A B : Matrix (ZMod d) (ZMod d) ℂ) :
    parallelWireOp wires A * parallelWireOp wires B = parallelWireOp wires (A * B) := by
  ext x z
  rw [Matrix.mul_apply, parallelWireOp_apply]
  simp only [parallelWireOp_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (r : Fin k) (y : ZMod d) ↦
    (if r ∈ wires then A (x r) y else if x r = y then 1 else 0) *
      (if r ∈ wires then B y (z r) else if y = z r then 1 else 0)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases hr : r ∈ wires
  · simp [hr, Matrix.mul_apply]
  · simp only [hr, ite_false]
    rw [Finset.sum_eq_single (x r)]
    · by_cases hxz : x r = z r <;> simp [hxz]
    · intro y _ hy
      have hne : x r ≠ y := Ne.symm hy
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem parallelWireOp_conjTranspose {d k : ℕ} (wires : Finset (Fin k))
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    (parallelWireOp wires U)ᴴ = parallelWireOp wires Uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, parallelWireOp_apply, star_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases hr : r ∈ wires
  · simp [hr]
  · by_cases hxy : y r = x r
    · simp [hr, hxy]
    · have hne : x r ≠ y r := Ne.symm hxy
      simp [hr, hxy, hne]

theorem parallelWireOp_one {d k : ℕ} (wires : Finset (Fin k)) :
    parallelWireOp wires (1 : Matrix (ZMod d) (ZMod d) ℂ) = 1 := by
  ext x y
  rw [parallelWireOp_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
    have hex : ∃ r : Fin k, x r ≠ y r := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    by_cases hr : r₀ ∈ wires <;> simp [hr, hr₀]

theorem parallelWireOp_mem_unitaryGroup {d k : ℕ} [NeZero d] (wires : Finset (Fin k))
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    parallelWireOp wires U ∈ unitaryGroup (Fin k → ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, parallelWireOp_conjTranspose,
    parallelWireOp_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU,
    parallelWireOp_one]

/-- Calling the oracle `U` on wire `0` intertwines `embedFirstQudit d` with `U`. -/
theorem parallelWireOp_singleton_zero_mul_embed {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    parallelWireOp ({⟨0, by omega⟩} : Finset (Fin (d - 1))) U * embedFirstQudit d =
      embedFirstQudit d * U := by
  have hk : 0 < d - 1 := by omega
  let r0 : Fin (d - 1) := ⟨0, hk⟩
  ext f j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs :
      ∑ y : Fin (d - 1) → ZMod d, parallelWireOp ({r0} : Finset (Fin (d - 1))) U f y *
        embedFirstQudit d y j =
      parallelWireOp ({r0} : Finset (Fin (d - 1))) U f (initAncWire j) := by
    rw [Finset.sum_eq_single (initAncWire (d := d) j)]
    · rw [embedFirstQudit_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    · intro y _ hy
      rw [embedFirstQudit_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, parallelWireOp_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
  have hfirst :
      (if r0 ∈ ({r0} : Finset (Fin (d - 1))) then U (f r0) (initAncWire j r0)
        else if f r0 = initAncWire j r0 then 1 else 0) = U (f r0) j := by
    simp [r0]
  rw [hfirst]
  by_cases hanc : ∀ r : Fin (d - 1), r ≠ r0 → f r = 0
  · have hf_eq : f = initAncWire (d := d) (f r0) := by
      ext r
      by_cases hr : r = r0
      · subst hr; simp [r0]
      · have hr_val : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
        simp [hr_val, hanc r hr]
    have hprod1 :
        ∏ r ∈ Finset.univ.erase r0,
          (if r ∈ ({r0} : Finset (Fin (d - 1))) then U (f r) (initAncWire j r)
            else if f r = initAncWire j r then 1 else 0) = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
      have hval : r.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      simp [hne, hval, hanc r hne]
    rw [hprod1, mul_one, Finset.sum_eq_single (f r0)]
    · rw [embedFirstQudit_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hf_eq h), one_mul]
    · intro a _ ha
      have hne : f ≠ initAncWire (d := d) a := fun h ↦ by
        have h0 := congr_fun h r0
        simp [r0] at h0
        exact ha h0.symm
      rw [embedFirstQudit_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hanc
    obtain ⟨r₁, hr₁_ne, hr₁_nz⟩ := hanc
    have hprod0 :
        ∏ r ∈ Finset.univ.erase r0,
          (if r ∈ ({r0} : Finset (Fin (d - 1))) then U (f r) (initAncWire j r)
            else if f r = initAncWire j r then 1 else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr₁_ne, Finset.mem_univ _⟩) ?_
      have hval : r₁.1 ≠ 0 := fun h0 ↦ hr₁_ne (Fin.ext h0)
      simp [hr₁_ne, hval, hr₁_nz]
    rw [hprod0, mul_zero]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : f ≠ initAncWire (d := d) a := fun h ↦ by
      have h1 := congr_fun h r₁
      have hval : r₁.1 ≠ 0 := fun h0 ↦ hr₁_ne (Fin.ext h0)
      simp only [initAncWire_apply, hval, ↓reduceIte] at h1
      exact hr₁_nz h1
    rw [embedFirstQudit_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]

/-- One layer of a $U$-independent quantum oracle circuit on ancilla register `α` and `k`
`d`-dimensional qudit wires: either a fixed unitary gate `V` (independent of `U`) or a parallel
oracle layer applying `U` simultaneously on the wires in `wires`. -/
inductive QuditOracleLayer (α : Type*) [Fintype α] [DecidableEq α] (d k : ℕ) [NeZero d] where
  | fixed (V : unitaryGroup (α × (Fin k → ZMod d)) ℂ)
  | parallelOracle (wires : Finset (Fin k))

/-- A $U$-independent quantum oracle circuit: an ordered list of layers executed left-to-right. -/
abbrev QuditOracleCircuit (α : Type*) [Fintype α] [DecidableEq α] (d k : ℕ) [NeZero d] :=
  List (QuditOracleLayer α d k)

/-- Number of oracle calls to `U` made by a single layer. -/
def layerQueries {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d] :
    QuditOracleLayer α d k → ℕ
  | .fixed _ => 0
  | .parallelOracle wires => wires.card

/-- Parallel oracle depth of a single layer (`1` for a nonempty oracle layer, `0` otherwise). -/
def layerOracleDepth {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d] :
    QuditOracleLayer α d k → ℕ
  | .fixed _ => 0
  | .parallelOracle wires => if wires.Nonempty then 1 else 0

/-- Matrix semantics of a single layer when instantiated with oracle `U`. -/
def evalLayer {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (L : QuditOracleLayer α d k) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (α × (Fin k → ZMod d)) (α × (Fin k → ZMod d)) ℂ :=
  match L with
  | .fixed V => (V : Matrix (α × (Fin k → ZMod d)) (α × (Fin k → ZMod d)) ℂ)
  | .parallelOracle wires => (1 : Matrix α α ℂ) ⊗ₖ parallelWireOp wires U

@[simp]
theorem layerQueries_fixed {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (V : unitaryGroup (α × (Fin k → ZMod d)) ℂ) :
    layerQueries (.fixed V : QuditOracleLayer α d k) = 0 := by
  rfl

@[simp]
theorem layerQueries_parallelOracle {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (wires : Finset (Fin k)) :
    layerQueries (.parallelOracle wires : QuditOracleLayer α d k) = wires.card := by
  rfl

@[simp]
theorem layerOracleDepth_fixed {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (V : unitaryGroup (α × (Fin k → ZMod d)) ℂ) :
    layerOracleDepth (.fixed V : QuditOracleLayer α d k) = 0 := by
  rfl

@[simp]
theorem layerOracleDepth_parallelOracle {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ}
    [NeZero d] (wires : Finset (Fin k)) :
    layerOracleDepth (.parallelOracle wires : QuditOracleLayer α d k) =
      if wires.Nonempty then 1 else 0 := by
  rfl

@[simp]
theorem evalLayer_fixed {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (V : unitaryGroup (α × (Fin k → ZMod d)) ℂ) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalLayer (.fixed V : QuditOracleLayer α d k) U =
      (V : Matrix (α × (Fin k → ZMod d)) (α × (Fin k → ZMod d)) ℂ) := by
  rfl

@[simp]
theorem evalLayer_parallelOracle {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (wires : Finset (Fin k)) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalLayer (.parallelOracle wires : QuditOracleLayer α d k) U =
      (1 : Matrix α α ℂ) ⊗ₖ parallelWireOp wires U := by
  rfl

/-- Total number of oracle calls to `U` in a circuit. -/
def queryCount {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (C : QuditOracleCircuit α d k) : ℕ :=
  (C.map layerQueries).sum

/-- Parallel oracle depth of a circuit (number of oracle time steps). -/
def oracleDepth {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (C : QuditOracleCircuit α d k) : ℕ :=
  (C.map layerOracleDepth).sum

/-- Unitary matrix implemented by executing the layers of `C` left-to-right on oracle `U`. -/
def evalCircuit {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d] :
    QuditOracleCircuit α d k → Matrix (ZMod d) (ZMod d) ℂ →
      Matrix (α × (Fin k → ZMod d)) (α × (Fin k → ZMod d)) ℂ
  | [], _ => 1
  | L :: rest, U => evalCircuit rest U * evalLayer L U

@[simp]
theorem evalCircuit_nil {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalCircuit ([] : QuditOracleCircuit α d k) U = 1 := by
  rfl

@[simp]
theorem evalCircuit_cons {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (L : QuditOracleLayer α d k) (rest : QuditOracleCircuit α d k)
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalCircuit (L :: rest) U = evalCircuit rest U * evalLayer L U := by
  rfl

theorem evalCircuit_singleton {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (L : QuditOracleLayer α d k) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalCircuit [L] U = evalLayer L U := by
  simp

theorem evalCircuit_append {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (C₁ C₂ : QuditOracleCircuit α d k) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalCircuit (C₁ ++ C₂) U = evalCircuit C₂ U * evalCircuit C₁ U := by
  induction C₁ with
  | nil => simp
  | cons L rest ih =>
    simp only [List.cons_append, evalCircuit_cons, ih, Matrix.mul_assoc]

theorem evalCircuit_replicate_flatten {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (n : ℕ) (C : QuditOracleCircuit α d k) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalCircuit (List.replicate n C).flatten U = (evalCircuit C U) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, evalCircuit_append, ih, pow_succ]

@[simp]
theorem queryCount_nil {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d] :
    queryCount ([] : QuditOracleCircuit α d k) = 0 := by
  rfl

@[simp]
theorem queryCount_cons {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (L : QuditOracleLayer α d k) (rest : QuditOracleCircuit α d k) :
    queryCount (L :: rest) = layerQueries L + queryCount rest := by
  rfl

theorem queryCount_append {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (C₁ C₂ : QuditOracleCircuit α d k) :
    queryCount (C₁ ++ C₂) = queryCount C₁ + queryCount C₂ := by
  simp [queryCount]

theorem queryCount_replicate_flatten {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (n : ℕ) (C : QuditOracleCircuit α d k) :
    queryCount (List.replicate n C).flatten = n * queryCount C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, queryCount_append, ih]
    ring

@[simp]
theorem oracleDepth_nil {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d] :
    oracleDepth ([] : QuditOracleCircuit α d k) = 0 := by
  rfl

@[simp]
theorem oracleDepth_cons {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (L : QuditOracleLayer α d k) (rest : QuditOracleCircuit α d k) :
    oracleDepth (L :: rest) = layerOracleDepth L + oracleDepth rest := by
  rfl

theorem oracleDepth_append {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (C₁ C₂ : QuditOracleCircuit α d k) :
    oracleDepth (C₁ ++ C₂) = oracleDepth C₁ + oracleDepth C₂ := by
  simp [oracleDepth]

theorem oracleDepth_replicate_flatten {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ}
    [NeZero d] (n : ℕ) (C : QuditOracleCircuit α d k) :
    oracleDepth (List.replicate n C).flatten = n * oracleDepth C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, oracleDepth_append, ih]
    ring

theorem evalLayer_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (L : QuditOracleLayer α d k) {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    evalLayer L U ∈ unitaryGroup (α × (Fin k → ZMod d)) ℂ := by
  cases L with
  | fixed V => exact V.2
  | parallelOracle wires =>
    exact kronecker_mem_unitaryGroup (one_mem _) (parallelWireOp_mem_unitaryGroup wires hU)

theorem evalCircuit_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] {d k : ℕ} [NeZero d]
    (C : QuditOracleCircuit α d k) {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    evalCircuit C U ∈ unitaryGroup (α × (Fin k → ZMod d)) ℂ := by
  induction C with
  | nil => exact one_mem _
  | cons L rest ih => exact mul_mem ih (evalLayer_mem_unitaryGroup L hU)

end OracleCircuitModel

/-! ### QURA registers, wire-0 lifting, and embedding intertwining laws -/

section QuraRegisters

/-- Control ancilla register `Bool × (ZMod d × ZMod d)` of the duality-based amplifier. -/
abbrev QuraCtrlAnc (d : ℕ) := Bool × (ZMod d × ZMod d)

/-- Full ancilla register of QURA: control ancilla `(Bool × ZMod d × ZMod d)` together with the
`d - 2` ancilla qudits of Miyazaki's complex conjugation subcircuit (`main.tex:603`).
Its dimension for `d ≥ 2` is `2 * d^d` (`O(d log d)` ancilla qubits). -/
abbrev QuraAncilla (d : ℕ) := QuraCtrlAnc d × (Fin (d - 2) → ZMod d)

/-- Initial ancilla computational basis state `|0⟩_2 ⊗ |0⟩_d ⊗ |0⟩_d ⊗ |0⟩_d^{⊗(d-2)}`. -/
def quraInitAnc (d : ℕ) : QuraAncilla d → ℂ :=
  fun a ↦ if a = ((false, (0, 0)), 0) then 1 else 0

@[simp]
theorem quraInitAnc_apply (d : ℕ) (a : QuraAncilla d) :
    quraInitAnc d a = if a = ((false, (0, 0)), 0) then 1 else 0 := by
  rfl

/-- Canonical register split `QuraCtrlAnc d × (Fin (d - 1) → ZMod d) ≃ QuraAncilla d × ZMod d`
separating all `2 * d^d` ancilla degrees of freedom from the input/output data qudit on wire `0`. -/
def quraSplitEquiv (d : ℕ) [NeZero d] :
    (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ≃ (QuraAncilla d × ZMod d) :=
  if hd : 2 ≤ d then
    { toFun := fun ⟨a, f⟩ ↦
        ((a, fun i : Fin (d - 2) ↦ f ⟨i.1 + 1, by omega⟩), f ⟨0, by omega⟩)
      invFun := fun ⟨⟨a, g⟩, j⟩ ↦
        (a, fun r : Fin (d - 1) ↦ if h : r.1 = 0 then j else g ⟨r.1 - 1, by omega⟩)
      left_inv := fun ⟨a, f⟩ ↦ by
        ext
        · rfl
        · rfl
        · rfl
        · rename_i r
          by_cases h : r.1 = 0
          · simp only [h, ↓reduceDIte]
            exact congr_arg f (Fin.ext h.symm)
          · simp only [h, ↓reduceDIte]
            exact congr_arg f (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨a, g⟩, j⟩ ↦ by
        ext
        · rfl
        · rfl
        · rfl
        · rename_i i
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          exact congr_arg g (Fin.ext (by simp))
        · simp }
  else
    have hd1 : d = 1 := by
      have hpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      omega
    { toFun := fun ⟨a, _⟩ ↦ ((a, fun i ↦ absurd i.isLt (by omega)), 0)
      invFun := fun ⟨⟨a, _⟩, _⟩ ↦ (a, fun r ↦ absurd r.isLt (by omega))
      left_inv := fun ⟨a, f⟩ ↦ by
        ext
        · rfl
        · rfl
        · rfl
        · rename_i r; exact absurd r.isLt (by omega)
      right_inv := fun ⟨⟨a, g⟩, j⟩ ↦ by
        have hsub : Subsingleton (ZMod d) := hd1 ▸ inferInstance
        ext
        · rfl
        · rfl
        · rfl
        · rename_i i; exact absurd i.isLt (by omega)
        · exact Subsingleton.elim _ _ }

/-- **Remark 1 ancilla space dimension (`main.tex:597, 603`)**: `|QuraAncilla d| = 2 * d^d` for all
`d ≥ 2`, corresponding to `⌈log₂(2 d^d)⌉ = O(d log d)` ancilla qubits. -/
theorem rem_qura_ancilla_card {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    Fintype.card (QuraAncilla d) = 2 * d ^ d := by
  simp only [QuraAncilla, QuraCtrlAnc, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexp : d * d * d ^ (d - 2) = d ^ d := by
    calc
      d * d * d ^ (d - 2) = d ^ 2 * d ^ (d - 2) := by ring
      _ = d ^ (2 + (d - 2)) := (pow_add d 2 (d - 2)).symm
      _ = d ^ d := by congr 1; omega
  calc
    2 * (d * d) * d ^ (d - 2) = 2 * (d * d * d ^ (d - 2)) := by ring
    _ = 2 * d ^ d := by rw [hexp]

/-- Lift an amplifier-space operator `M` on `Bool × ((ZMod d × ZMod d) × ZMod d)` to act on
`QuraCtrlAnc d` and wire `0` of `Fin k → ZMod d`, leaving wires `1, ..., k - 1` untouched. -/
def liftAmpToWire0 {d k : ℕ} (hk : 0 < k)
    (M : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ) :
    Matrix (QuraCtrlAnc d × (Fin k → ZMod d)) (QuraCtrlAnc d × (Fin k → ZMod d)) ℂ :=
  fun ⟨a, f⟩ ⟨b, g⟩ ↦
    if ∀ r : Fin k, r ≠ ⟨0, hk⟩ → f r = g r then
      M (a.1, (a.2, f ⟨0, hk⟩)) (b.1, (b.2, g ⟨0, hk⟩))
    else 0

theorem liftAmpToWire0_apply {d k : ℕ} (hk : 0 < k)
    (M : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ)
    (a b : QuraCtrlAnc d) (f g : Fin k → ZMod d) :
    liftAmpToWire0 hk M (a, f) (b, g) =
      if ∀ r : Fin k, r ≠ ⟨0, hk⟩ → f r = g r then
        M (a.1, (a.2, f ⟨0, hk⟩)) (b.1, (b.2, g ⟨0, hk⟩))
      else 0 := by
  rfl

theorem liftAmpToWire0_one {d k : ℕ} (hk : 0 < k) :
    liftAmpToWire0 hk (1 : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ) = 1 := by
  ext ⟨a, f⟩ ⟨b, g⟩
  rw [liftAmpToWire0_apply, Matrix.one_apply]
  by_cases hfg : ∀ r : Fin k, r ≠ ⟨0, hk⟩ → f r = g r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfg h), Matrix.one_apply]
    by_cases heq : (a, f) = (b, g)
    · cases heq; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      have hne : (a.1, (a.2, f ⟨0, hk⟩)) ≠ (b.1, (b.2, g ⟨0, hk⟩)) := by
        intro hEq
        simp only [Prod.mk.injEq] at hEq
        apply heq
        refine Prod.ext (Prod.ext hEq.1 hEq.2.1) (funext fun r ↦ ?_)
        by_cases hr : r = ⟨0, hk⟩
        · subst hr; exact hEq.2.2
        · exact hfg r hr
      simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfg)]
    have hne : (a, f) ≠ (b, g) := fun h ↦ hfg fun r _ ↦ congr_fun (congr_arg Prod.snd h) r
    simp [hne]

theorem liftAmpToWire0_conjTranspose {d k : ℕ} (hk : 0 < k)
    (M : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ) :
    (liftAmpToWire0 hk M)ᴴ = liftAmpToWire0 hk Mᴴ := by
  ext ⟨a, f⟩ ⟨b, g⟩
  rw [Matrix.conjTranspose_apply, liftAmpToWire0_apply, liftAmpToWire0_apply]
  by_cases hfg : ∀ r : Fin k, r ≠ ⟨0, hk⟩ → f r = g r
  · have hgf : ∀ r : Fin k, r ≠ ⟨0, hk⟩ → g r = f r := fun r hr ↦ (hfg r hr).symm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgf h), ite_eq_left_iff.mpr (fun h ↦ absurd hfg h)]
    rfl
  · have hgf : ¬ (∀ r : Fin k, r ≠ ⟨0, hk⟩ → g r = f r) := fun h ↦
      hfg fun r hr ↦ (h r hr).symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgf), ite_eq_right_iff.mpr (fun h ↦ absurd h hfg),
      star_zero]

theorem liftAmpToWire0_mul {d k : ℕ} [NeZero d] (hk : 0 < k)
    (M₁ M₂ : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ) :
    liftAmpToWire0 hk (M₁ * M₂) = liftAmpToWire0 hk M₁ * liftAmpToWire0 hk M₂ := by
  let r0 : Fin k := ⟨0, hk⟩
  ext ⟨a, f⟩ ⟨c, h⟩
  rw [liftAmpToWire0_apply]
  by_cases hfh : ∀ r : Fin k, r ≠ r0 → f r = h r
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hfh h')]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    let upd : ZMod d → (Fin k → ZMod d) := Function.update f r0
    have hupd_inj : Function.Injective upd := fun x₁ x₂ hEq ↦ by
      have h0 := congr_fun hEq r0
      simpa [upd] using h0
    have hsum_g : ∀ b : QuraCtrlAnc d,
        ∑ g : Fin k → ZMod d,
          liftAmpToWire0 hk M₁ (a, f) (b, g) * liftAmpToWire0 hk M₂ (b, g) (c, h) =
        ∑ x : ZMod d,
          M₁ (a.1, (a.2, f r0)) (b.1, (b.2, x)) * M₂ (b.1, (b.2, x)) (c.1, (c.2, h r0)) := by
      intro b
      let S : Finset (Fin k → ZMod d) := Finset.univ.image upd
      have hzero : ∀ g ∈ Finset.univ, g ∉ S →
          liftAmpToWire0 hk M₁ (a, f) (b, g) * liftAmpToWire0 hk M₂ (b, g) (c, h) = 0 := by
        intro g _ hg
        have hnot : ¬ (∀ r : Fin k, r ≠ r0 → f r = g r) := by
          intro hfg
          apply hg
          refine Finset.mem_image.mpr ⟨g r0, Finset.mem_univ _, funext fun r ↦ ?_⟩
          by_cases hr : r = r0
          · subst hr; simp [upd]
          · simp [upd, hr, hfg r hr]
        rw [liftAmpToWire0_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnot), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
      rw [Finset.sum_image (fun x₁ _ x₂ _ hEq ↦ hupd_inj hEq)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hfg : ∀ r : Fin k, r ≠ r0 → f r = upd x r := fun r hr ↦ by simp [upd, hr]
      have hgh : ∀ r : Fin k, r ≠ r0 → upd x r = h r := fun r hr ↦ by
        rw [← hfg r hr]; exact hfh r hr
      have hu : upd x r0 = x := Function.update_self r0 x f
      rw [liftAmpToWire0_apply, liftAmpToWire0_apply,
        ite_eq_left_iff.mpr (fun h' ↦ absurd hfg h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd hgh h')]
      change M₁ (a.1, (a.2, f r0)) (b.1, (b.2, upd x r0)) *
          M₂ (b.1, (b.2, upd x r0)) (c.1, (c.2, h r0)) = _
      rw [hu]
    simp_rw [hsum_g]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hfh), Matrix.mul_apply, Fintype.sum_prod_type]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun g _ ↦ ?_
    by_cases hfg : ∀ r : Fin k, r ≠ r0 → f r = g r
    · have hgh : ¬ (∀ r : Fin k, r ≠ r0 → g r = h r) := fun h' ↦
        hfh fun r hr ↦ (hfg r hr).trans (h' r hr)
      rw [liftAmpToWire0_apply, liftAmpToWire0_apply,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hgh), mul_zero]
    · rw [liftAmpToWire0_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hfg), zero_mul]

theorem liftAmpToWire0_mem_unitaryGroup {d k : ℕ} [NeZero d] (hk : 0 < k)
    {M : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ}
    (hM : M ∈ unitaryGroup (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ) :
    liftAmpToWire0 hk M ∈ unitaryGroup (QuraCtrlAnc d × (Fin k → ZMod d)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, liftAmpToWire0_conjTranspose,
    ← liftAmpToWire0_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hM,
    liftAmpToWire0_one]

/-- Isometric embedding `embedAmp d` mapping the single-qudit amplifier space
`Bool × ((ZMod d × ZMod d) × ZMod d)` into `QuraCtrlAnc d × (Fin (d - 1) → ZMod d)` by setting
Miyazaki's `d - 2` ancilla wires to `|0⟩`. -/
def embedAmp (d : ℕ) :
    Matrix (QuraCtrlAnc d × (Fin (d - 1) → ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ :=
  fun ⟨a, f⟩ ⟨b, ⟨p, j⟩⟩ ↦ if a = (b, p) then embedFirstQudit d f j else 0

theorem embedAmp_apply {d : ℕ} (a : QuraCtrlAnc d) (f : Fin (d - 1) → ZMod d)
    (b : Bool) (p : ZMod d × ZMod d) (j : ZMod d) :
    embedAmp d (a, f) (b, (p, j)) = if a = (b, p) then embedFirstQudit d f j else 0 := by
  rfl

/-- `liftAmpToWire0 hk M` intertwines `embedAmp d` with `M`. -/
theorem liftAmpToWire0_mul_embedAmp {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (M : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d))
      (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ) :
    liftAmpToWire0 (d := d) (k := d - 1) (by omega) M * embedAmp d = embedAmp d * M := by
  have hk : 0 < d - 1 := by omega
  let r0 : Fin (d - 1) := ⟨0, hk⟩
  ext ⟨a, f⟩ ⟨c, ⟨q, j⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hlhs :
      ∑ b : QuraCtrlAnc d, ∑ g : Fin (d - 1) → ZMod d,
          liftAmpToWire0 hk M (a, f) (b, g) * embedAmp d (b, g) (c, (q, j)) =
        liftAmpToWire0 hk M (a, f) ((c, q), initAncWire j) := by
    rw [Finset.sum_eq_single (c, q)]
    · rw [Finset.sum_eq_single (initAncWire (d := d) j)]
      · simp [embedAmp_apply, embedFirstQudit_apply]
      · intro g _ hg
        simp [embedAmp_apply, embedFirstQudit_apply, hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      simp [embedAmp_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, liftAmpToWire0_apply]
  have hr0_val : initAncWire (d := d) j r0 = j := by simp [r0]
  have hcond :
      (∀ r : Fin (d - 1), r ≠ r0 → f r = initAncWire (d := d) j r) ↔
        (∀ r : Fin (d - 1), r ≠ r0 → f r = 0) := by
    refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
    have hval : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
    simp [hval]
  by_cases hanc : ∀ r : Fin (d - 1), r ≠ r0 → f r = 0
  · have hanc' : ∀ r : Fin (d - 1), r ≠ r0 → f r = initAncWire (d := d) j r := hcond.mpr hanc
    have hf_eq : f = initAncWire (d := d) (f r0) := by
      ext r
      by_cases hr : r = r0
      · subst hr; simp [r0]
      · have hval : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
        simp [hval, hanc r hr]
    change (if ∀ r : Fin (d - 1), r ≠ r0 → f r = initAncWire j r then
        M (a.1, (a.2, f r0)) (c, (q, initAncWire j r0)) else 0) = _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hanc' h), hr0_val]
    symm
    rw [Finset.sum_eq_single (a.1, (a.2, f r0))]
    · rw [embedAmp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Prod.eta a).symm h),
        embedFirstQudit_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hf_eq h), one_mul]
    · intro x _ hx
      rcases x with ⟨b₁, ⟨p₁, x₁⟩⟩
      by_cases hab : a = (b₁, p₁)
      · have hx1 : x₁ ≠ f r0 := fun hEq ↦ hx (by
          rcases a with ⟨a₁, a₂⟩
          simp only [Prod.mk.injEq] at hab
          simp [hab.1, hab.2, hEq])
        have hne : f ≠ initAncWire (d := d) x₁ := fun hEq ↦ hx1 (by
          have h0 := congr_fun hEq r0
          simp [r0] at h0
          exact h0.symm)
        simp [embedAmp_apply, hab, embedFirstQudit_apply, hne]
      · simp [embedAmp_apply, hab]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hanc' : ¬ (∀ r : Fin (d - 1), r ≠ r0 → f r = initAncWire (d := d) j r) :=
      fun h ↦ hanc (hcond.mp h)
    change (if ∀ r : Fin (d - 1), r ≠ r0 → f r = initAncWire j r then
        M (a.1, (a.2, f r0)) (c, (q, initAncWire j r0)) else 0) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hanc')]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases x with ⟨b₁, ⟨p₁, x₁⟩⟩
    push Not at hanc
    obtain ⟨r₁, hr₁_ne, hr₁_nz⟩ := hanc
    have hne : f ≠ initAncWire (d := d) x₁ := fun hEq ↦ by
      have h1 := congr_fun hEq r₁
      have hval : r₁.1 ≠ 0 := fun h0 ↦ hr₁_ne (Fin.ext h0)
      simp only [initAncWire_apply, hval, ↓reduceIte] at h1
      exact hr₁_nz h1
    simp [embedAmp_apply, embedFirstQudit_apply, hne]

/-- An operator `1 ⊗ A` acting on the `d - 1` qudit wires intertwines `embedAmp d` with
`1_Bool ⊗ (1_{d^2} ⊗ B)` whenever `A * embedFirstQudit d = c • (embedFirstQudit d * B)`. -/
theorem kronecker_one_mul_embedAmp {d : ℕ} [NeZero d]
    {A : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ}
    {B : Matrix (ZMod d) (ZMod d) ℂ} {c : ℂ}
    (hAB : A * embedFirstQudit d = c • (embedFirstQudit d * B)) :
    ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ A) * embedAmp d =
      c • (embedAmp d *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ B))) := by
  ext ⟨a, f⟩ ⟨b, ⟨p, j⟩⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, embedAmp_apply]
    by_cases hab : a = (b, p)
    · subst hab
      simp only [↓reduceIte]
      have hfj := congr_fun (congr_fun hAB f) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hfj
      rw [hfj, smul_eq_mul]
      congr 1
      symm
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [embedAmp_apply]
        · intro q _ hq
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [embedAmp_apply, hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hab, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      symm
      rw [smul_eq_mul]
      refine mul_eq_zero_of_right c (Finset.sum_eq_zero fun ⟨b', ⟨p', k⟩⟩ _ ↦ ?_)
      by_cases h1 : a = (b', p')
      · have hne : ¬ (b' = b ∧ p' = p) := fun ⟨hb, hp⟩ ↦ hab (by rw [h1, hb, hp])
        by_cases hb : b' = b
        · subst hb
          have hp : p' ≠ p := fun hp ↦ hne ⟨rfl, hp⟩
          simp [hp]
        · simp [hb]
      · simp [embedAmp_apply, h1]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hne : a ≠ a' := Ne.symm ha'
    simp [Matrix.kroneckerMap_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `embedAmp d * (|0⟩_Bool ⊗ |0⟩_{d^2} ⊗ 𝟙_d)` matches `ketTensorId (quraInitAnc d)` via
`quraSplitEquiv d`. -/
theorem embedAmp_mul_init_eq_quraInitAnc {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (embedAmp d *
        (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
          ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))).submatrix
      (quraSplitEquiv d).symm id =
      ketTensorId (ι := ZMod d) (quraInitAnc d) := by
  have hk : 0 < d - 1 := by omega
  ext ⟨⟨⟨b, p⟩, g⟩, i⟩ j
  simp only [Matrix.submatrix_apply, id_eq, ketTensorId_apply, quraInitAnc_apply]
  have hsymm :
      (quraSplitEquiv d).symm (((b, p), g), i) =
        ((b, p), fun r : Fin (d - 1) ↦ if h : r.1 = 0 then i else g ⟨r.1 - 1, by omega⟩) := by
    simp [quraSplitEquiv, hd]
  rw [hsymm, Matrix.mul_apply]
  set f : Fin (d - 1) → ZMod d :=
    fun r : Fin (d - 1) ↦ if h : r.1 = 0 then i else g ⟨r.1 - 1, by omega⟩
  rw [Finset.sum_eq_single (false, ((0, 0), j))]
  · have hket :
        (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
          ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) (false, ((0, 0), j)) j = 1 := by
      simp [Matrix.mul_apply]
    rw [hket, mul_one, embedAmp_apply, embedFirstQudit_apply]
    have hfg_iff : f = initAncWire (d := d) j ↔ g = 0 ∧ i = j := by
      constructor
      · intro hf
        constructor
        · ext s
          have hs := congr_fun hf ⟨s.1 + 1, by omega⟩
          simp only [f, initAncWire_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, ↓reduceIte] at hs
          simpa [Nat.add_sub_cancel] using hs
        · have h0 := congr_fun hf ⟨0, hk⟩
          simpa [f] using h0
      · rintro ⟨rfl, rfl⟩
        ext r
        by_cases hr : r.1 = 0
        · simp [f, hr]
        · simp [f, hr]
    by_cases h1 : (b, p) = (false, (0, 0))
    · by_cases h2 : g = 0 ∧ i = j
      · rcases h2 with ⟨hg, hi⟩
        have hf : f = initAncWire (d := d) j := hfg_iff.mpr ⟨hg, hi⟩
        simp [h1, hg, hi, hf]
      · have hnf : f ≠ initAncWire (d := d) j := fun hf ↦ h2 (hfg_iff.mp hf)
        by_cases hg : g = 0
        · have hi : i ≠ j := fun hi ↦ h2 ⟨hg, hi⟩
          simp [h1, hg, hi, hnf]
        · simp [h1, hg, hnf]
    · simp [h1]
  · intro ⟨b', ⟨p', k⟩⟩ _ hne
    have h0 :
        (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
          ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) (b', (p', k)) j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨q', k'⟩ _ ↦ ?_
      by_cases hb : b' = false
      · subst hb
        by_cases hq : (p', k) = (q', k')
        · cases hq
          by_cases hp : p' = (0, 0)
          · subst hp
            have hkj : k ≠ j := fun hkj ↦ hne (by simp [hkj])
            simp [ketTensorId_apply, hkj]
          · have hp0 : p' ≠ 0 := hp
            simp [ketTensorId_apply, zeroVec_apply, hp0]
        · simp [ketTensorId_apply, hq]
      · simp [ketTensorId_apply, ketBool_apply, hb]
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end QuraRegisters

end Papers.arxiv_2403_04704
