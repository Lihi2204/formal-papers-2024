module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.ElementaryGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniformly Controlled Rotation Multiplexers

Explicit `0`-ancilla elementary-gate synthesis of uniformly controlled `R_z` and `R_y`
rotation multiplexers (`multiplexedRzCircuit`, `multiplexedRyCircuit`) using `2^k`
single-qubit gates and `2^(k+1) - 2` CNOTs on `k` control wires.
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex
open scoped Real

/-! ### Uniformly controlled (multiplexed) `R_z` and `R_y` circuits (`0` ancillas) -/

private theorem eval_placeCnot_eq_placeNot_or_id {N : ℕ} (c t : Fin N) (h : c ≠ t)
    (u : Fin N → Bool) :
    (placeCnot c t h).eval (ket u) =
      if u c then (placeOne Gate.not t).eval (ket u) else ket u := by
  rw [eval_placeCnot_ket]
  cases u c
  · simp [Function.update_eq_self]
  · simp [eval_placeNot_ket]

private theorem eval_placeCnot_placeOne_ket {N : ℕ} (c t : Fin N) (h : c ≠ t)
    (G : Gate 1) (u : Fin N → Bool) :
    (placeCnot c t h).eval ((placeOne G t).eval (ket u)) =
      (placeOne (if u c then Gate.not * G else G) t).eval (ket u) := by
  rw [eval_placeOne_ket, map_add, map_smul, map_smul, eval_placeCnot_eq_placeNot_or_id,
    eval_placeCnot_eq_placeNot_or_id, Function.update_of_ne h, Function.update_of_ne h]
  cases u c
  · simp [eval_placeOne_ket]
  · simp only [↓reduceIte, ← map_smul, ← map_add, ← eval_placeOne_ket, ← eval_placeOne_mul]

/-- Uniformly controlled `R_z` gate on `k` distinct control wires `ctrls` targeting `t`
(not in `ctrls`), applying `rotZ (θ (x ∘ ctrls))` to wire `t` using `2 ^ k` single-qubit gates,
`2 ^ (k + 1) - 2` CNOTs, and `0` ancillas. -/
noncomputable def multiplexedRzCircuit {N : ℕ} :
    ∀ {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N),
      (∀ i, ctrls i ≠ t) → ((Fin k → Bool) → ℝ) → Circuit N
  | 0, _, t, _, θ => [placeOne (rotZ (θ Fin.elim0)) t]
  | k + 1, ctrls, t, ht, θ =>
      let c0 : Fin N := ctrls 0
      let rest : Fin k ↪ Fin N :=
        ⟨fun i ↦ ctrls i.succ, fun _ _ h ↦ Fin.succ_injective _ (ctrls.injective h)⟩
      let hrest : ∀ i, rest i ≠ t := fun i ↦ ht i.succ
      let θplus : (Fin k → Bool) → ℝ :=
        fun u ↦ (θ (Fin.cons false u) + θ (Fin.cons true u)) / 2
      let θminus : (Fin k → Bool) → ℝ :=
        fun u ↦ (θ (Fin.cons false u) - θ (Fin.cons true u)) / 2
      multiplexedRzCircuit rest t hrest θplus ++
        [placeCnot c0 t (ht 0)] ++
        multiplexedRzCircuit rest t hrest θminus ++
        [placeCnot c0 t (ht 0)]

theorem isOver_elementary_multiplexedRz {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) :
    (multiplexedRzCircuit ctrls t ht θ).IsOver elementaryGateSet := by
  induction k with
  | zero =>
    intro g hg
    simp only [multiplexedRzCircuit, List.mem_singleton] at hg
    subst hg
    exact placeOne_mem_elementary _ _
  | succ k ih =>
    unfold multiplexedRzCircuit
    refine isOver_append (isOver_append (isOver_append (ih _ _ _) ?_) (ih _ _ _)) ?_ <;>
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact placeCnot_mem_elementary _ _ _

theorem oneQubitCount_multiplexedRz {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) :
    oneQubitCount (multiplexedRzCircuit ctrls t ht θ) = 2 ^ k := by
  induction k with
  | zero => simp [multiplexedRzCircuit]
  | succ k ih =>
    unfold multiplexedRzCircuit
    simp only [oneQubitCount_append, oneQubitCount_placeCnot, add_zero, ih, pow_succ]
    omega

theorem cnotCount_multiplexedRz {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) :
    cnotCount (multiplexedRzCircuit ctrls t ht θ) = 2 ^ (k + 1) - 2 := by
  induction k with
  | zero => simp [multiplexedRzCircuit]
  | succ k ih =>
    unfold multiplexedRzCircuit
    simp only [cnotCount_append, cnotCount_placeCnot, ih]
    have hge : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [pow_succ (2 : ℕ) (k + 1)]
    omega

theorem eval_multiplexedRz_ket {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) (x : Fin N → Bool) :
    Circuit.eval (multiplexedRzCircuit ctrls t ht θ) (ket x) =
      (placeOne (rotZ (θ (x ∘ ctrls))) t).eval (ket x) := by
  induction k generalizing x with
  | zero =>
    simp only [multiplexedRzCircuit, Circuit.eval_cons, Circuit.eval_nil]
    have hf : Fin.elim0 = x ∘ ctrls := funext fun i ↦ Fin.elim0 i
    rw [hf]
  | succ k ih =>
    unfold multiplexedRzCircuit
    simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    set c0 : Fin N := ctrls 0
    set rest : Fin k ↪ Fin N :=
      ⟨fun i ↦ ctrls i.succ, fun i j h ↦ Fin.succ_injective _ (ctrls.injective h)⟩
    have hxc0 :
        ∀ (φ : ℝ) (u : Fin N → Bool),
          (placeCnot c0 t (ht 0)).eval ((placeOne (rotZ φ) t).eval
            ((placeCnot c0 t (ht 0)).eval (ket u))) =
          (placeOne (if u c0 then rotZ (-φ) else rotZ φ) t).eval (ket u) := by
      intro φ u
      rw [eval_placeCnot_eq_placeNot_or_id]
      cases huc : u c0
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_placeCnot_placeOne_ket, huc]
      · simp only [↓reduceIte, ← eval_placeOne_mul, eval_placeCnot_placeOne_ket, huc, ← mul_assoc,
          not_mul_rotZ_mul_not]
    rw [ih, eval_placeRotZ_ket, map_smul, map_smul, map_smul]
    have hstep1 :
        (placeCnot c0 t (ht 0)).eval
          (Circuit.eval (multiplexedRzCircuit rest t (fun i ↦ ht i.succ)
            (fun u ↦ (θ (Fin.cons false u) - θ (Fin.cons true u)) / 2))
            ((placeCnot c0 t (ht 0)).eval (ket x))) =
        (placeOne (if x c0 then
            rotZ (-((θ (Fin.cons false (x ∘ rest)) - θ (Fin.cons true (x ∘ rest))) / 2))
          else rotZ ((θ (Fin.cons false (x ∘ rest)) - θ (Fin.cons true (x ∘ rest))) / 2)) t).eval
          (ket x) := by
      have hupd : (Function.update x t (x t ^^ x c0)) ∘ rest = x ∘ rest := by
        funext i; exact Function.update_of_ne (ht i.succ) _ x
      rw [eval_placeCnot_ket, ih, hupd, ← eval_placeCnot_ket c0 t (ht 0) x, hxc0]
    rw [hstep1, ← map_smul, ← eval_placeRotZ_ket, ← eval_placeOne_mul,
      show x ∘ ctrls = Fin.cons (x c0) (x ∘ rest) by
        funext i; refine Fin.cases rfl (fun j ↦ rfl) i]
    cases hx0 : x c0
    · simp only [Bool.false_eq_true, ↓reduceIte, rotZ_mul_rotZ]
      have harg : (θ (Fin.cons false (x ∘ rest)) - θ (Fin.cons true (x ∘ rest))) / 2 +
          (θ (Fin.cons false (x ∘ rest)) + θ (Fin.cons true (x ∘ rest))) / 2 =
          θ (Fin.cons false (x ∘ rest)) := by ring
      change (placeOne (rotZ _) t).eval (ket x) = _
      rw [harg]
    · simp only [↓reduceIte, rotZ_mul_rotZ]
      have harg : -((θ (Fin.cons false (x ∘ rest)) - θ (Fin.cons true (x ∘ rest))) / 2) +
          (θ (Fin.cons false (x ∘ rest)) + θ (Fin.cons true (x ∘ rest))) / 2 =
          θ (Fin.cons true (x ∘ rest)) := by ring
      change (placeOne (rotZ _) t).eval (ket x) = _
      rw [harg]

/-- Uniformly controlled `R_y` gate on `k` distinct control wires `ctrls` targeting `t`
(not in `ctrls`), applying `rotY (θ (x ∘ ctrls))` to wire `t` using `2 ^ k` single-qubit gates,
`2 ^ (k + 1) - 2` CNOTs, and `0` ancillas. -/
noncomputable def multiplexedRyCircuit {N : ℕ} :
    ∀ {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N),
      (∀ i, ctrls i ≠ t) → ((Fin k → Bool) → ℝ) → Circuit N
  | 0, _, t, _, θ => [placeOne (rotY (θ Fin.elim0)) t]
  | k + 1, ctrls, t, ht, θ =>
      let c0 : Fin N := ctrls 0
      let rest : Fin k ↪ Fin N :=
        ⟨fun i ↦ ctrls i.succ, fun _ _ h ↦ Fin.succ_injective _ (ctrls.injective h)⟩
      let hrest : ∀ i, rest i ≠ t := fun i ↦ ht i.succ
      let θplus : (Fin k → Bool) → ℝ :=
        fun u ↦ (θ (Fin.cons false u) + θ (Fin.cons true u)) / 2
      let θminus : (Fin k → Bool) → ℝ :=
        fun u ↦ (θ (Fin.cons false u) - θ (Fin.cons true u)) / 2
      multiplexedRyCircuit rest t hrest θplus ++
        [placeCnot c0 t (ht 0)] ++
        multiplexedRyCircuit rest t hrest θminus ++
        [placeCnot c0 t (ht 0)]

theorem isOver_elementary_multiplexedRy {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) :
    (multiplexedRyCircuit ctrls t ht θ).IsOver elementaryGateSet := by
  induction k with
  | zero =>
    intro g hg
    simp only [multiplexedRyCircuit, List.mem_singleton] at hg
    subst hg
    exact placeOne_mem_elementary _ _
  | succ k ih =>
    unfold multiplexedRyCircuit
    refine isOver_append (isOver_append (isOver_append (ih _ _ _) ?_) (ih _ _ _)) ?_ <;>
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact placeCnot_mem_elementary _ _ _

theorem oneQubitCount_multiplexedRy {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) :
    oneQubitCount (multiplexedRyCircuit ctrls t ht θ) = 2 ^ k := by
  induction k with
  | zero => simp [multiplexedRyCircuit]
  | succ k ih =>
    unfold multiplexedRyCircuit
    simp only [oneQubitCount_append, oneQubitCount_placeCnot, add_zero, ih, pow_succ]
    omega

theorem cnotCount_multiplexedRy {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) :
    cnotCount (multiplexedRyCircuit ctrls t ht θ) = 2 ^ (k + 1) - 2 := by
  induction k with
  | zero => simp [multiplexedRyCircuit]
  | succ k ih =>
    unfold multiplexedRyCircuit
    simp only [cnotCount_append, cnotCount_placeCnot, ih]
    have hge : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [pow_succ (2 : ℕ) (k + 1)]
    omega

theorem eval_multiplexedRy_ket {N : ℕ} {k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (θ : (Fin k → Bool) → ℝ) (x : Fin N → Bool) :
    Circuit.eval (multiplexedRyCircuit ctrls t ht θ) (ket x) =
      (placeOne (rotY (θ (x ∘ ctrls))) t).eval (ket x) := by
  induction k generalizing x with
  | zero =>
    simp only [multiplexedRyCircuit, Circuit.eval_cons, Circuit.eval_nil]
    have hf : Fin.elim0 = x ∘ ctrls := funext fun i ↦ Fin.elim0 i
    rw [hf]
  | succ k ih =>
    unfold multiplexedRyCircuit
    simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    set c0 : Fin N := ctrls 0
    set rest : Fin k ↪ Fin N :=
      ⟨fun i ↦ ctrls i.succ, fun i j h ↦ Fin.succ_injective _ (ctrls.injective h)⟩
    have hstep_y (u : Fin N → Bool) (φ : ℝ) :
        (placeCnot c0 t (ht 0)).eval ((placeOne (rotY φ) t).eval
          ((placeCnot c0 t (ht 0)).eval (ket u))) =
        (placeOne (if u c0 then rotY (-φ) else rotY φ) t).eval (ket u) := by
      rw [eval_placeCnot_eq_placeNot_or_id]
      cases huc : u c0
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_placeCnot_placeOne_ket, huc]
      · simp only [↓reduceIte, ← eval_placeOne_mul, eval_placeCnot_placeOne_ket, huc, ← mul_assoc,
          not_mul_rotY_mul_not]
    have hrun (u : Fin N → Bool) (ψ : Qubits N)
        (hψ : ∀ y, y ∘ rest ≠ u ∘ rest → ψ.ofLp y = 0)
        (hψc : ∀ y, y c0 ≠ u c0 → ψ.ofLp y = 0) :
        (placeCnot c0 t (ht 0)).eval
          (Circuit.eval (multiplexedRyCircuit rest t (fun i ↦ ht i.succ)
            (fun v ↦ (θ (Fin.cons false v) - θ (Fin.cons true v)) / 2))
            ((placeCnot c0 t (ht 0)).eval ψ)) =
        (placeOne (if u c0 then
            rotY (-((θ (Fin.cons false (u ∘ rest)) - θ (Fin.cons true (u ∘ rest))) / 2))
          else rotY ((θ (Fin.cons false (u ∘ rest)) - θ (Fin.cons true (u ∘ rest))) / 2)) t).eval
          ψ := by
      rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [map_smul]
      by_cases hy : y ∘ rest = u ∘ rest ∧ y c0 = u c0
      · have hupd : (Function.update y t (y t ^^ y c0)) ∘ rest = u ∘ rest := by
          rw [← hy.1]; funext i; exact Function.update_of_ne (ht i.succ) _ y
        rw [eval_placeCnot_ket, ih, hupd, ← eval_placeCnot_ket c0 t (ht 0) y, hstep_y, hy.2]
      · rw [not_and_or] at hy
        rcases hy with h1 | h2
        · rw [hψ y h1, zero_smul, zero_smul]
        · rw [hψc y h2, zero_smul, zero_smul]
    rw [ih]
    have hsupp1 : ∀ y, y ∘ rest ≠ x ∘ rest →
        ((placeOne (rotY ((θ (Fin.cons false (x ∘ rest)) + θ (Fin.cons true (x ∘ rest))) / 2))
          t).eval (ket x)).ofLp y = 0 := by
      intro y hy
      rw [eval_placeOne_ket, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul,
        Pi.smul_apply, Pi.smul_apply, ket_apply, ket_apply]
      have hne (b : Bool) : y ≠ Function.update x t b := by
        intro h; apply hy; rw [h]; funext i; exact Function.update_of_ne (ht i.succ) _ x
      simp [hne false, hne true]
    have hsupp2 : ∀ y, y c0 ≠ x c0 →
        ((placeOne (rotY ((θ (Fin.cons false (x ∘ rest)) + θ (Fin.cons true (x ∘ rest))) / 2))
          t).eval (ket x)).ofLp y = 0 := by
      intro y hy
      rw [eval_placeOne_ket, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul,
        Pi.smul_apply, Pi.smul_apply, ket_apply, ket_apply]
      have hne (b : Bool) : y ≠ Function.update x t b := by
        intro h; apply hy; rw [h, Function.update_of_ne (ht 0)]
      simp [hne false, hne true]
    rw [hrun x _ hsupp1 hsupp2, ← eval_placeOne_mul,
      show x ∘ ctrls = Fin.cons (x c0) (x ∘ rest) by
        funext i; refine Fin.cases rfl (fun j ↦ rfl) i]
    cases hx0 : x c0
    · simp only [Bool.false_eq_true, ↓reduceIte, rotY_mul_rotY]
      have harg : (θ (Fin.cons false (x ∘ rest)) - θ (Fin.cons true (x ∘ rest))) / 2 +
          (θ (Fin.cons false (x ∘ rest)) + θ (Fin.cons true (x ∘ rest))) / 2 =
          θ (Fin.cons false (x ∘ rest)) := by ring
      change (placeOne (rotY _) t).eval (ket x) = _
      rw [harg]
    · simp only [↓reduceIte, rotY_mul_rotY]
      have harg : -((θ (Fin.cons false (x ∘ rest)) - θ (Fin.cons true (x ∘ rest))) / 2) +
          (θ (Fin.cons false (x ∘ rest)) + θ (Fin.cons true (x ∘ rest))) / 2 =
          θ (Fin.cons true (x ∘ rest)) := by ring
      change (placeOne (rotY _) t).eval (ket x) = _
      rw [harg]

private theorem unitaryEquiv_ket_apply {n : ℕ} (U : Gate n) (x y : Fin n → Bool) :
    (unitaryEquiv U (ket x)).ofLp y = (U : Matrix _ _ ℂ) y x := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp [ket_apply]

private def muxShiftEmb {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) : Fin m ↪ Fin N where
  toFun i := ⟨offset + i.1, by omega⟩
  inj' _ _ hij := Fin.ext (by have hv := congrArg Fin.val hij; dsimp only at hv; omega)

@[simp]
private theorem muxShiftEmb_apply {N m : ℕ} (offset : ℕ) (h : offset + m ≤ N) (i : Fin m) :
    muxShiftEmb offset h i = ⟨offset + i.1, by omega⟩ := rfl

private theorem muxShift_ne_zero {N m : ℕ} (offset : ℕ) (hoff : 0 < offset)
    (h : offset + m ≤ N) : ∀ i : Fin m, muxShiftEmb offset h i ≠ ⟨0, by omega⟩ := fun i heq ↦ by
  have hv := congrArg Fin.val heq; rw [muxShiftEmb_apply] at hv; dsimp only at hv; omega


/-! ### Part 1: Direct `0`-Ancilla Hermitian-Unitary `(1, 1, 0)` Diagonal Block-Encoding -/

/-- Direct `0`-ancilla Hermitian-unitary `(1, 1, 0)` block-encoding of `diag(d_k)` on `1 + (0 + n)`
qubits for any real `d` with `∀ k, |d k| ≤ 1`: `[Z on 0] ++ multiplexedRy (2 arccos d)`.
Uses `2^n + 1` single-qubit gates and `2^(n+1) - 2` CNOTs. -/
noncomputable def directDiagBlockEncCircuit {n : ℕ} (d : (Fin n → Bool) → ℝ) :
    Circuit (1 + (0 + n)) :=
  [placeOne Gate.pauliZ ⟨0, by omega⟩] ++
    multiplexedRyCircuit (muxShiftEmb 1 (by omega)) ⟨0, by omega⟩
      (muxShift_ne_zero 1 (by omega) (by omega)) (fun k ↦ 2 * Real.arccos (d k))

theorem isOver_elementary_directDiagBlockEncCircuit {n : ℕ} (d : (Fin n → Bool) → ℝ) :
    (directDiagBlockEncCircuit d).IsOver elementaryGateSet := by
  unfold directDiagBlockEncCircuit
  refine isOver_append ?_ (isOver_elementary_multiplexedRy _ _ _ _)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _

theorem oneQubitCount_directDiagBlockEncCircuit {n : ℕ} (d : (Fin n → Bool) → ℝ) :
    oneQubitCount (directDiagBlockEncCircuit d) = 2 ^ n + 1 := by
  unfold directDiagBlockEncCircuit
  rw [oneQubitCount_append, oneQubitCount_multiplexedRy]
  simp [Nat.add_comm]

theorem cnotCount_directDiagBlockEncCircuit {n : ℕ} (d : (Fin n → Bool) → ℝ) :
    cnotCount (directDiagBlockEncCircuit d) = 2 ^ (n + 1) - 2 := by
  unfold directDiagBlockEncCircuit
  rw [cnotCount_append, cnotCount_multiplexedRy]
  simp

theorem eval_directDiagBlockEncCircuit_ket {n : ℕ} (d : (Fin n → Bool) → ℝ)
    (hd : ∀ k, |d k| ≤ 1) (x : Fin (1 + (0 + n)) → Bool) :
    let k : Fin n → Bool := (splitBits (splitBits x).2).2
    let s : ℝ := Real.sqrt (1 - (d k) ^ 2)
    Circuit.eval (directDiagBlockEncCircuit d) (ket x) =
      if x ⟨0, by omega⟩ = false then
        (d k : ℂ) • ket (Function.update x ⟨0, by omega⟩ false) +
          (s : ℂ) • ket (Function.update x ⟨0, by omega⟩ true)
      else
        (s : ℂ) • ket (Function.update x ⟨0, by omega⟩ false) +
          (-(d k : ℂ)) • ket (Function.update x ⟨0, by omega⟩ true) := by
  intro k s
  unfold directDiagBlockEncCircuit
  rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, eval_placePauliZ_ket, map_smul,
    eval_multiplexedRy_ket, eval_placeRotY_ket]
  have hcomp : x ∘ muxShiftEmb 1 (by omega) = k := by
    funext i; simp only [Function.comp_apply, k, splitBits_snd, muxShiftEmb_apply]
    congr 1; exact Fin.ext (by simp)
  rw [hcomp, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlo : -1 ≤ d k := (abs_le.mp (hd k)).1
  have hhi : d k ≤ 1 := (abs_le.mp (hd k)).2
  rw [Real.cos_arccos hlo hhi, Real.sin_arccos]
  cases hx0 : x ⟨0, by omega⟩ <;> simp [s, smul_add]

theorem directDiagBlockEncCircuit_inv_eq_self {n : ℕ} (d : (Fin n → Bool) → ℝ)
    (hd : ∀ k, |d k| ≤ 1) :
    (directDiagBlockEncCircuit d).matrix⁻¹ = (directDiagBlockEncCircuit d).matrix := by
  have hsq : (directDiagBlockEncCircuit d).matrix * (directDiagBlockEncCircuit d).matrix = 1 := by
    apply Subtype.ext; ext y x
    have hv := congrArg (fun φ : Qubits (1 + (0 + n)) ↦ φ.ofLp y)
      (by
        rw [unitaryEquiv_mul]
        change Circuit.eval (directDiagBlockEncCircuit d)
          (Circuit.eval (directDiagBlockEncCircuit d) (ket x)) = ket x
        rw [eval_directDiagBlockEncCircuit_ket d hd x]
        set k : Fin n → Bool := (splitBits (splitBits x).2).2
        have hk_upd (b : Bool) :
            (splitBits (splitBits (Function.update x ⟨0, by omega⟩ b)).2).2 = k := by
          funext i; simp only [k, splitBits_snd, Fin.natAdd]
          rw [Function.update_of_ne (fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega)]
        have hsq1 : (d k : ℂ) ^ 2 + (Real.sqrt (1 - (d k) ^ 2) : ℂ) ^ 2 = 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
            Real.sq_sqrt (by nlinarith [abs_le.mp (hd k)])]
          norm_num
        cases hx0 : x ⟨0, by omega⟩
        · have huf : Function.update x ⟨0, by omega⟩ false = x :=
            Function.update_eq_self_iff.mpr hx0.symm
          rw [ite_eq_left rfl, map_add, map_smul, map_smul,
            eval_directDiagBlockEncCircuit_ket d hd, eval_directDiagBlockEncCircuit_ket d hd]
          simp only [Function.update_self, Function.update_idem, hk_upd, ↓reduceIte,
            Bool.true_eq_false, huf]
          ext z; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          linear_combination (ket x).ofLp z * hsq1
        · have hut : Function.update x ⟨0, by omega⟩ true = x :=
            Function.update_eq_self_iff.mpr hx0.symm
          rw [ite_eq_right Bool.false_ne_true.symm, map_add, map_smul, map_smul,
            eval_directDiagBlockEncCircuit_ket d hd, eval_directDiagBlockEncCircuit_ket d hd]
          simp only [Function.update_self, Function.update_idem, hk_upd, ↓reduceIte,
            Bool.true_eq_false, hut]
          ext z; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          linear_combination (ket x).ofLp z * hsq1 :
        unitaryEquiv ((directDiagBlockEncCircuit d).matrix *
          (directDiagBlockEncCircuit d).matrix) (ket x) = ket x)
    rw [unitaryEquiv_ket_apply, ket_apply] at hv
    simpa [Matrix.one_apply] using hv
  exact (eq_inv_of_mul_eq_one_left hsq).symm

theorem isPostSelectedBlockEncoding_directDiagBlockEnc {n : ℕ} (d : (Fin n → Bool) → ℝ)
    (hd : ∀ k, |d k| ≤ 1) :
    IsPostSelectedBlockEncoding 1 0 n 1 0 (Matrix.diagonal fun k ↦ (d k : ℂ))
      (directDiagBlockEncCircuit d).matrix := by
  rw [isPostSelectedBlockEncoding_exact_iff 1 0 n 1 (by norm_num)]
  refine ⟨Matrix.diagonal fun k ↦ (d k : ℂ), fun ψ ↦ ?_, by simp⟩
  ext k
  have hdec : ψ = ∑ j : Fin n → Bool, ψ.ofLp j • ket j := by
    ext z; simp [WithLp.ofLp_sum, ket_apply]
  change (postSelectZero 1 (0 + n)
    (Circuit.eval (directDiagBlockEncCircuit d)
      (tensorState (ketZero 1) (tensorState (ketZero 0) ψ)))).ofLp k = _
  rw [postSelectZero_apply, tensorState_apply]
  have hzero0 : (splitBits k).1 = zeroBits 0 := funext fun i ↦ Fin.elim0 i
  rw [ketZero_eq 0, ket_apply, ite_eq_left hzero0, one_mul]
  conv_lhs => rw [hdec]
  rw [tensorState_sum_right, tensorState_sum_right, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [tensorState_smul_right, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ketZero_eq, tensorState_ket, eval_directDiagBlockEncCircuit_ket d hd]
  have h0f : ∀ j : Fin n → Bool,
      joinBits (zeroBits 1) (joinBits (zeroBits 0) j) ⟨0, by omega⟩ = false := fun j ↦ by
    have : (⟨0, by omega⟩ : Fin (1 + (0 + n))) = Fin.castAdd (0 + n) 0 := rfl
    rw [this]; simp [zeroBits_apply]
  simp only [h0f, ↓reduceIte, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  have hne_t (j : Fin n → Bool) :
      joinBits (zeroBits 1) k ≠
        Function.update (joinBits (zeroBits 1) (joinBits (zeroBits 0) j)) ⟨0, by omega⟩ true := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    rw [Function.update_self] at h0
    have : (⟨0, by omega⟩ : Fin (1 + (0 + n))) = Fin.castAdd (0 + n) 0 := rfl
    rw [this] at h0; simp [zeroBits_apply] at h0
  have heq_f (j : Fin n → Bool) :
      (joinBits (zeroBits 1) k =
        Function.update (joinBits (zeroBits 1) (joinBits (zeroBits 0) j)) ⟨0, by omega⟩ false) ↔
      (splitBits k).2 = j := by
    rw [Function.update_eq_self_iff.mpr (h0f j).symm]
    constructor
    · intro h
      have h2 := congrArg (fun z ↦ (splitBits z).2) h
      simp only [splitBits_joinBits] at h2
      have h3 := congrArg (fun z ↦ (splitBits z).2) h2
      simpa [splitBits_joinBits] using h3
    · intro h; congr 1
      rw [← joinBits_splitBits k, hzero0, h]
  simp only [hne_t, ↓reduceIte, mul_zero, add_zero, heq_f, splitBits_joinBits]
  rw [Finset.sum_eq_single (splitBits k).2]
  · simp only [↓reduceIte, mul_one]
    change ψ.ofLp (splitBits k).2 * (d (splitBits k).2 : ℂ) =
      ((Matrix.diagonal fun k ↦ (d k : ℂ)) *ᵥ ψ.ofLp) (splitBits k).2
    rw [Matrix.mulVec_diagonal]; ring
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h


end Papers.arxiv_2411_01131
