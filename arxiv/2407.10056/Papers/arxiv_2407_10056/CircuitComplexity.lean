module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li,
   Li Yang, "A Quantum Automatic Tool for Finding Impossible Differentials", arXiv:2407.10056,
   https://arxiv.org/abs/2407.10056. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import Papers.arxiv_2407_10056.Defs
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuits and Resource Complexity for `FindStruct`, `FindImpoDiff`, and `FindImpoDiff2`

This module constructs concrete `Cslib.Quantum.Circuit` implementations of Simon's subroutine
(`main.tex:154-160`, Fig. 1) and the `FindStruct` subroutine (`main.tex:204-253`, Fig. 2) using
`Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`, and `Cslib.Quantum.xorQuery`, proves
that `Circuit.run` produces the exact states `simonDeferredState` and `findStructDeferredState`,
and derives every qubit count, quantum gate count, classical linear-algebra cost, and Table 1
entry in Sections 2.2, 3.3, 4.2, and 5 (`main.tex:160`, `main.tex:368-413`, `main.tex:515-566`).

## Main definitions

* `hadamardLayer`, `cnotLayer`, `simonCircuit`, `findStructCircuit`: concrete quantum circuits
  on `Cslib.Quantum.Qubits`.
* `countHadamard`, `countCnot`, `countElementaryCnot`, `countOracle`: exact gate- and
  oracle-count functions on circuits.

## Main results

* `simonCircuit_run_apply`, `findStructCircuit_run_apply`: semantic equivalence between
  `Circuit.run` on `0` and `simonDeferredState` / `findStructDeferredState`.
* `simonCircuit_hadamard_count`, `simonCircuit_oracle_count`,
  `findStructCircuit_hadamard_count`, `findStructCircuit_cnot_count`,
  `findStructCircuit_oracle_count`: exact per-subroutine gate and oracle counts.
* `findImpoDiff_qubits`, `findImpoDiff_hadamard_count`, `findImpoDiff_cnot_count`,
  `findImpoDiff_oracle_cost`, `findImpoDiff_classical_cost`: Section 3.3 & Table 1 formulas
  (`main.tex:371-413`, `main.tex:561`).
* `findImpoDiff2_qubits`, `findImpoDiff2_hadamard_count`, `findImpoDiff2_cnot_count`,
  `findImpoDiff2_oracle_cost`: Section 4.2 & Table 1 formulas (`main.tex:518-545`,
  `main.tex:562`).
-/

public section

namespace Papers.arxiv_2407_10056

open Finset Cslib Cslib.BitString Cslib.Quantum

/-! ### Elementary Placed Gates and Multi-Qubit Layers -/

/-- Single-wire embedding selecting wire `q : Fin W`. -/
private def singleWire {W : ℕ} (q : Fin W) : Fin 1 ↪ Fin W :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

private theorem singleWire_apply {W : ℕ} (q : Fin W) (i : Fin 1) : singleWire q i = q := rfl

/-- Two-wire embedding selecting distinct control wire `ctrl` and target wire `tgt`. -/
private def cnotWires {W : ℕ} (ctrl tgt : Fin W) (hne : ctrl ≠ tgt) : Fin 2 ↪ Fin W :=
  ⟨fun i => if i = 0 then ctrl else tgt, by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl⟩

private theorem cnotWires_apply {W : ℕ} (ctrl tgt : Fin W) (hne : ctrl ≠ tgt) (i : Fin 2) :
    cnotWires ctrl tgt hne i = if i = 0 then ctrl else tgt := rfl

/-- A single-qubit Hadamard gate placed on wire `q : Fin W`. -/
noncomputable def hadamardPlacedGate {W : ℕ} (q : Fin W) : PlacedGate W :=
  PlacedGate.mk 1 Gate.hadamard (singleWire q)

/-- A two-qubit CNOT gate with control wire `ctrl` and distinct target wire `tgt`. -/
noncomputable def cnotPlacedGate {W : ℕ} (ctrl tgt : Fin W) (hne : ctrl ≠ tgt) : PlacedGate W :=
  PlacedGate.mk 2 Gate.cnot (cnotWires ctrl tgt hne)

/-- `k` single-qubit Hadamard gates placed on wires `0, 1, …, k - 1` of a `W`-qubit circuit
(`k ≤ W`). -/
noncomputable def hadamardLayer (W : ℕ) : (k : ℕ) → k ≤ W → Circuit W
  | 0, _ => []
  | k + 1, hk => hadamardLayer W k (Nat.le_of_succ_le hk) ++ [hadamardPlacedGate ⟨k, hk⟩]

/-- `j` CNOT gates copying wires `n, …, n + j - 1` into wires `n + m, …, n + m + j - 1`
(`j ≤ m`). -/
noncomputable def cnotLayerAux (n m : ℕ) : (j : ℕ) → j ≤ m → Circuit (n + m + m)
  | 0, _ => []
  | j + 1, hj =>
      cnotLayerAux n m j (Nat.le_of_succ_le hj) ++
        [cnotPlacedGate
          ⟨n + j, by omega⟩
          ⟨n + m + j, by omega⟩
          (by intro h; simp only [Fin.mk.injEq] at h; omega)]

/-- The `m`-gate CNOT layer from register 2 to register 3 in Step 4 of `FindStruct`
(`main.tex:219`). -/
noncomputable def cnotLayer (n m : ℕ) : Circuit (n + m + m) :=
  cnotLayerAux n m m le_rfl

/-- Wire embedding placing the `n`-qubit input register at `0 .. n - 1` and the `m`-qubit target
register at `n + m .. n + 2m - 1` (skipping the middle `m`-qubit register `n .. n + m - 1`). -/
def findStructOracleWires (n m : ℕ) : Fin (n + m) ↪ Fin (n + m + m) where
  toFun := Fin.addCases (fun i => ⟨i.1, by omega⟩) (fun j => ⟨n + m + j.1, by omega⟩)
  inj' := by
    intro a b hab
    cases a using Fin.addCases with
    | left i₁ =>
      cases b using Fin.addCases with
      | left i₂ =>
        simp only [Fin.addCases_left, Fin.mk.injEq] at hab
        congr 1; exact Fin.ext hab
      | right j₂ =>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.mk.injEq] at hab
        omega
    | right j₁ =>
      cases b using Fin.addCases with
      | left i₂ =>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.mk.injEq] at hab
        omega
      | right j₂ =>
        simp only [Fin.addCases_right, Fin.mk.injEq] at hab
        congr 1; exact Fin.ext (by omega)

private theorem findStructOracleWires_left (n m : ℕ) (i : Fin n) :
    findStructOracleWires n m (Fin.castAdd m i) = ⟨i.1, by omega⟩ :=
  show Fin.addCases (motive := fun _ => Fin (n + m + m))
    (fun a => ⟨a.1, by omega⟩) (fun b => ⟨n + m + b.1, by omega⟩) (Fin.castAdd m i) = _ from
    Fin.addCases_left i

private theorem findStructOracleWires_right (n m : ℕ) (j : Fin m) :
    findStructOracleWires n m (Fin.natAdd n j) = ⟨n + m + j.1, by omega⟩ :=
  show Fin.addCases (motive := fun _ => Fin (n + m + m))
    (fun a => ⟨a.1, by omega⟩) (fun b => ⟨n + m + b.1, by omega⟩) (Fin.natAdd n j) = _ from
    Fin.addCases_right j

/-- The `U_F` oracle gate in Simon's circuit on `n + m` qubits (`main.tex:134`, `main.tex:160`). -/
noncomputable def simonOracleGate {n m : ℕ} (F : BitString n → BitString m) :
    PlacedGate (n + m) :=
  xorQuery F (Function.Embedding.refl (Fin (n + m)))

/-- The `U_F` oracle gate in the `FindStruct` subroutine on `n + 2m` qubits
(`main.tex:218`). -/
noncomputable def findStructOracleGate {n m : ℕ} (F : BitString n → BitString m) :
    PlacedGate (n + m + m) :=
  xorQuery F (findStructOracleWires n m)

/-- Concrete `(n + m)`-qubit quantum circuit for Simon's subroutine (`main.tex:128-160`, Fig. 1):
`H^{⊗ n}` on register 1, followed by `U_F`, followed by `H^{⊗ n}` on register 1. -/
noncomputable def simonCircuit {n m : ℕ} (F : BitString n → BitString m) : Circuit (n + m) :=
  hadamardLayer (n + m) n (Nat.le_add_right n m) ++
    [simonOracleGate F] ++
    hadamardLayer (n + m) n (Nat.le_add_right n m)

/-- Concrete `(n + 2m)`-qubit quantum circuit for the `FindStruct` subroutine
(`main.tex:215-226`, Fig. 2): `H^{⊗(n+m)}` on registers 1–2, `U_F` on registers 1 & 3, `m` CNOT
gates from register 2 to register 3, and `H^{⊗(n+m)}` on registers 1–2. -/
noncomputable def findStructCircuit {n m : ℕ} (F : BitString n → BitString m) :
    Circuit (n + m + m) :=
  hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m) ++
    [findStructOracleGate F] ++
    cnotLayer n m ++
    hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m)

/-! ### Exact Semantics of `hadamardLayer`, `cnotLayer`, `simonCircuit`, and `findStructCircuit` -/

/-- Action of a single placed Hadamard gate on an arbitrary state vector `ψ : Qubits W`. -/
theorem hadamardPlacedGate_eval_apply {W : ℕ} (q : Fin W) (ψ : Qubits W) (y : BitString W) :
    ((hadamardPlacedGate q).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y q false) +
          ((signVal (y q) : ℝ) : ℂ) * ψ.ofLp (Function.update y q true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hterm (x : BitString W) :
      ((hadamardPlacedGate q).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
        if x = Function.update y q false ∨ x = Function.update y q true then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if x = Function.update y q false then ψ.ofLp (Function.update y q false)
             else ((signVal (y q) : ℝ) : ℂ) * ψ.ofLp (Function.update y q true))
        else 0 := by
    change (place (singleWire q) Gate.hadamard : Matrix _ _ ℂ) y x * ψ.ofLp x = _
    rw [place_apply]
    have hcond :
        (∀ j : Fin W, (¬∃ i : Fin 1, singleWire q i = j) → y j = x j) ↔
          (x = Function.update y q false ∨ x = Function.update y q true) := by
      simp only [singleWire_apply]
      constructor
      · intro h
        cases hx : x q
        · left
          ext j
          by_cases hqj : j = q
          · subst hqj; simp [hx]
          · simp only [Function.update_of_ne hqj]
            exact (h j (by rintro ⟨_, rfl⟩; exact hqj rfl)).symm
        · right
          ext j
          by_cases hqj : j = q
          · subst hqj; simp [hx]
          · simp only [Function.update_of_ne hqj]
            exact (h j (by rintro ⟨_, rfl⟩; exact hqj rfl)).symm
      · rintro (rfl | rfl) j hj
        · have hne : j ≠ q := fun h => hj ⟨0, h.symm⟩
          simp [Function.update_of_ne hne]
        · have hne : j ≠ q := fun h => hj ⟨0, h.symm⟩
          simp [Function.update_of_ne hne]
    by_cases hif : ∀ j : Fin W, (¬∃ i : Fin 1, singleWire q i = j) → y j = x j
    · have h := hcond.mp hif
      rw [ite_eq_left_iff.mpr fun hc => absurd hif hc, ite_eq_left_iff.mpr fun hc => absurd h hc]
      simp only [Gate.hadamard_apply, Function.comp_apply, singleWire_apply]
      rcases h with rfl | rfl
      · simp only [↓reduceIte, Function.update_self, Bool.and_false, Bool.false_eq_true]
        ring
      · have hne : Function.update y q true ≠ Function.update y q false := by
          intro heq
          have := congrFun heq q
          simp at this
        simp only [hne, ↓reduceIte, Function.update_self, Bool.and_true]
        cases y q <;> simp [signVal_false, signVal_true]
    · have h : ¬(x = Function.update y q false ∨ x = Function.update y q true) :=
        fun hc => hif (hcond.mpr hc)
      rw [ite_eq_right_iff.mpr fun hc => absurd hc hif, ite_eq_right_iff.mpr fun hc => absurd hc h,
        zero_mul]
  have hsum :
      ∑ x : BitString W, ((hadamardPlacedGate q).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
        ∑ x ∈ ({Function.update y q false, Function.update y q true} : Finset (BitString W)),
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if x = Function.update y q false then ψ.ofLp (Function.update y q false)
             else ((signVal (y q) : ℝ) : ℂ) * ψ.ofLp (Function.update y q true)) := by
    calc ∑ x : BitString W, _
        = ∑ x : BitString W,
            if x ∈ ({Function.update y q false, Function.update y q true} : Finset (BitString W))
            then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (if x = Function.update y q false then ψ.ofLp (Function.update y q false)
               else ((signVal (y q) : ℝ) : ℂ) * ψ.ofLp (Function.update y q true))
            else 0 := by
          refine sum_congr rfl fun x _ => ?_
          simpa only [mem_insert, mem_singleton] using hterm x
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hne : Function.update y q false ≠ Function.update y q true := by
    intro heq
    have := congrFun heq q
    simp at this
  rw [hsum, sum_pair hne]
  simp only [↓reduceIte, hne.symm, mul_add]

/-- Override the first `k` coordinates of `y : BitString W` with `a : BitString k`. -/
def overridePrefix {W k : ℕ} (y : BitString W) (a : BitString k) : BitString W :=
  fun i => if h : i.1 < k then a ⟨i.1, h⟩ else y i

/-- Exact amplitude formula for `hadamardLayer W k hk` applied to any state `ψ : Qubits W`. -/
theorem hadamardLayer_eval_apply {W : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ W) (ψ : Qubits W) (y : BitString W),
      (Circuit.eval (hadamardLayer W k hk) ψ).ofLp y =
        (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
          ∑ a : BitString k,
            ((signVal (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩) : ℝ) : ℂ) *
              ψ.ofLp (overridePrefix y a)
  | 0, hk, ψ, y => by
    simp only [hadamardLayer, Circuit.eval_nil, pow_zero, Real.sqrt_one, inv_one,
      Complex.ofReal_one, one_mul]
    rw [Fintype.sum_unique]
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    have h0b : (0 : Bool) = false := rfl
    rw [h0b, signVal_false, Complex.ofReal_one, one_mul]
    exact congrArg ψ.ofLp (by ext i; simp [overridePrefix])
  | k + 1, hk, ψ, y => by
    simp only [hadamardLayer, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [hadamardPlacedGate_eval_apply]
    have hk' : k ≤ W := Nat.le_of_succ_le hk
    rw [hadamardLayer_eval_apply k hk' ψ (Function.update y ⟨k, hk⟩ false),
      hadamardLayer_eval_apply k hk' ψ (Function.update y ⟨k, hk⟩ true)]
    have hconst :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [pow_succ', Real.sqrt_mul (by norm_num), mul_inv]
    have hpull :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
              (∑ a : BitString k,
                ((signVal (a ⬝ᵥ fun i : Fin k =>
                  Function.update y ⟨k, hk⟩ false ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                  ψ.ofLp (overridePrefix (Function.update y ⟨k, hk⟩ false) a)) +
            ((signVal (y ⟨k, hk⟩) : ℝ) : ℂ) *
              ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
                ∑ a : BitString k,
                  ((signVal (a ⬝ᵥ fun i : Fin k =>
                    Function.update y ⟨k, hk⟩ true ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                    ψ.ofLp (overridePrefix (Function.update y ⟨k, hk⟩ true) a))) =
        (((Real.sqrt (2 ^ (k + 1)))⁻¹ : ℝ) : ℂ) *
          ((∑ a : BitString k,
              ((signVal (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                ψ.ofLp (overridePrefix y (Fin.snoc a false))) +
            ∑ a : BitString k,
              ((signVal (y ⟨k, hk⟩) : ℝ) : ℂ) *
                ((signVal (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                  ψ.ofLp (overridePrefix y (Fin.snoc a true))) := by
      have hsame : ∀ (b : Bool),
          (fun i : Fin k => Function.update y ⟨k, hk⟩ b ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) =
            (fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) := by
        intro b
        funext i
        have hne : (⟨i.1, lt_of_lt_of_le i.2 hk'⟩ : Fin W) ≠ ⟨k, hk⟩ := by
          intro h; simp only [Fin.mk.injEq] at h; omega
        exact Function.update_of_ne hne b y
      have hov_eq : ∀ (b : Bool) (a : BitString k),
          overridePrefix (Function.update y ⟨k, hk⟩ b) a =
            overridePrefix y (Fin.snoc a b) := by
        intro b a
        ext i
        simp only [overridePrefix]
        by_cases h1 : i.1 < k
        · have h2 : i.1 < k + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hcast : (⟨i.1, h2⟩ : Fin (k + 1)) = Fin.castSucc ⟨i.1, h1⟩ := rfl
          rw [hcast, Fin.snoc_castSucc]
        · by_cases h2 : i.1 < k + 1
          · have hik_val : i.1 = k := by omega
            have hik : i = ⟨k, hk⟩ := Fin.ext hik_val
            simp only [h1, h2, ↓reduceDIte]
            have hlast : (⟨i.1, h2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hik_val
            rw [hlast, Fin.snoc_last, hik, Function.update_self]
          · have hne : i ≠ ⟨k, hk⟩ := fun h => h2 (by rw [h]; exact Nat.lt_succ_self k)
            simp only [h1, h2, ↓reduceDIte, Function.update_of_ne hne]
      simp_rw [hsame, hov_eq]
      rw [← hconst]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
                (∑ a : BitString k,
                  ((signVal (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                    ψ.ofLp (overridePrefix y (Fin.snoc a false))) +
              ((signVal (y ⟨k, hk⟩) : ℝ) : ℂ) *
                ((((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
                  ∑ a : BitString k,
                    ((signVal (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                      ψ.ofLp (overridePrefix y (Fin.snoc a true))))
          = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
              ((∑ a : BitString k,
                  ((signVal (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                    ψ.ofLp (overridePrefix y (Fin.snoc a false))) +
                ((signVal (y ⟨k, hk⟩) : ℝ) : ℂ) *
                  ∑ a : BitString k,
                    ((signVal (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) : ℝ) : ℂ) *
                      ψ.ofLp (overridePrefix y (Fin.snoc a true))) := by ring
        _ = _ := by
              congr 1; congr 1
              rw [Finset.mul_sum]
              refine sum_congr rfl fun a _ => by ring
    rw [hpull]
    congr 1
    let e : BitString (k + 1) ≃ BitString k × Bool :=
      { toFun := fun a => (Fin.init a, a (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun a => Fin.snoc_init_self a
        right_inv := fun ⟨a, b⟩ => Prod.ext (Fin.init_snoc (α := fun _ => Bool) b a)
          (Fin.snoc_last (α := fun _ => Bool) b a) }
    rw [Fintype.sum_equiv e _ (fun p =>
      ((signVal ((Fin.snoc p.1 p.2) ⬝ᵥ
          fun i : Fin (k + 1) => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩) : ℝ) : ℂ) *
        ψ.ofLp (overridePrefix y (Fin.snoc p.1 p.2)))
      (fun a => by simp [e, Fin.snoc_init_self])]
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      have hdot :
          (Fin.snoc a false ⬝ᵥ fun i : Fin (k + 1) => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
            (a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) := by
        simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          Fin.val_castSucc, Fin.val_last]
        have hfalse : false * y ⟨k, hk⟩ = false := Bool.false_and _
        rw [hfalse]
        exact add_zero _
      simp only [hdot]
    · refine sum_congr rfl fun a _ => ?_
      have hdot :
          (Fin.snoc a true ⬝ᵥ fun i : Fin (k + 1) => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
            ((a ⬝ᵥ fun i : Fin k => y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩) ^^ y ⟨k, hk⟩) := by
        simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          Fin.val_castSucc, Fin.val_last]
        have htrue : true * y ⟨k, hk⟩ = y ⟨k, hk⟩ := Bool.true_and _
        rw [htrue]
        rfl
      simp only [hdot, signVal_xor, Complex.ofReal_mul]
      ring

/-- Action of a single placed CNOT gate on an arbitrary state vector `ψ : Qubits W`. -/
theorem cnotPlacedGate_eval_apply {W : ℕ} (ctrl tgt : Fin W) (hne : ctrl ≠ tgt)
    (ψ : Qubits W) (y : BitString W) :
    ((cnotPlacedGate ctrl tgt hne).eval ψ).ofLp y =
      ψ.ofLp (Function.update y tgt (y tgt ^^ y ctrl)) := by
  let f : BitString W → BitString W := fun x => Function.update x tgt (x tgt ^^ x ctrl)
  have hf : Function.Involutive f := by
    intro x
    ext i
    by_cases hi : i = tgt
    · subst hi
      simp only [f, Function.update_self, Function.update_of_ne hne, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    · simp [f, Function.update_of_ne hi]
  refine PlacedGate.eval_apply_of_involutive (cnotPlacedGate ctrl tgt hne) hf ?_ ψ y
  intro x
  ext z
  rw [PlacedGate.eval_ket_apply, ket_apply]
  change (place (cnotWires ctrl tgt hne) Gate.cnot : Matrix _ _ ℂ) z x = _
  rw [place_apply]
  simp only [Gate.cnot_apply, cnotWires_apply]
  by_cases hz : z = f x
  · subst hz
    have hrest : ∀ j : Fin W, (¬∃ i : Fin 2, (if i = 0 then ctrl else tgt) = j) → f x j = x j := by
      intro j hj
      have hjt : j ≠ tgt := fun h => hj ⟨1, by simp [h]⟩
      simp [f, Function.update_of_ne hjt]
    have hwire :
        (f x ∘ cnotWires ctrl tgt hne) =
          Function.update (x ∘ cnotWires ctrl tgt hne) 1
            ((x ∘ cnotWires ctrl tgt hne) 1 ^^ (x ∘ cnotWires ctrl tgt hne) 0) := by
      ext i
      fin_cases i
      · simp [f, cnotWires_apply, Function.update_of_ne hne]
      · simp [f, cnotWires_apply]
    rw [ite_eq_left_iff.mpr fun hc => absurd hrest hc,
      ite_eq_left_iff.mpr fun hc => absurd hwire hc,
      ite_eq_left_iff.mpr fun hc => absurd rfl hc]
  · simp only [hz, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hz
      ext j
      by_cases hjc : j = ctrl
      · subst hjc
        have h0 := congrFun h2 0
        simp only [Function.comp_apply, cnotWires_apply, ↓reduceIte,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
        simp [f, Function.update_of_ne hne, h0]
      · by_cases hjt : j = tgt
        · subst hjt
          have h1' := congrFun h2 1
          simp only [Function.comp_apply, cnotWires_apply, Fin.isValue,
            (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Function.update_self] at h1'
          simp [f, h1']
        · have hno : ¬∃ i : Fin 2, (if i = 0 then ctrl else tgt) = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hjc hi.symm
            · exact hjt hi.symm
          simp [f, Function.update_of_ne hjt, h1 j hno]
    · rfl
    · rfl

/-- Helper flipping the first `j` bits of register 3 by XORing with register 2. -/
private def cnotPrefixMap (n m j : ℕ) (z : BitString (n + m + m)) : BitString (n + m + m) :=
  fun i =>
    if h : n + m ≤ i.1 ∧ i.1 < n + m + j then
      z i ^^ z ⟨i.1 - m, by omega⟩
    else z i

/-- Action of `cnotLayerAux n m j hj` on any state `ψ : Qubits (n + m + m)`. -/
private theorem cnotLayerAux_eval_apply (n m : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ m) (ψ : Qubits (n + m + m)) (z : BitString (n + m + m)),
      (Circuit.eval (cnotLayerAux n m j hj) ψ).ofLp z = ψ.ofLp (cnotPrefixMap n m j z)
  | 0, _, ψ, z => by
    simp only [cnotLayerAux, Circuit.eval_nil]
    refine congrArg ψ.ofLp ?_
    ext i
    simp [cnotPrefixMap]
  | j + 1, hj, ψ, z => by
    simp only [cnotLayerAux, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [cnotPlacedGate_eval_apply, cnotLayerAux_eval_apply n m j (Nat.le_of_succ_le hj)]
    refine congrArg ψ.ofLp ?_
    ext i
    simp only [cnotPrefixMap]
    by_cases h1 : n + m ≤ i.1 ∧ i.1 < n + m + j
    · have h2 : n + m ≤ i.1 ∧ i.1 < n + m + (j + 1) := by omega
      have hne1 : i ≠ ⟨n + m + j, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp only at this; omega
      have hne2 : (⟨i.1 - m, by omega⟩ : Fin (n + m + m)) ≠ ⟨n + m + j, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      simp only [h1, h2, Function.update_of_ne hne1, Function.update_of_ne hne2]
    · by_cases h2 : n + m ≤ i.1 ∧ i.1 < n + m + (j + 1)
      · have hi_val : i.1 = n + m + j := by omega
        have hi : i = ⟨n + m + j, by omega⟩ := Fin.ext hi_val
        have hctrl : (⟨i.1 - m, by omega⟩ : Fin (n + m + m)) = ⟨n + j, by omega⟩ :=
          Fin.ext (by simp only; omega)
        split_ifs
        rw [hctrl]
        simp [hi]
      · have hne : i ≠ ⟨n + m + j, by omega⟩ := by
          intro h; apply h2; rw [h]; simp only; omega
        simp only [h1, h2, ↓reduceDIte, Function.update_of_ne hne]

/-- Exact action of `cnotLayer n m` on any state `ψ : Qubits (n + m + m)` (`main.tex:219`). -/
theorem cnotLayer_eval_apply {n m : ℕ} (ψ : Qubits (n + m + m))
    (x : BitString n) (y z : BitString m) :
    (Circuit.eval (cnotLayer n m) ψ).ofLp (Fin.append (Fin.append x y) z) =
      ψ.ofLp (Fin.append (Fin.append x y) (z + y)) := by
  rw [cnotLayer, cnotLayerAux_eval_apply]
  refine congrArg ψ.ofLp ?_
  ext i
  simp only [cnotPrefixMap]
  refine Fin.addCases (fun u => ?_) (fun j => ?_) i
  · have hno : ¬(n + m ≤ (Fin.castAdd m u).1 ∧ (Fin.castAdd m u).1 < n + m + m) := by
      simp only [Fin.val_castAdd]; omega
    simp only [hno, ↓reduceDIte, Fin.append_left]
  · have hyes : n + m ≤ (Fin.natAdd (n + m) j).1 ∧ (Fin.natAdd (n + m) j).1 < n + m + m := by
      simp only [Fin.val_natAdd]; omega
    have hidx : (⟨(Fin.natAdd (n + m) j).1 - m, by omega⟩ : Fin (n + m + m)) =
        Fin.castAdd m (Fin.natAdd n j) := Fin.ext (by simp; omega)
    simp only [hyes, hidx, Fin.append_right, Fin.append_left, Pi.add_apply]
    rfl

/-- **Semantic correctness of `simonCircuit`**: running `simonCircuit F` on `|0^{n+m}⟩`
produces the exact amplitudes of `simonDeferredState F` (`main.tex:128-160`). -/
theorem simonCircuit_run_apply {n m : ℕ} (F : BitString n → BitString m)
    (γ : BitString n) (z : BitString m) :
    (Circuit.run (simonCircuit F) 0).ofLp (Fin.append γ z) =
      (simonDeferredState F).ofLp (γ, z) := by
  rw [Circuit.run, simonCircuit, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_cons, Circuit.eval_nil]
  rw [hadamardLayer_eval_apply]
  rw [simonDeferredState_apply]
  have hsqrt : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hsqrt, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hov : overridePrefix (Fin.append γ z) x = Fin.append x z := by
    ext i
    simp only [overridePrefix]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have ha : (Fin.castAdd m a).1 < n := a.2
      simp only [ha, ↓reduceDIte, Fin.append_left]; rfl
    · have hb : ¬(Fin.natAdd n b).1 < n := by simp
      simp only [hb, ↓reduceDIte, Fin.append_right]
  have hprefix :
      (fun i : Fin n => Fin.append γ z ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n m)⟩) = γ := by
    funext i
    have hcast : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n m)⟩ : Fin (n + m)) =
        Fin.castAdd m i := rfl
    rw [hcast, Fin.append_left]
  rw [hov, hprefix]
  have horacle :
      ((simonOracleGate F).eval
          (Circuit.eval (hadamardLayer (n + m) n (Nat.le_add_right n m)) (ket 0))).ofLp
          (Fin.append x z) =
        (Circuit.eval (hadamardLayer (n + m) n (Nat.le_add_right n m)) (ket 0)).ofLp
          (Fin.append x (z + F x)) := by
    let A := Function.Embedding.refl (Fin (n + m))
    have hsymm : ∀ (a : BitString n) (b : BitString m),
        (queryRegisters (a := n) (b := m) A).symm (a, b, fun j => False.elim (j.2 ⟨j.1, rfl⟩)) =
          Fin.append a b := by
      intro a b
      ext i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · rw [Fin.append_left]
        exact queryRegisters_symm_query A a b _ i₁
      · rw [Fin.append_right]
        exact queryRegisters_symm_response A a b _ i₂
    rw [simonOracleGate, ← hsymm x z, xorQuery_eval_apply, hsymm x (z + F x)]
  rw [horacle, hadamardLayer_eval_apply]
  have hzero_ket :
      ∑ a : BitString n,
          ((signVal (a ⬝ᵥ fun i : Fin n =>
              Fin.append x (z + F x) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n m)⟩) : ℝ) : ℂ) *
            (ket (0 : BitString (n + m))).ofLp
              (overridePrefix (Fin.append x (z + F x)) a) =
        if F x = z then 1 else 0 := by
    rw [sum_eq_single (0 : BitString n)]
    · have h0dot : (0 : BitString n) ⬝ᵥ (fun i : Fin n =>
          Fin.append x (z + F x) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n m)⟩) = false := by
        rw [zero_dotProduct]; rfl
      have hov0 : overridePrefix (Fin.append x (z + F x)) (0 : BitString n) =
          Fin.append 0 (z + F x) := by
        ext i
        simp only [overridePrefix]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · have ha : (Fin.castAdd m a).1 < n := a.2
          simp only [ha, ↓reduceDIte, Fin.append_left]; rfl
        · have hb : ¬(Fin.natAdd n b).1 < n := by simp
          simp only [hb, ↓reduceDIte, Fin.append_right]
      have hiff : Fin.append (0 : BitString n) (z + F x) = 0 ↔ F x = z := by
        constructor
        · intro h
          have h2 : z + F x = 0 := by
            ext j
            have := congrFun h (Fin.natAdd n j)
            simpa [Fin.append_right] using this
          calc F x = 0 + F x := (zero_add _).symm
            _ = (z + F x) + F x := by rw [h2]
            _ = z := BitString.add_cancel_right _ _
        · intro h
          rw [h, BitString.add_self]
          ext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · rw [Fin.append_left]; rfl
          · rw [Fin.append_right]; rfl
      rw [h0dot, signVal_false, Complex.ofReal_one, one_mul, hov0, ket_apply]
      exact if_congr hiff rfl rfl
    · intro a _ ha
      have hne : overridePrefix (Fin.append x (z + F x)) a ≠ 0 := by
        intro heq
        apply ha
        ext i
        have := congrFun heq (Fin.castAdd m i)
        simp only [overridePrefix, Fin.val_castAdd, i.2, ↓reduceDIte] at this
        exact this
      rw [ket_apply]
      simp only [hne, ↓reduceIte, mul_zero]
    · simp
  rw [hzero_ket]
  split_ifs <;> ring

/-- **Semantic correctness of `findStructCircuit`**: running `findStructCircuit F` on `|0^{n+2m}⟩`
produces the exact amplitudes of `findStructDeferredState F` (`main.tex:215-226`, Fig. 2). -/
theorem findStructCircuit_run_apply {n m : ℕ} (F : BitString n → BitString m)
    (γ₁ : BitString n) (γ₂ z : BitString m) :
    (Circuit.run (findStructCircuit F) 0).ofLp (Fin.append (Fin.append γ₁ γ₂) z) =
      (findStructDeferredState F).ofLp ((γ₁, γ₂), z) := by
  rw [Circuit.run, findStructCircuit, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [hadamardLayer_eval_apply]
  rw [findStructDeferredState_apply]
  have hsqrt :
      (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) =
        (((2 ^ (n + m) : ℝ)⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hsqrt, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (pairEquiv n m) _ _ fun u => ?_
  set x := fstBits u
  set y := sndBits u
  have hu : u = Fin.append x y := (append_fstBits_sndBits u).symm
  have hov : overridePrefix
      (Fin.append (Fin.append γ₁ γ₂) z) u = Fin.append (Fin.append x y) z := by
    ext i
    simp only [overridePrefix]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have ha : (Fin.castAdd m a).1 < n + m := a.2
      simp only [ha, ↓reduceDIte, Fin.append_left]
      exact congrFun hu a
    · have hb : ¬(Fin.natAdd (n + m) b).1 < n + m := by simp
      simp only [hb, ↓reduceDIte, Fin.append_right]
  have hprefix :
      (fun i : Fin (n + m) =>
        Fin.append (Fin.append γ₁ γ₂) z
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right (n + m) m)⟩) = Fin.append γ₁ γ₂ := by
    funext i
    have hcast : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right (n + m) m)⟩ : Fin (n + m + m)) =
        Fin.castAdd m i := rfl
    rw [hcast, Fin.append_left]
  rw [hov, hprefix, cnotLayer_eval_apply]
  have horacle :
      ((findStructOracleGate F).eval
          (Circuit.eval (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m))
            (ket 0))).ofLp (Fin.append (Fin.append x y) (z + y)) =
        (Circuit.eval (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m))
          (ket 0)).ofLp (Fin.append (Fin.append x y) ((z + y) + F x)) := by
    let A := findStructOracleWires n m
    let w : {j : Fin (n + m + m) // ¬∃ i, A i = j} → Bool := fun j => y ⟨j.1.1 - n, by
      have hj := j.2
      by_contra hge
      push Not at hge
      by_cases hlt : j.1.1 < n
      · apply hj
        refine ⟨Fin.castAdd m ⟨j.1.1, hlt⟩, ?_⟩
        rw [findStructOracleWires_left]
      · have hge2 : n + m ≤ j.1.1 := by omega
        apply hj
        refine ⟨Fin.natAdd n ⟨j.1.1 - (n + m), by omega⟩, ?_⟩
        rw [findStructOracleWires_right]
        exact Fin.ext (by simp only; omega)⟩
    have hsymm : ∀ (a : BitString n) (b : BitString m),
        (queryRegisters (a := n) (b := m) A).symm (a, b, w) = Fin.append (Fin.append a y) b := by
      intro a b
      ext i
      refine Fin.addCases (fun u' => ?_) (fun b' => ?_) i
      · refine Fin.addCases (fun a' => ?_) (fun y' => ?_) u'
        · have hi : Fin.castAdd m (Fin.castAdd m a') = A (Fin.castAdd m a') := by
            rw [findStructOracleWires_left]; rfl
          rw [hi, queryRegisters_symm_query A a b w a', ← hi, Fin.append_left, Fin.append_left]
        · have hnot : ¬∃ k, A k = Fin.castAdd m (Fin.natAdd n y') := by
            rintro ⟨k, hk⟩
            cases k using Fin.addCases with
            | left k₁ =>
              rw [findStructOracleWires_left] at hk
              have := congrArg Fin.val hk
              simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              omega
            | right k₂ =>
              rw [findStructOracleWires_right] at hk
              have := congrArg Fin.val hk
              simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              omega
          rw [queryRegisters_symm_workspace A a b w _ hnot, Fin.append_left, Fin.append_right]
          have hsub : (⟨(Fin.castAdd m (Fin.natAdd n y')).1 - n, by
              simp⟩ : Fin m) = y' := Fin.ext (by simp)
          exact congrArg y hsub
      · have hi : Fin.natAdd (n + m) b' = A (Fin.natAdd n b') := by
          rw [findStructOracleWires_right]; rfl
        rw [hi, queryRegisters_symm_response A a b w b', ← hi, Fin.append_right]
    rw [findStructOracleGate, ← hsymm x (z + y), xorQuery_eval_apply, hsymm x ((z + y) + F x)]
  rw [horacle, hadamardLayer_eval_apply]
  have hzero_ket :
      ∑ a : BitString (n + m),
          ((signVal (a ⬝ᵥ fun i : Fin (n + m) =>
              Fin.append (Fin.append x y) ((z + y) + F x)
                ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right (n + m) m)⟩) : ℝ) : ℂ) *
            (ket (0 : BitString (n + m + m))).ofLp
              (overridePrefix
                (Fin.append (Fin.append x y) ((z + y) + F x)) a) =
        if F x + y = z then 1 else 0 := by
    rw [sum_eq_single (0 : BitString (n + m))]
    · have h0dot : (0 : BitString (n + m)) ⬝ᵥ (fun i : Fin (n + m) =>
          Fin.append (Fin.append x y) ((z + y) + F x)
            ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right (n + m) m)⟩) = false := by
        rw [zero_dotProduct]; rfl
      have hov0 : overridePrefix
          (Fin.append (Fin.append x y) ((z + y) + F x)) (0 : BitString (n + m)) =
          Fin.append (0 : BitString (n + m)) ((z + y) + F x) := by
        ext i
        simp only [overridePrefix]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · have ha : (Fin.castAdd m a).1 < n + m := a.2
          simp only [ha, ↓reduceDIte, Fin.append_left]; rfl
        · have hb : ¬(Fin.natAdd (n + m) b).1 < n + m := by simp
          simp only [hb, ↓reduceDIte, Fin.append_right]
      have hiff : Fin.append (0 : BitString (n + m)) ((z + y) + F x) = 0 ↔ F x + y = z := by
        constructor
        · intro h
          have h2 : (z + y) + F x = 0 := by
            ext j
            have := congrFun h (Fin.natAdd (n + m) j)
            simpa [Fin.append_right] using this
          calc F x + y = (F x + y) + 0 := (add_zero _).symm
            _ = (F x + y) + ((z + y) + F x) := by rw [h2]
            _ = z + (y + y) + (F x + F x) := by ring
            _ = z := by simp [BitString.add_self]
        · intro h
          have h2 : (z + y) + F x = 0 := by
            rw [← h]
            calc (F x + y + y) + F x = (F x + F x) + (y + y) := by ring
              _ = 0 := by simp [BitString.add_self]
          rw [h2]
          ext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · rw [Fin.append_left]; rfl
          · rw [Fin.append_right]; rfl
      rw [h0dot, signVal_false, Complex.ofReal_one, one_mul, hov0, ket_apply]
      exact if_congr hiff rfl rfl
    · intro a _ ha
      have hne : overridePrefix
          (Fin.append (Fin.append x y) ((z + y) + F x)) a ≠ 0 := by
        intro heq
        apply ha
        ext i
        have := congrFun heq (Fin.castAdd m i)
        simp only [overridePrefix, Fin.val_castAdd, i.2, ↓reduceDIte] at this
        exact this
      rw [ket_apply]
      simp only [hne, ↓reduceIte, mul_zero]
    · simp
  rw [hzero_ket]
  have hpeq : pairEquiv n m (Fin.append x y) = (x, y) := by
    rw [← pairEquiv_symm_apply, (pairEquiv n m).apply_symm_apply]
  have hdot : u ⬝ᵥ Fin.append γ₁ γ₂ = pairDot (pairEquiv n m u) (γ₁, γ₂) := by
    rw [hu, append_dotProduct_append, hpeq]
  rw [hdot]
  simp only [pairEquiv_apply]
  split_ifs <;> ring

/-! ### Gate Counts and Complexity Formulas (Sections 2.2, 3.3, 4.2, and Table 1) -/

/-- Exact number of single-qubit Hadamard gates in a quantum circuit. -/
noncomputable def countHadamard {W : ℕ} (C : Circuit W) : ℕ := by
  classical
  exact C.countP fun g => decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩)

/-- Exact number of two-qubit CNOT gates in a quantum circuit. -/
noncomputable def countCnot {W : ℕ} (C : Circuit W) : ℕ := by
  classical
  exact C.countP fun g => decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩)

/-- Exact number of occurrences of a designated oracle gate in a quantum circuit. -/
noncomputable def countOracle {W : ℕ} (oracle : PlacedGate W) (C : Circuit W) : ℕ := by
  classical
  exact C.countP fun g => decide (g = oracle)

/-- Exact number of non-oracle two-qubit CNOT gates in a quantum circuit (following the oracle
model in `Cslib.Quantum.xorQuery`, where oracle calls are counted separately from elementary
gates). -/
noncomputable def countElementaryCnot {W : ℕ} (oracle : PlacedGate W) (C : Circuit W) : ℕ := by
  classical
  exact C.countP fun g =>
    decide (g ≠ oracle ∧ (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩)

/-- Exact number of gates in `hadamardLayer W k hk`: all `k` gates are Hadamard gates. -/
theorem countHadamard_hadamardLayer (W : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ W), countHadamard (hadamardLayer W k hk) = k
  | 0, _ => by simp [countHadamard, hadamardLayer]
  | k + 1, hk => by
    simp only [countHadamard, hadamardLayer, List.countP_append, List.countP_cons, List.countP_nil,
      hadamardPlacedGate, decide_true, Nat.zero_add]
    exact congrArg (· + 1) (countHadamard_hadamardLayer W k (Nat.le_of_succ_le hk))

/-- `hadamardLayer` contains zero CNOT gates. -/
theorem countCnot_hadamardLayer (W : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ W), countCnot (hadamardLayer W k hk) = 0
  | 0, _ => by simp [countCnot, hadamardLayer]
  | k + 1, hk => by
    simp only [countCnot, hadamardLayer, List.countP_append, List.countP_cons, List.countP_nil,
      hadamardPlacedGate]
    have hne : (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ≠ ⟨2, Gate.cnot⟩ := by
      intro h; cases h
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countCnot_hadamardLayer W k (Nat.le_of_succ_le hk)

/-- `hadamardLayer` contains zero elementary CNOT gates relative to any oracle gate. -/
private theorem countElementaryCnot_hadamardLayer {W : ℕ} (oracle : PlacedGate W) :
    ∀ (k : ℕ) (hk : k ≤ W), countElementaryCnot oracle (hadamardLayer W k hk) = 0
  | 0, _ => by simp [countElementaryCnot, hadamardLayer]
  | k + 1, hk => by
    simp only [countElementaryCnot, hadamardLayer, List.countP_append, List.countP_cons,
      List.countP_nil, hadamardPlacedGate]
    have hne : (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ≠ ⟨2, Gate.cnot⟩ := by
      intro h; cases h
    simp only [hne, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countElementaryCnot_hadamardLayer oracle k (Nat.le_of_succ_le hk)

/-- `cnotLayerAux` contains zero Hadamard gates. -/
private theorem countHadamard_cnotLayerAux (n m : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ m), countHadamard (cnotLayerAux n m j hj) = 0
  | 0, _ => by simp [countHadamard, cnotLayerAux]
  | j + 1, hj => by
    simp only [countHadamard, cnotLayerAux, List.countP_append, List.countP_cons, List.countP_nil,
      cnotPlacedGate]
    have hne : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ≠ ⟨1, Gate.hadamard⟩ := by
      intro h; cases h
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countHadamard_cnotLayerAux n m j (Nat.le_of_succ_le hj)

/-- Any placed single-qubit Hadamard gate maps `|0⟩` to amplitude `1 / √2` at `0`. -/
private theorem eval_ket_zero_of_hadamard {W : ℕ} (g : PlacedGate W)
    (h : (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩) :
    (g.eval (ket (0 : BitString W))).ofLp 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rcases g with ⟨arity, gate, wires⟩
  simp only at h
  cases h
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hagree : ∀ j : Fin W, (¬∃ i, wires i = j) → (0 : BitString W) j = (0 : BitString W) j :=
    fun _ _ => rfl
  rw [ite_eq_left_iff.mpr fun hc => absurd hagree hc, Gate.hadamard_apply]
  simp

/-- No coherent XOR query gate can equal a single-qubit Hadamard gate (their `(0, 0)` matrix
entries lie in `{0, 1}` vs. `1 / √2`). -/
theorem xorQuery_ne_hadamard {a b W : ℕ} (F : BitString a → BitString b)
    (A : Fin (a + b) ↪ Fin W) :
    (⟨(xorQuery F A).arity, (xorQuery F A).gate⟩ : Σ k, Gate k) ≠ ⟨1, Gate.hadamard⟩ := by
  intro h
  have h1 := eval_ket_zero_of_hadamard (xorQuery F A) h
  have h2 : (((xorQuery F A).eval (ket (0 : BitString W))).ofLp 0) = 0 ∨
      (((xorQuery F A).eval (ket (0 : BitString W))).ofLp 0) = 1 := by
    obtain ⟨⟨x, y, w⟩, h0⟩ := (queryRegisters A).symm.surjective (0 : BitString W)
    rw [← h0, xorQuery_eval_ket, ket_apply]
    split_ifs <;> simp
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rcases h2 with hzero | hone
  · rw [h1] at hzero
    have hr : (Real.sqrt 2)⁻¹ = 0 := Complex.ofReal_eq_zero.mp hzero
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  · rw [h1] at hone
    have hr : (Real.sqrt 2)⁻¹ = 1 :=
      Complex.ofReal_injective (hone.trans Complex.ofReal_one.symm)
    have hpos : (0 : ℝ) < Real.sqrt 2 := by linarith
    have hsq : Real.sqrt 2 = 1 := by
      have := congrArg (· * Real.sqrt 2) hr
      rw [inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at this
      exact this.symm
    linarith

/-- No gate in `cnotLayer` can equal `findStructOracleGate F`: the CNOT gate has its control
wire in register 2 (a workspace wire of `findStructOracleWires n m`), whereas
`findStructOracleGate F` acts independently of register 2. -/
theorem cnotPlacedGate_ne_findStructOracleGate {n m : ℕ} (F : BitString n → BitString m)
    (j : ℕ) (hj : j < m)
    (hne : (⟨n + j, by omega⟩ : Fin (n + m + m)) ≠ ⟨n + m + j, by omega⟩) :
    cnotPlacedGate ⟨n + j, by omega⟩ ⟨n + m + j, by omega⟩ hne ≠ findStructOracleGate F := by
  intro heq
  let ctrl : Fin (n + m + m) := ⟨n + j, by omega⟩
  let tgt : Fin (n + m + m) := ⟨n + m + j, by omega⟩
  let A := findStructOracleWires n m
  let w0 : {k : Fin (n + m + m) // ¬∃ i, A i = k} → Bool := fun _ => false
  have h0b : (0 : Bool) = false := rfl
  have hsymm0 : (queryRegisters (a := n) (b := m) A).symm (0, 0, w0) = 0 := by
    ext k
    by_cases hk : ∃ i, A i = k
    · rcases hk with ⟨i, rfl⟩
      cases i using Fin.addCases with
      | left i₁ =>
        rw [queryRegisters_symm_query]; rfl
      | right i₂ =>
        rw [queryRegisters_symm_response]; rfl
    · rw [queryRegisters_symm_workspace A 0 0 w0 k hk]; rfl
  have hF0 : F 0 = 0 := by
    have hket0 : (cnotPlacedGate ctrl tgt hne).eval (ket (0 : BitString (n + m + m))) =
        ket 0 := by
      ext z
      rw [cnotPlacedGate_eval_apply, ket_apply, ket_apply]
      have hupd : Function.update (0 : BitString (n + m + m)) tgt false = 0 := by
        ext k; by_cases hk : k = tgt <;> simp [hk, h0b]
      have hz0 : z = 0 ↔ Function.update z tgt (z tgt ^^ z ctrl) = 0 := by
        constructor
        · rintro rfl
          change Function.update (0 : BitString (n + m + m)) tgt (false ^^ false) = 0
          exact hupd
        · intro hz
          ext k
          by_cases hk : k = tgt
          · subst hk
            have hc := congrFun hz ctrl
            rw [Function.update_of_ne hne] at hc
            have hc' : z ctrl = false := hc
            have ht := congrFun hz tgt
            rw [Function.update_self, hc', Bool.xor_false] at ht
            exact ht
          · have hk' := congrFun hz k
            rw [Function.update_of_ne hk] at hk'
            exact hk'
      exact if_congr hz0.symm rfl rfl
    have hor0 : (findStructOracleGate F).eval (ket (0 : BitString (n + m + m))) =
        ket ((queryRegisters A).symm (0, F 0, w0)) := by
      rw [findStructOracleGate, ← hsymm0, xorQuery_eval_ket, zero_add]
    rw [heq, hor0] at hket0
    have hval := congrArg (fun ψ : Qubits (n + m + m) =>
      ψ.ofLp ((queryRegisters A).symm (0, F 0, w0))) hket0
    simp only [ket_apply, ↓reduceIte] at hval
    have hstr : (queryRegisters A).symm (0, F 0, w0) = 0 := by
      by_contra hne0
      simp only [hne0, ↓reduceIte] at hval
      exact one_ne_zero hval
    ext i
    have hi := congrFun hstr (A (Fin.natAdd n i))
    rw [queryRegisters_symm_response] at hi
    exact hi
  let eCtrl : BitString (n + m + m) := Function.update 0 ctrl true
  let w1 : {k : Fin (n + m + m) // ¬∃ i, A i = k} → Bool := fun k => decide (k.1 = ctrl)
  have hsymm1 : (queryRegisters (a := n) (b := m) A).symm (0, 0, w1) = eCtrl := by
    ext k
    by_cases hk : ∃ i, A i = k
    · rcases hk with ⟨i, rfl⟩
      have hne_c : A i ≠ ctrl := by
        intro hAi
        cases i using Fin.addCases with
        | left i₁ =>
          rw [findStructOracleWires_left] at hAi
          have := congrArg Fin.val hAi
          simp only [ctrl] at this
          omega
        | right i₂ =>
          rw [findStructOracleWires_right] at hAi
          have := congrArg Fin.val hAi
          simp only [ctrl] at this
          omega
      cases i using Fin.addCases with
      | left i₁ =>
        rw [queryRegisters_symm_query]
        simp [eCtrl, Function.update_of_ne hne_c]
      | right i₂ =>
        rw [queryRegisters_symm_response]
        simp [eCtrl, Function.update_of_ne hne_c]
    · rw [queryRegisters_symm_workspace A 0 0 w1 k hk]
      by_cases hkc : k = ctrl
      · subst hkc; simp [w1, eCtrl]
      · simp [w1, eCtrl, hkc, h0b]
  have h1 := congrArg (fun g : PlacedGate (n + m + m) =>
    (g.eval (ket eCtrl)).ofLp eCtrl) heq
  have hlhs : ((cnotPlacedGate ctrl tgt hne).eval (ket eCtrl)).ofLp eCtrl = 0 := by
    rw [cnotPlacedGate_eval_apply, ket_apply]
    have hneq : Function.update eCtrl tgt (eCtrl tgt ^^ eCtrl ctrl) ≠ eCtrl := by
      intro h
      have ht := congrFun h tgt
      rw [Function.update_self] at ht
      have h_tgt : eCtrl tgt = false := by
        change Function.update (0 : BitString (n + m + m)) ctrl true tgt = false
        rw [Function.update_of_ne hne.symm]
        rfl
      have h_ctrl : eCtrl ctrl = true := by
        simp [eCtrl]
      rw [h_tgt, h_ctrl] at ht
      exact Bool.false_ne_true ht.symm
    simp only [hneq, ↓reduceIte]
  have hrhs : ((findStructOracleGate F).eval (ket eCtrl)).ofLp eCtrl = 1 := by
    rw [findStructOracleGate, ← hsymm1, xorQuery_eval_ket, hF0, zero_add, hsymm1, ket_apply]
    simp only [↓reduceIte]
  rw [hlhs, hrhs] at h1
  exact zero_ne_one h1

/-- Exact number of elementary CNOT gates in `cnotLayerAux n m j hj` is `j`. -/
private theorem countElementaryCnot_cnotLayerAux {n m : ℕ} (F : BitString n → BitString m) :
    ∀ (j : ℕ) (hj : j ≤ m),
      countElementaryCnot (findStructOracleGate F) (cnotLayerAux n m j hj) = j
  | 0, _ => by simp [countElementaryCnot, cnotLayerAux]
  | j + 1, hj => by
    classical
    simp only [countElementaryCnot, cnotLayerAux, List.countP_append, List.countP_cons,
      List.countP_nil, Nat.zero_add]
    have hne_or := cnotPlacedGate_ne_findStructOracleGate F j hj
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
    let g : PlacedGate (n + m + m) :=
      cnotPlacedGate ⟨n + j, by omega⟩ ⟨n + m + j, by omega⟩
        (by intro h; simp only [Fin.mk.injEq] at h; omega)
    have hpred : g ≠ findStructOracleGate F ∧
        (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ := ⟨hne_or, rfl⟩
    change List.countP _ (cnotLayerAux n m j (Nat.le_of_succ_le hj)) +
      (if decide (g ≠ findStructOracleGate F ∧
        (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩) = true then 1 else 0) = j + 1
    rw [decide_eq_true hpred]
    simp only [↓reduceIte]
    exact congrArg (· + 1) (countElementaryCnot_cnotLayerAux F j (Nat.le_of_succ_le hj))

/-- `hadamardLayer` contains zero occurrences of any coherent XOR oracle gate. -/
private theorem countOracle_hadamardLayer_xorQuery {a b W : ℕ} (F : BitString a → BitString b)
    (A : Fin (a + b) ↪ Fin W) :
    ∀ (k : ℕ) (hk : k ≤ W), countOracle (xorQuery F A) (hadamardLayer W k hk) = 0
  | 0, _ => by simp [countOracle, hadamardLayer]
  | k + 1, hk => by
    simp only [countOracle, hadamardLayer, List.countP_append, List.countP_cons, List.countP_nil]
    have hne : hadamardPlacedGate ⟨k, hk⟩ ≠ xorQuery F A := by
      intro h
      apply xorQuery_ne_hadamard F A
      rw [← h]; rfl
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countOracle_hadamardLayer_xorQuery F A k (Nat.le_of_succ_le hk)

/-- `cnotLayerAux` contains zero occurrences of `findStructOracleGate F`. -/
private theorem countOracle_cnotLayerAux {n m : ℕ} (F : BitString n → BitString m) :
    ∀ (j : ℕ) (hj : j ≤ m), countOracle (findStructOracleGate F) (cnotLayerAux n m j hj) = 0
  | 0, _ => by simp [countOracle, cnotLayerAux]
  | j + 1, hj => by
    simp only [countOracle, cnotLayerAux, List.countP_append, List.countP_cons, List.countP_nil]
    have hne := cnotPlacedGate_ne_findStructOracleGate F j hj
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countOracle_cnotLayerAux F j (Nat.le_of_succ_le hj)

/-- **Section 2.2 (`main.tex:160`)**: Simon's subroutine circuit has exactly `2n` Hadamard gates
(for all `n, m : ℕ`). -/
theorem simonCircuit_hadamard_count {n m : ℕ} (F : BitString n → BitString m) :
    countHadamard (simonCircuit F) = 2 * n := by
  have hne : (⟨(simonOracleGate F).arity, (simonOracleGate F).gate⟩ : Σ k, Gate k) ≠
      ⟨1, Gate.hadamard⟩ := xorQuery_ne_hadamard F _
  have hsplit : countHadamard (simonCircuit F) =
      countHadamard (hadamardLayer (n + m) n (Nat.le_add_right n m)) +
        countHadamard [simonOracleGate F] +
        countHadamard (hadamardLayer (n + m) n (Nat.le_add_right n m)) := by
    simp only [simonCircuit, countHadamard, List.countP_append, List.countP_cons, List.countP_nil]
  have hor : countHadamard [simonOracleGate F] = 0 := by
    simp [countHadamard, hne]
  rw [hsplit, countHadamard_hadamardLayer, hor]
  ring

/-- **Section 2.2 (`main.tex:160`)**: Simon's subroutine circuit makes `1` query to `U_F`. -/
theorem simonCircuit_oracle_count {n m : ℕ} (F : BitString n → BitString m) :
    countOracle (simonOracleGate F) (simonCircuit F) = 1 := by
  have hsplit : countOracle (simonOracleGate F) (simonCircuit F) =
      countOracle (simonOracleGate F) (hadamardLayer (n + m) n (Nat.le_add_right n m)) +
        countOracle (simonOracleGate F) [simonOracleGate F] +
        countOracle (simonOracleGate F) (hadamardLayer (n + m) n (Nat.le_add_right n m)) := by
    simp only [simonCircuit, countOracle, List.countP_append, List.countP_cons, List.countP_nil]
  rw [hsplit, simonOracleGate, countOracle_hadamardLayer_xorQuery]
  simp [countOracle]

/-- **Section 3.1 (`main.tex:215-226`)**: The `FindStruct` subroutine circuit on `F : 𝔽₂^n → 𝔽₂^m`
uses `n + 2m` qubits and exactly `2(n + m)` Hadamard gates (for all `n, m : ℕ`). -/
theorem findStructCircuit_hadamard_count {n m : ℕ} (F : BitString n → BitString m) :
    countHadamard (findStructCircuit F) = 2 * (n + m) := by
  have hne : (⟨(findStructOracleGate F).arity, (findStructOracleGate F).gate⟩ : Σ k, Gate k) ≠
      ⟨1, Gate.hadamard⟩ := xorQuery_ne_hadamard F _
  have hsplit : countHadamard (findStructCircuit F) =
      countHadamard (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m)) +
        countHadamard [findStructOracleGate F] +
        countHadamard (cnotLayer n m) +
        countHadamard (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m)) := by
    simp only [findStructCircuit, countHadamard, List.countP_append, List.countP_cons,
      List.countP_nil]
  have hor : countHadamard [findStructOracleGate F] = 0 := by
    simp [countHadamard, hne]
  rw [hsplit, countHadamard_hadamardLayer, hor, cnotLayer, countHadamard_cnotLayerAux]
  ring

/-- **Section 3.1 (`main.tex:219`)**: The `FindStruct` subroutine circuit uses exactly `m`
elementary CNOT gates (distinct from the oracle call `U_F`). -/
theorem findStructCircuit_cnot_count {n m : ℕ} (F : BitString n → BitString m) :
    countElementaryCnot (findStructOracleGate F) (findStructCircuit F) = m := by
  have hsplit : countElementaryCnot (findStructOracleGate F) (findStructCircuit F) =
      countElementaryCnot (findStructOracleGate F)
          (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m)) +
        countElementaryCnot (findStructOracleGate F) [findStructOracleGate F] +
        countElementaryCnot (findStructOracleGate F) (cnotLayer n m) +
        countElementaryCnot (findStructOracleGate F)
          (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m)) := by
    simp only [findStructCircuit, countElementaryCnot, List.countP_append, List.countP_cons,
      List.countP_nil]
  have hor : countElementaryCnot (findStructOracleGate F) [findStructOracleGate F] = 0 := by
    simp [countElementaryCnot]
  rw [hsplit, countElementaryCnot_hadamardLayer, hor, cnotLayer, countElementaryCnot_cnotLayerAux]
  ring

/-- **Section 3.1 (`main.tex:218`)**: The `FindStruct` subroutine circuit makes exactly `1` query
to `U_F`. -/
theorem findStructCircuit_oracle_count {n m : ℕ} (F : BitString n → BitString m) :
    countOracle (findStructOracleGate F) (findStructCircuit F) = 1 := by
  have hsplit : countOracle (findStructOracleGate F) (findStructCircuit F) =
      countOracle (findStructOracleGate F)
          (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m)) +
        countOracle (findStructOracleGate F) [findStructOracleGate F] +
        countOracle (findStructOracleGate F) (cnotLayer n m) +
        countOracle (findStructOracleGate F)
          (hadamardLayer (n + m + m) (n + m) (Nat.le_add_right (n + m) m)) := by
    simp only [findStructCircuit, countOracle, List.countP_append, List.countP_cons,
      List.countP_nil]
  rw [hsplit, cnotLayer, countOracle_cnotLayerAux, findStructOracleGate,
    countOracle_hadamardLayer_xorQuery]
  simp [countOracle]

/-- `countHadamard` of the empty circuit is `0`. -/
theorem countHadamard_nil {W : ℕ} : countHadamard ([] : Circuit W) = 0 := by
  classical simp [countHadamard]

/-- `countHadamard` distributes over circuit concatenation. -/
theorem countHadamard_append {W : ℕ} (C₁ C₂ : Circuit W) :
    countHadamard (C₁ ++ C₂) = countHadamard C₁ + countHadamard C₂ := by
  classical
  simp only [countHadamard, List.countP_append]

/-- `countOracle` of the empty circuit is `0`. -/
theorem countOracle_nil {W : ℕ} (oracle : PlacedGate W) :
    countOracle oracle ([] : Circuit W) = 0 := by
  classical simp [countOracle]

/-- `countOracle` distributes over circuit concatenation. -/
theorem countOracle_append {W : ℕ} (oracle : PlacedGate W) (C₁ C₂ : Circuit W) :
    countOracle oracle (C₁ ++ C₂) = countOracle oracle C₁ + countOracle oracle C₂ := by
  classical
  simp only [countOracle, List.countP_append]

/-- Exact number of non-oracle two-qubit CNOT gates in a composite `FindStruct`-register circuit
(excluding every `findStructOracleGate F` for `F : 𝔽₂^{n'} → 𝔽₂^{m'}`). -/
noncomputable def countCircuitElementaryCnot (n' m' : ℕ)
    (C : Circuit (n' + m' + m')) : ℕ :=
  @List.countP (PlacedGate (n' + m' + m'))
    (fun g => @decide ((¬∃ F : BitString n' → BitString m', g = findStructOracleGate F) ∧
      (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩) (Classical.propDecidable _))
    C

theorem countCircuitElementaryCnot_def (n' m' : ℕ) (C : Circuit (n' + m' + m')) :
    countCircuitElementaryCnot n' m' C =
      @List.countP (PlacedGate (n' + m' + m'))
        (fun g => @decide ((¬∃ F : BitString n' → BitString m', g = findStructOracleGate F) ∧
          (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩) (Classical.propDecidable _))
        C := by rfl

theorem countCircuitElementaryCnot_nil (n' m' : ℕ) :
    countCircuitElementaryCnot n' m' ([] : Circuit (n' + m' + m')) = 0 := by
  simp [countCircuitElementaryCnot]

theorem countCircuitElementaryCnot_append (n' m' : ℕ) (C₁ C₂ : Circuit (n' + m' + m')) :
    countCircuitElementaryCnot n' m' (C₁ ++ C₂) =
      countCircuitElementaryCnot n' m' C₁ + countCircuitElementaryCnot n' m' C₂ := by
  simp only [countCircuitElementaryCnot, List.countP_append]

private theorem countCircuitElementaryCnot_hadamardLayer (n' m' : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n' + m' + m'),
      countCircuitElementaryCnot n' m' (hadamardLayer (n' + m' + m') k hk) = 0
  | 0, _ => by simp [countCircuitElementaryCnot, hadamardLayer]
  | k + 1, hk => by
    simp only [countCircuitElementaryCnot, hadamardLayer, List.countP_append, List.countP_cons,
      List.countP_nil, hadamardPlacedGate]
    have hne : (⟨1, Gate.hadamard⟩ : Σ k, Gate k) ≠ ⟨2, Gate.cnot⟩ := by
      intro h; cases h
    simp only [hne, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countCircuitElementaryCnot_hadamardLayer n' m' k (Nat.le_of_succ_le hk)

private theorem countCircuitElementaryCnot_cnotLayerAux (n' m' : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ m'),
      countCircuitElementaryCnot n' m' (cnotLayerAux n' m' j hj) = j
  | 0, _ => by simp [countCircuitElementaryCnot, cnotLayerAux]
  | j + 1, hj => by
    classical
    simp only [countCircuitElementaryCnot, cnotLayerAux, List.countP_append, List.countP_cons,
      List.countP_nil, Nat.zero_add]
    let g : PlacedGate (n' + m' + m') :=
      cnotPlacedGate ⟨n' + j, by omega⟩ ⟨n' + m' + j, by omega⟩
        (by intro h; simp only [Fin.mk.injEq] at h; omega)
    have hpred : (¬∃ F : BitString n' → BitString m', g = findStructOracleGate F) ∧
        (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ :=
      ⟨fun ⟨F, h⟩ => cnotPlacedGate_ne_findStructOracleGate F j hj _ h, rfl⟩
    change List.countP _ (cnotLayerAux n' m' j (Nat.le_of_succ_le hj)) +
      (if @decide _ (Classical.propDecidable _) = true then 1 else 0) = j + 1
    split_ifs with h
    · exact congrArg (· + 1)
        (countCircuitElementaryCnot_cnotLayerAux n' m' j (Nat.le_of_succ_le hj))
    · exact absurd (@decide_eq_true _ (Classical.propDecidable _) hpred) h

/-- Every `findStructCircuit F` contains exactly `m'` elementary non-oracle CNOT gates. -/
theorem countCircuitElementaryCnot_findStructCircuit {n' m' : ℕ}
    (F : BitString n' → BitString m') :
    countCircuitElementaryCnot n' m' (findStructCircuit F) = m' := by
  have hsplit : countCircuitElementaryCnot n' m' (findStructCircuit F) =
      countCircuitElementaryCnot n' m'
          (hadamardLayer (n' + m' + m') (n' + m') (Nat.le_add_right (n' + m') m')) +
        countCircuitElementaryCnot n' m' [findStructOracleGate F] +
        countCircuitElementaryCnot n' m' (cnotLayer n' m') +
        countCircuitElementaryCnot n' m'
          (hadamardLayer (n' + m' + m') (n' + m') (Nat.le_add_right (n' + m') m')) := by
    simp only [findStructCircuit, countCircuitElementaryCnot, List.countP_append,
      List.countP_cons, List.countP_nil]
  have hor : countCircuitElementaryCnot n' m' [findStructOracleGate F] = 0 := by
    simp only [countCircuitElementaryCnot, List.countP_cons, List.countP_nil, Nat.zero_add]
    split_ifs with h
    · exact absurd ⟨F, rfl⟩ (@of_decide_eq_true _ (Classical.propDecidable _) h).1
    · rfl
  rw [hsplit, countCircuitElementaryCnot_hadamardLayer, hor, cnotLayer,
    countCircuitElementaryCnot_cnotLayerAux]
  ring

/-- Gate-level oracle implementation cost on a `FindStruct` register: assigns `uCost F` to
`findStructOracleGate F` and `0` to all elementary gates. -/
noncomputable def gateOracleCost {n' m' : ℕ} (uCost : (BitString n' → BitString m') → ℕ)
    (g : PlacedGate (n' + m' + m')) : ℕ :=
  @dite ℕ (∃ F : BitString n' → BitString m', g = findStructOracleGate F)
    (Classical.propDecidable _) (fun h => uCost h.choose) (fun _ => 0)

theorem gateOracleCost_def {n' m' : ℕ} (uCost : (BitString n' → BitString m') → ℕ)
    (g : PlacedGate (n' + m' + m')) :
    gateOracleCost uCost g =
      @dite ℕ (∃ F : BitString n' → BitString m', g = findStructOracleGate F)
        (Classical.propDecidable _) (fun h => uCost h.choose) (fun _ => 0) := by rfl

/-- Total oracle gate cost across a composite `FindStruct`-register circuit. -/
noncomputable def circuitOracleCost {n' m' : ℕ} (uCost : (BitString n' → BitString m') → ℕ)
    (C : Circuit (n' + m' + m')) : ℕ :=
  (C.map (gateOracleCost uCost)).sum

theorem circuitOracleCost_def {n' m' : ℕ} (uCost : (BitString n' → BitString m') → ℕ)
    (C : Circuit (n' + m' + m')) :
    circuitOracleCost uCost C = (C.map (gateOracleCost uCost)).sum := by rfl

theorem circuitOracleCost_nil {n' m' : ℕ}
    (uCost : (BitString n' → BitString m') → ℕ) :
    circuitOracleCost uCost ([] : Circuit (n' + m' + m')) = 0 := by
  simp [circuitOracleCost]

theorem circuitOracleCost_append {n' m' : ℕ} (uCost : (BitString n' → BitString m') → ℕ)
    (C₁ C₂ : Circuit (n' + m' + m')) :
    circuitOracleCost uCost (C₁ ++ C₂) =
      circuitOracleCost uCost C₁ + circuitOracleCost uCost C₂ := by
  simp only [circuitOracleCost, List.map_append, List.sum_append]

private theorem findStructOracleGate_injective {n' m' : ℕ} :
    Function.Injective (findStructOracleGate (n := n') (m := m')) := by
  intro F₁ F₂ heq
  ext x i
  let A := findStructOracleWires n' m'
  let w0 : {k : Fin (n' + m' + m') // ¬∃ j, A j = k} → Bool := fun _ => false
  have h1 := congrArg (fun g : PlacedGate (n' + m' + m') =>
    (g.eval (ket ((queryRegisters A).symm (x, 0, w0)))).ofLp
      ((queryRegisters A).symm (x, F₁ x, w0))) heq
  change ((findStructOracleGate F₁).eval _).ofLp _ =
    ((findStructOracleGate F₂).eval _).ofLp _ at h1
  unfold findStructOracleGate at h1
  rw [xorQuery_eval_ket, xorQuery_eval_ket, zero_add, zero_add, ket_apply, ket_apply] at h1
  have hstr : (queryRegisters A).symm (x, F₁ x, w0) =
      (queryRegisters A).symm (x, F₂ x, w0) := by
    split_ifs at h1 with h_1 h_2
    · exact h_2
    · exact absurd h1 one_ne_zero
    · exact absurd rfl h_1
    · exact absurd rfl h_1
  have hi := congrFun hstr (A (Fin.natAdd n' i))
  rw [queryRegisters_symm_response, queryRegisters_symm_response] at hi
  exact hi

private theorem gateOracleCost_findStructOracleGate {n' m' : ℕ}
    (uCost : (BitString n' → BitString m') → ℕ) (F : BitString n' → BitString m') :
    gateOracleCost uCost (findStructOracleGate F) = uCost F := by
  rw [gateOracleCost]
  split_ifs with h
  · exact congrArg uCost (findStructOracleGate_injective h.choose_spec).symm
  · exact absurd ⟨F, rfl⟩ h

private theorem gateOracleCost_hadamardPlacedGate {n' m' : ℕ}
    (uCost : (BitString n' → BitString m') → ℕ) (q : Fin (n' + m' + m')) :
    gateOracleCost uCost (hadamardPlacedGate q) = 0 := by
  rw [gateOracleCost]
  split_ifs with h
  · exfalso
    rcases h with ⟨F, h⟩
    apply xorQuery_ne_hadamard F (findStructOracleWires n' m')
    exact congrArg (fun g : PlacedGate (n' + m' + m') =>
      (⟨g.arity, g.gate⟩ : Σ k, Gate k)) h.symm
  · rfl

private theorem circuitOracleCost_hadamardLayer {n' m' : ℕ}
    (uCost : (BitString n' → BitString m') → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n' + m' + m'),
      circuitOracleCost uCost (hadamardLayer (n' + m' + m') k hk) = 0
  | 0, _ => by simp [circuitOracleCost, hadamardLayer]
  | k + 1, hk => by
    simp only [circuitOracleCost, hadamardLayer, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    change circuitOracleCost uCost (hadamardLayer (n' + m' + m') k (Nat.le_of_succ_le hk)) +
      gateOracleCost uCost (hadamardPlacedGate ⟨k, hk⟩) = 0
    rw [gateOracleCost_hadamardPlacedGate,
      circuitOracleCost_hadamardLayer uCost k (Nat.le_of_succ_le hk)]

private theorem circuitOracleCost_cnotLayerAux {n' m' : ℕ}
    (uCost : (BitString n' → BitString m') → ℕ) :
    ∀ (j : ℕ) (hj : j ≤ m'),
      circuitOracleCost uCost (cnotLayerAux n' m' j hj) = 0
  | 0, _ => by simp [circuitOracleCost, cnotLayerAux]
  | j + 1, hj => by
    simp only [circuitOracleCost, cnotLayerAux, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hnex : ¬∃ F : BitString n' → BitString m',
        cnotPlacedGate ⟨n' + j, by omega⟩ ⟨n' + m' + j, by omega⟩
          (by intro h; simp only [Fin.mk.injEq] at h; omega) = findStructOracleGate F := by
      rintro ⟨F, h⟩
      exact cnotPlacedGate_ne_findStructOracleGate F j hj _ h
    change circuitOracleCost uCost (cnotLayerAux n' m' j (Nat.le_of_succ_le hj)) +
      gateOracleCost uCost _ = 0
    rw [gateOracleCost]
    split_ifs with h
    · exact absurd h hnex
    · rw [Nat.add_zero]
      exact circuitOracleCost_cnotLayerAux uCost j (Nat.le_of_succ_le hj)

/-- The oracle gate cost of `findStructCircuit F` equals `uCost F`. -/
theorem circuitOracleCost_findStructCircuit {n' m' : ℕ}
    (uCost : (BitString n' → BitString m') → ℕ) (F : BitString n' → BitString m') :
    circuitOracleCost uCost (findStructCircuit F) = uCost F := by
  have hsplit : circuitOracleCost uCost (findStructCircuit F) =
      circuitOracleCost uCost
          (hadamardLayer (n' + m' + m') (n' + m') (Nat.le_add_right (n' + m') m')) +
        circuitOracleCost uCost [findStructOracleGate F] +
        circuitOracleCost uCost (cnotLayer n' m') +
        circuitOracleCost uCost
          (hadamardLayer (n' + m' + m') (n' + m') (Nat.le_add_right (n' + m') m')) := by
    simp only [circuitOracleCost, findStructCircuit, List.map_append, List.sum_append]
  have hor : circuitOracleCost uCost [findStructOracleGate F] = uCost F := by
    simp only [circuitOracleCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    exact gateOracleCost_findStructOracleGate uCost F
  rw [hsplit, circuitOracleCost_hadamardLayer, hor, cnotLayer, circuitOracleCost_cnotLayerAux]
  ring

/-! ### Section 3.3, Section 4.2, and Table 1 Resource Complexity Formulas -/

/-- **Section 3.3 (`main.tex:398`)**: Algorithm `FindImpoDiff` requires `(m + n) + n + n = m + 3n`
reusable qubits. -/
theorem findImpoDiff_qubits (m n : ℕ) : (m + n) + n + n = m + 3 * n := by ring

/-- **Section 3.3 (`main.tex:374-376`) & Table 1 (`main.tex:561`)**: total Hadamard gates in
Algorithm `FindImpoDiff`, with `τ = c * (r - 1)`. -/
theorem findImpoDiff_hadamard_count (r m n c : ℕ) :
    ∑ _j : Fin (r - 1),
      (c * (m + 2 * n) * (2 * (m + n + n)) + c * (m + 2 * n) * (2 * (m + n + n))) =
      4 * (c * (r - 1)) * (m ^ 2 + 4 * n ^ 2 + 4 * m * n) := by
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 3.3 (`main.tex:382-384`) & Table 1 (`main.tex:561`)**: total CNOT gates in
Algorithm `FindImpoDiff`, with `τ = c * (r - 1)`. -/
theorem findImpoDiff_cnot_count (r m n c : ℕ) :
    ∑ _j : Fin (r - 1), (c * (m + 2 * n) * n + c * (m + 2 * n) * n) =
      2 * (c * (r - 1)) * (2 * n ^ 2 + n * m) := by
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 3.3 (`main.tex:390-393`) & Table 1 (`main.tex:561`)**: total oracle gate cost in
Algorithm `FindImpoDiff` when `|U_{E⁽ʳ¹⁾}| + |U_{(E⁽ʳ²⁾)⁻¹}| = |U_{E⁽ʳ⁾}|` at each split. -/
theorem findImpoDiff_oracle_cost (r m n c uFull : ℕ)
    (uFwd uInv : Fin (r - 1) → ℕ) (hsum : ∀ j, uFwd j + uInv j = uFull) :
    ∑ j : Fin (r - 1), (c * (m + 2 * n) * uFwd j + c * (m + 2 * n) * uInv j) =
      (c * (r - 1)) * (m + 2 * n) * uFull := by
  have hterm : ∀ j : Fin (r - 1),
      c * (m + 2 * n) * uFwd j + c * (m + 2 * n) * uInv j = c * (m + 2 * n) * uFull := by
    intro j
    rw [← mul_add, hsum j]
  simp_rw [hterm]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 3.3 (`main.tex:408-409`)**: classical Gaussian elimination complexity bound in
Algorithm `FindImpoDiff`. -/
theorem findImpoDiff_classical_cost (r m n c : ℕ) :
    ∑ _j : Fin (r - 1), (c * n ^ 2 * (m + 2 * n) + c * n ^ 2 * (m + 2 * n)) =
      2 * c * (r - 1) * n ^ 2 * (m + 2 * n) := by
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 4.2 (`main.tex:544`)**: Algorithm `FindImpoDiff2` requires `(m + n) + 1 + 1 =
m + n + 2` reusable qubits. -/
theorem findImpoDiff2_qubits (m n : ℕ) : (m + n) + 1 + 1 = m + n + 2 := by ring

/-- **Section 4.2 (`main.tex:521-523`) & Table 1 (`main.tex:562`)**: total Hadamard gates in
Algorithm `FindImpoDiff2`, with `τ = c * (r - 1)`. -/
theorem findImpoDiff2_hadamard_count (r m n c : ℕ) :
    ∑ _j : Fin (r - 1), ∑ _i : Fin n,
      (c * (1 + n + m) * (2 * (m + n + 1)) + c * (1 + n + m) * (2 * (m + n + 1))) =
      4 * (c * (r - 1)) * n * (n + m + 1) ^ 2 := by
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 4.2 (`main.tex:529-530`) & Table 1 (`main.tex:562`)**: total CNOT gates in
Algorithm `FindImpoDiff2`, with `τ = c * (r - 1)`. -/
theorem findImpoDiff2_cnot_count (r m n c : ℕ) :
    ∑ _j : Fin (r - 1), ∑ _i : Fin n, (c * (1 + n + m) * 1 + c * (1 + n + m) * 1) =
      2 * (c * (r - 1)) * (n ^ 2 + n * m + n) := by
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Section 4.2 (`main.tex:536-539`) & Table 1 (`main.tex:562`)**: total oracle gate cost in
Algorithm `FindImpoDiff2` when component costs sum to the split cipher costs and
`|U_{E⁽ʳ¹⁾}| + |U_{E⁽ʳ²⁾}| = |U_{E⁽ʳ⁾}|`. -/
theorem findImpoDiff2_oracle_cost (r m n c uFull : ℕ)
    (uFwdComp uInvComp : Fin (r - 1) → Fin n → ℕ)
    (hsum : ∀ j : Fin (r - 1),
      (∑ i : Fin n, uFwdComp j i) + (∑ i : Fin n, uInvComp j i) = uFull) :
    ∑ j : Fin (r - 1), ∑ i : Fin n,
      (c * (1 + n + m) * uFwdComp j i + c * (1 + n + m) * uInvComp j i) =
      (c * (r - 1)) * (1 + n + m) * uFull := by
  have hinner : ∀ j : Fin (r - 1),
      ∑ i : Fin n, (c * (1 + n + m) * uFwdComp j i + c * (1 + n + m) * uInvComp j i) =
        c * (1 + n + m) * uFull := by
    intro j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_add, hsum j]
  simp_rw [hinner]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end Papers.arxiv_2407_10056
