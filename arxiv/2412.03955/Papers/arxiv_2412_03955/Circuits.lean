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

public import Papers.arxiv_2412_03955.Procedure
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit CNOT Circuits for Proposed and Givens Decompositions

This module constructs explicit single-qubit-plus-CNOT `Cslib.Quantum.Circuit` implementations
for the multi-controlled rotation, proposed, and Givens decompositions in Sections 2–4 and
Table 1 (`tab:exp`) of Szczepanik and Zak (`arXiv:2412.03955`):

1. **Uniformly controlled and multi-controlled `RY` decomposition** (`main.tex:431, 442`):
   an explicit recursive decomposition `ucrCircuit` / `multiControlledRYCircuit` of any
   `k`-controlled `RY` rotation (`k ≥ 1`) into single-qubit `RY` gates and exactly `2 ^ k` CNOT
   gates, proved by induction on `k` via CNOT-tail cancellation (`circuitDagger`).
2. **Complete proposed `m`-excitation circuit** (`main.tex:376, 429`):
   `proposedFullCircuit m hm θ`, implementing `proposedUnitary m hm θ` (hence `excitationUnitary`
   on `physicalSubspace m`) with exactly `(8 * m - 6) + 2 ^ m` CNOT gates.
3. **Complete Givens-rotation `m`-excitation circuit** (`main.tex:364-367, 429`, eq. `eq:U_decomp`):
   `givensBasisCircuit m hm` (`2 * m - 1` CNOTs) and `givensFullCircuit m hm θ`, implementing
   `excitationUnitary m θ` on the **entire** `4^m`-dimensional Hilbert space with exactly
   `2 * (2 * m - 1) + 2 ^ (2 * m - 1)` CNOT gates.
-/

public section

namespace Papers.arxiv_2412_03955

open Cslib.Quantum Matrix

/-! ### Helper lemmas for `place1` and `placeCNOT` algebra -/

private theorem unitaryGroup_eq_of_eval_ket {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ)
    (h : ∀ x : Fin n → Bool, unitaryEquiv U (ket x) = unitaryEquiv V (ket x)) : U = V := by
  apply Subtype.ext
  ext y x
  have hx := congrArg (fun v : Qubits n ↦ v.ofLp y) (h x)
  simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hx

private theorem place1_ryGate_eval_ket {n : ℕ} (φ : ℝ) (tgt : Fin n) (x : Fin n → Bool) :
    (place1 (ryGate φ) tgt).eval (ket x) =
      (Real.cos (φ / 2) : ℂ) • ket x +
        (if x tgt then -(Real.sin (φ / 2) : ℂ) else (Real.sin (φ / 2) : ℂ)) •
          ket (Function.update x tgt (!x tgt)) := by
  rw [place1_eval_ket]
  cases hx : x tgt
  · have hf : Function.update x tgt false = x := by
      funext j; by_cases hj : j = tgt <;> simp [hj, hx]
    simp [ryGate_apply, ryMatrix_apply, hf]
  · have ht : Function.update x tgt true = x := by
      funext j; by_cases hj : j = tgt <;> simp [hj, hx]
    simp [ryGate_apply, ryMatrix_apply, ht, add_comm]

private theorem place1_not_eval_ket {n : ℕ} (tgt : Fin n) (x : Fin n → Bool) :
    (place1 Gate.not tgt).eval (ket x) = ket (Function.update x tgt (!x tgt)) := by
  rw [place1_eval_ket]
  have hnot (a b : Bool) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ b) =
        if a = !b then 1 else 0 := by
    rw [Gate.not_apply]
    refine if_congr ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩ rfl rfl
  simp only [hnot]
  cases hx : x tgt <;> simp

private theorem placeCNOT_triple_eq_middle {n : ℕ} (c₁ c₂ tgt : Fin n)
    (h₁ : c₁ ≠ tgt) (h₂ : c₂ ≠ tgt) :
    Circuit.matrix [placeCNOT c₁ tgt h₁, placeCNOT c₂ tgt h₂, placeCNOT c₁ tgt h₁] =
      Circuit.matrix [placeCNOT c₂ tgt h₂] := by
  apply unitaryGroup_eq_of_eval_ket
  intro x
  change Circuit.eval [placeCNOT c₁ tgt h₁, placeCNOT c₂ tgt h₂, placeCNOT c₁ tgt h₁] (ket x) =
    Circuit.eval [placeCNOT c₂ tgt h₂] (ket x)
  simp only [Circuit.eval_cons, Circuit.eval_nil, placeCNOT_eval_ket,
    Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_self, Function.update_idem]
  congr 1
  funext j
  by_cases hj : j = tgt
  · subst hj
    simp only [Function.update_self]
    cases x j <;> cases x c₁ <;> cases x c₂ <;> rfl
  · simp [Function.update_of_ne hj]

private theorem not_mul_not : Gate.not * Gate.not = 1 := by
  apply Subtype.ext
  ext y z
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  simp only [Gate.not_apply]
  have hinv : (fun _ : Fin 1 ↦ !z 0) = fun i ↦ !z i := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [Finset.sum_eq_single (fun _ ↦ !z 0)]
  · have hnn : (fun _ : Fin 1 ↦ !((fun _ : Fin 1 ↦ !z 0) 0)) = z :=
      funext fun i ↦ by rw [Fin.eq_zero i]; simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hnn]
  · intro w _ hw
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Recursive `2 ^ k`-CNOT decomposition of uniformly controlled and multi-controlled `RY` -/

/-- Recursive body of a uniformly controlled `Y`-rotation on `k + 1` control wires `ctrls` and
target wire `tgt` (`main.tex:431, 442`), omitting the final trailing `CNOT` on `ctrls (Fin.last k)`
so that consecutive stages cancel two CNOTs by `placeCNOT_triple_eq_middle`. -/
noncomputable def ucrBody {n : ℕ} (tgt : Fin n) :
    ∀ {k : ℕ} (ctrls : Fin (k + 1) → Fin n) (_ : ∀ i, ctrls i ≠ tgt)
      (_ : (Fin (k + 1) → Bool) → ℝ), Circuit n
  | 0, ctrls, hdisj, α =>
      let a₀ := α (fun _ ↦ false)
      let a₁ := α (fun _ ↦ true)
      [place1 (ryGate ((a₀ + a₁) / 2)) tgt,
       placeCNOT (ctrls 0) tgt (hdisj 0),
       place1 (ryGate ((a₀ - a₁) / 2)) tgt]
  | k + 1, ctrls, hdisj, α =>
      let ctrls' : Fin (k + 1) → Fin n := fun i ↦ ctrls i.castSucc
      let hdisj' : ∀ i, ctrls' i ≠ tgt := fun i ↦ hdisj i.castSucc
      let cLast : Fin n := ctrls (Fin.last (k + 1))
      let hLast : cLast ≠ tgt := hdisj (Fin.last (k + 1))
      let β : (Fin (k + 1) → Bool) → ℝ := fun y ↦ (α (Fin.snoc y false) + α (Fin.snoc y true)) / 2
      let γ : (Fin (k + 1) → Bool) → ℝ := fun y ↦ (α (Fin.snoc y false) - α (Fin.snoc y true)) / 2
      ucrBody tgt ctrls' hdisj' β ++
        [placeCNOT cLast tgt hLast] ++
        circuitDagger (ucrBody tgt ctrls' hdisj' (fun y ↦ -γ y))

/-- Complete uniformly controlled `Y`-rotation circuit `ucrCircuit` on `k + 1` controls using
single-qubit `RY` gates and exactly `2 ^ (k + 1)` CNOT gates. -/
noncomputable def ucrCircuit {n : ℕ} (tgt : Fin n) {k : ℕ}
    (ctrls : Fin (k + 1) → Fin n) (hdisj : ∀ i, ctrls i ≠ tgt)
    (α : (Fin (k + 1) → Bool) → ℝ) : Circuit n :=
  ucrBody tgt ctrls hdisj α ++ [placeCNOT (ctrls (Fin.last k)) tgt (hdisj (Fin.last k))]

theorem cnotCount_ucrBody {n : ℕ} (tgt : Fin n) :
    ∀ {k : ℕ} (ctrls : Fin (k + 1) → Fin n) (hdisj : ∀ i, ctrls i ≠ tgt)
      (α : (Fin (k + 1) → Bool) → ℝ),
      cnotCount (ucrBody tgt ctrls hdisj α) = 2 ^ (k + 1) - 1
  | 0, _, _, _ => by simp [ucrBody]
  | k + 1, ctrls, hdisj, α => by
      simp only [ucrBody, cnotCount_append, cnotCount_cons_placeCNOT, cnotCount_nil,
        cnotCount_dagger, cnotCount_ucrBody tgt]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega

/-- Exact CNOT count of `ucrCircuit`: `2 ^ (k + 1)` CNOTs for `k + 1` control qubits. -/
theorem cnotCount_ucrCircuit {n : ℕ} (tgt : Fin n) {k : ℕ}
    (ctrls : Fin (k + 1) → Fin n) (hdisj : ∀ i, ctrls i ≠ tgt)
    (α : (Fin (k + 1) → Bool) → ℝ) :
    cnotCount (ucrCircuit tgt ctrls hdisj α) = 2 ^ (k + 1) := by
  simp only [ucrCircuit, cnotCount_append, cnotCount_cons_placeCNOT, cnotCount_nil,
    cnotCount_ucrBody]
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  omega

theorem isSingleQubitOrCNOT_ucrBody {n : ℕ} (tgt : Fin n) :
    ∀ {k : ℕ} (ctrls : Fin (k + 1) → Fin n) (hdisj : ∀ i, ctrls i ≠ tgt)
      (α : (Fin (k + 1) → Bool) → ℝ),
      IsSingleQubitOrCNOTCircuit (ucrBody tgt ctrls hdisj α)
  | 0, _, _, _ =>
      isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_place1 _ _)
        (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_placeCNOT _ _ _)
          (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_place1 _ _) isSingleQubitOrCNOT_nil))
  | _ + 1, _, _, _ =>
      isSingleQubitOrCNOT_append
        (isSingleQubitOrCNOT_append (isSingleQubitOrCNOT_ucrBody tgt _ _ _)
          (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_placeCNOT _ _ _) isSingleQubitOrCNOT_nil))
        (isSingleQubitOrCNOT_dagger (isSingleQubitOrCNOT_ucrBody tgt _ _ _))

theorem isSingleQubitOrCNOT_ucrCircuit {n : ℕ} (tgt : Fin n) {k : ℕ}
    (ctrls : Fin (k + 1) → Fin n) (hdisj : ∀ i, ctrls i ≠ tgt)
    (α : (Fin (k + 1) → Bool) → ℝ) :
    IsSingleQubitOrCNOTCircuit (ucrCircuit tgt ctrls hdisj α) :=
  isSingleQubitOrCNOT_append (isSingleQubitOrCNOT_ucrBody tgt ctrls hdisj α)
    (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_placeCNOT _ _ _) isSingleQubitOrCNOT_nil)

private theorem eval_on_subspace_of_eval_ket {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (tgt : Fin n) (φ : ℝ) (x : Fin n → Bool)
    (hx : unitaryEquiv U (ket x) = (place1 (ryGate φ) tgt).eval (ket x))
    (hxf : unitaryEquiv U (ket (Function.update x tgt (!x tgt))) =
      (place1 (ryGate φ) tgt).eval (ket (Function.update x tgt (!x tgt))))
    (a b : ℂ) :
    unitaryEquiv U (a • ket x + b • ket (Function.update x tgt (!x tgt))) =
      (place1 (ryGate φ) tgt).eval (a • ket x + b • ket (Function.update x tgt (!x tgt))) := by
  simp only [PlacedGate.eval, map_add, map_smul, hx, hxf]

private theorem placeCNOT_eval_as_place1 {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt)
    (x : Fin n → Bool) (b : Bool) :
    (placeCNOT ctrl tgt h).eval (ket (Function.update x tgt b)) =
      if x ctrl then (place1 Gate.not tgt).eval (ket (Function.update x tgt b))
      else ket (Function.update x tgt b) := by
  rw [placeCNOT_eval_ket, Function.update_of_ne h, Function.update_self, Function.update_idem]
  cases hx : x ctrl
  · simp
  · simp [place1_not_eval_ket, Function.update_idem]

/-- Exact action of `ucrCircuit` on every computational basis state `ket x`: it applies
`ryGate (α (fun i ↦ x (ctrls i)))` to wire `tgt` and leaves all other wires untouched. -/
theorem ucrCircuit_eval_ket {n : ℕ} (tgt : Fin n) :
    ∀ {k : ℕ} (ctrls : Fin (k + 1) → Fin n) (hdisj : ∀ i, ctrls i ≠ tgt)
      (α : (Fin (k + 1) → Bool) → ℝ) (x : Fin n → Bool),
      Circuit.eval (ucrCircuit tgt ctrls hdisj α) (ket x) =
        (place1 (ryGate (α (fun i ↦ x (ctrls i)))) tgt).eval (ket x)
  | 0, ctrls, hdisj, α, x => by
      let a₀ := α (fun _ ↦ false)
      let a₁ := α (fun _ ↦ true)
      have hsub : ∀ b : Bool,
          (placeCNOT (ctrls 0) tgt (hdisj 0)).eval (ket (Function.update x tgt b)) =
            if x (ctrls 0) then (place1 Gate.not tgt).eval (ket (Function.update x tgt b))
            else ket (Function.update x tgt b) :=
        placeCNOT_eval_as_place1 (ctrls 0) tgt (hdisj 0) x
      have hupd : Function.update x tgt (x tgt) = x := by
        funext j; by_cases hj : j = tgt <;> simp [hj]
      have hCNOT_on : ∀ v : ℂ × ℂ,
          (placeCNOT (ctrls 0) tgt (hdisj 0)).eval
              (v.1 • ket x + v.2 • ket (Function.update x tgt (!x tgt))) =
            if x (ctrls 0) then
              (place1 Gate.not tgt).eval (v.1 • ket x + v.2 • ket (Function.update x tgt (!x tgt)))
            else v.1 • ket x + v.2 • ket (Function.update x tgt (!x tgt)) := by
        intro ⟨v₁, v₂⟩
        have h1 := hsub (x tgt)
        have h2 := hsub (!x tgt)
        rw [hupd] at h1
        cases hx0 : x (ctrls 0) <;>
          (simp only [hx0, Bool.false_eq_true, ↓reduceIte, PlacedGate.eval, map_add, map_smul]
            at h1 h2 ⊢; rw [h1, h2])
      have hstep :
          Circuit.eval (ucrCircuit tgt ctrls hdisj α) (ket x) =
            if x (ctrls 0) then
              (place1 (Gate.not * ryGate ((a₀ - a₁) / 2) * Gate.not *
                ryGate ((a₀ + a₁) / 2)) tgt).eval (ket x)
            else
              (place1 (ryGate ((a₀ - a₁) / 2) * ryGate ((a₀ + a₁) / 2)) tgt).eval (ket x) := by
        simp only [ucrCircuit, ucrBody, List.cons_append, List.nil_append, Circuit.eval_cons,
          Circuit.eval_nil, Fin.last_zero]
        have hry1 := place1_ryGate_eval_ket ((a₀ + a₁) / 2) tgt x
        rw [hry1]
        have h1 := hCNOT_on (Real.cos (((a₀ + a₁) / 2) / 2),
          if x tgt then -(Real.sin (((a₀ + a₁) / 2) / 2) : ℂ)
          else (Real.sin (((a₀ + a₁) / 2) / 2) : ℂ))
        rw [h1]
        cases hx0 : x (ctrls 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hry1]
          have hry2 : (place1 (ryGate ((a₀ - a₁) / 2)) tgt).eval
                ((place1 (ryGate ((a₀ + a₁) / 2)) tgt).eval (ket x)) =
              (place1 (ryGate ((a₀ - a₁) / 2) * ryGate ((a₀ + a₁) / 2)) tgt).eval (ket x) := by
            simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul]
          rw [hry2, ← ryGate_add, place1_ryGate_eval_ket]
          have h2 := hCNOT_on (Real.cos ((((a₀ - a₁) / 2) + ((a₀ + a₁) / 2)) / 2),
            if x tgt then -(Real.sin ((((a₀ - a₁) / 2) + ((a₀ + a₁) / 2)) / 2) : ℂ)
            else (Real.sin ((((a₀ - a₁) / 2) + ((a₀ + a₁) / 2)) / 2) : ℂ))
          rw [hx0] at h2
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          rw [h2, ← place1_ryGate_eval_ket, ryGate_add]
        · simp only [↓reduceIte]
          rw [← hry1]
          have hcomp : (place1 (ryGate ((a₀ - a₁) / 2)) tgt).eval
                ((place1 Gate.not tgt).eval
                  ((place1 (ryGate ((a₀ + a₁) / 2)) tgt).eval (ket x))) =
              (place1 (ryGate ((a₀ - a₁) / 2) * Gate.not *
                ryGate ((a₀ + a₁) / 2)) tgt).eval (ket x) := by
            simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul, mul_assoc]
          rw [hcomp]
          have hcomb :
              (place1 (ryGate ((a₀ - a₁) / 2) * Gate.not * ryGate ((a₀ + a₁) / 2)) tgt).eval
                  (ket x) =
                (place1 Gate.not tgt).eval
                  ((place1 (ryGate (-((a₀ - a₁) / 2) + ((a₀ + a₁) / 2))) tgt).eval (ket x)) := by
            simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul, ryGate_add,
              ← not_mul_ryGate_mul_not]
            refine congrArg (fun g ↦ (place1 g tgt).eval (ket x)) ?_
            calc
              ryGate ((a₀ - a₁) / 2) * Gate.not * ryGate ((a₀ + a₁) / 2)
                  = 1 * ryGate ((a₀ - a₁) / 2) * Gate.not * ryGate ((a₀ + a₁) / 2) := by
                    rw [one_mul]
              _ = Gate.not * Gate.not * ryGate ((a₀ - a₁) / 2) * Gate.not *
                    ryGate ((a₀ + a₁) / 2) := by rw [not_mul_not]
              _ = Gate.not * (Gate.not * ryGate ((a₀ - a₁) / 2) * Gate.not *
                    ryGate ((a₀ + a₁) / 2)) := by simp [mul_assoc]
          rw [hcomb, place1_ryGate_eval_ket]
          have hnot_comb :
              (place1 Gate.not tgt).eval
                ((Real.cos ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ) • ket x +
                  (if x tgt then -(Real.sin ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ)
                    else (Real.sin ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ)) •
                    ket (Function.update x tgt (!x tgt))) =
              (if x tgt then -(Real.sin ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ)
                else (Real.sin ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ)) • ket x +
                (Real.cos ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ) •
                  ket (Function.update x tgt (!x tgt)) := by
            simp only [PlacedGate.eval, map_add, map_smul]
            have h1 := place1_not_eval_ket tgt x
            have h2 := place1_not_eval_ket tgt (Function.update x tgt (!x tgt))
            simp only [Function.update_self, Bool.not_not, Function.update_idem, hupd] at h2
            simp only [PlacedGate.eval] at h1 h2
            rw [h1, h2, add_comm]
          rw [hnot_comb]
          have h2 := hCNOT_on
            (if x tgt then -(Real.sin ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ)
              else (Real.sin ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2) : ℂ),
             Real.cos ((-((a₀ - a₁) / 2) + (a₀ + a₁) / 2) / 2))
          rw [hx0] at h2
          simp only [↓reduceIte] at h2
          rw [h2, ← hnot_comb, ← place1_ryGate_eval_ket, ← hcomb]
          simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul, mul_assoc]
      rw [hstep]
      have harg : (fun i : Fin 1 ↦ x (ctrls i)) = fun _ ↦ x (ctrls 0) :=
        funext fun i ↦ by rw [Fin.eq_zero i]
      rw [harg]
      cases hx0 : x (ctrls 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, ← ryGate_add]
        have hsum : (a₀ - a₁) / 2 + (a₀ + a₁) / 2 = a₀ := by ring
        rw [hsum]
      · simp only [↓reduceIte, not_mul_ryGate_mul_not, ← ryGate_add]
        have hsum : -((a₀ - a₁) / 2) + (a₀ + a₁) / 2 = a₁ := by ring
        rw [hsum]
  | k + 1, ctrls, hdisj, α, x => by
      let ctrls' : Fin (k + 1) → Fin n := fun i ↦ ctrls i.castSucc
      let hdisj' : ∀ i, ctrls' i ≠ tgt := fun i ↦ hdisj i.castSucc
      let cPrev : Fin n := ctrls' (Fin.last k)
      let hPrev : cPrev ≠ tgt := hdisj' (Fin.last k)
      let cLast : Fin n := ctrls (Fin.last (k + 1))
      let hLast : cLast ≠ tgt := hdisj (Fin.last (k + 1))
      let β : (Fin (k + 1) → Bool) → ℝ := fun y ↦ (α (Fin.snoc y false) + α (Fin.snoc y true)) / 2
      let γ : (Fin (k + 1) → Bool) → ℝ := fun y ↦ (α (Fin.snoc y false) - α (Fin.snoc y true)) / 2
      have hmat :
          Circuit.matrix (ucrCircuit tgt ctrls hdisj α) =
            (placeCNOT cLast tgt hLast).matrix *
              (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y)))⁻¹ *
              (placeCNOT cLast tgt hLast).matrix *
              Circuit.matrix (ucrCircuit tgt ctrls' hdisj' β) := by
        have htrip := placeCNOT_triple_eq_middle cPrev cLast tgt hPrev hLast
        simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] at htrip
        have hdag :
            (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y)))⁻¹ =
              Circuit.matrix (circuitDagger (ucrBody tgt ctrls' hdisj' (fun y ↦ -γ y))) *
                (placeCNOT cPrev tgt hPrev).matrix := by
          rw [← circuitDagger_matrix, ucrCircuit, circuitDagger_append,
            circuitDagger_singleton_placeCNOT, Circuit.matrix_append,
            Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
        have hbeta :
            Circuit.matrix (ucrCircuit tgt ctrls' hdisj' β) =
              (placeCNOT cPrev tgt hPrev).matrix *
                Circuit.matrix (ucrBody tgt ctrls' hdisj' β) := by
          simp only [ucrCircuit, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
            one_mul, cPrev]
        rw [hdag, hbeta]
        conv_lhs =>
          simp only [ucrCircuit, ucrBody, Circuit.matrix_append, Circuit.matrix_cons,
            Circuit.matrix_nil, one_mul]
        calc
          (placeCNOT cLast tgt hLast).matrix *
              ((circuitDagger (ucrBody tgt ctrls' hdisj' fun y ↦ -γ y)).matrix *
                ((placeCNOT cLast tgt hLast).matrix *
                  (ucrBody tgt ctrls' hdisj' β).matrix))
              = (placeCNOT cLast tgt hLast).matrix *
                  ((circuitDagger (ucrBody tgt ctrls' hdisj' fun y ↦ -γ y)).matrix *
                    (((placeCNOT cPrev tgt hPrev).matrix * (placeCNOT cLast tgt hLast).matrix *
                        (placeCNOT cPrev tgt hPrev).matrix) *
                      (ucrBody tgt ctrls' hdisj' β).matrix)) := by rw [htrip]
          _ = (placeCNOT cLast tgt hLast).matrix *
                ((circuitDagger (ucrBody tgt ctrls' hdisj' fun y ↦ -γ y)).matrix *
                  (placeCNOT cPrev tgt hPrev).matrix) *
                (placeCNOT cLast tgt hLast).matrix *
                ((placeCNOT cPrev tgt hPrev).matrix *
                  (ucrBody tgt ctrls' hdisj' β).matrix) := by simp only [mul_assoc]
      have hInv : ∀ z : Fin n → Bool,
          unitaryEquiv (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y)))⁻¹ (ket z) =
            (place1 (ryGate (γ (fun i ↦ z (ctrls' i)))) tgt).eval (ket z) := by
        intro z
        apply (unitaryEquiv
          (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y)))).injective
        rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one]
        change ket z =
          Circuit.eval (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y))
            ((place1 (ryGate (γ (fun i ↦ z (ctrls' i)))) tgt).eval (ket z))
        rw [place1_ryGate_eval_ket]
        have hsame : (fun i : Fin (k + 1) ↦ Function.update z tgt (!z tgt) (ctrls' i)) =
            fun i ↦ z (ctrls' i) := funext fun i ↦ Function.update_of_ne (hdisj' i) (!z tgt) z
        have hact := eval_on_subspace_of_eval_ket
          (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y))) tgt
          (-γ (fun i ↦ z (ctrls' i))) z
          (ucrCircuit_eval_ket tgt ctrls' hdisj' (fun y ↦ -γ y) z)
          (by
            have h := ucrCircuit_eval_ket tgt ctrls' hdisj' (fun y ↦ -γ y)
              (Function.update z tgt (!z tgt))
            rw [hsame] at h
            exact h)
          (Real.cos (γ (fun i ↦ z (ctrls' i)) / 2))
          (if z tgt then -(Real.sin (γ (fun i ↦ z (ctrls' i)) / 2) : ℂ)
            else (Real.sin (γ (fun i ↦ z (ctrls' i)) / 2) : ℂ))
        change ket z =
          unitaryEquiv (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y))) _
        rw [hact, ← place1_ryGate_eval_ket]
        simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul, ← ryGate_add,
          neg_add_cancel, ryGate_zero, place1_matrix_one, unitaryEquiv_one]
      let y : Fin (k + 1) → Bool := fun i ↦ x (ctrls' i)
      have hupd : Function.update x tgt (x tgt) = x := by
        funext j; by_cases hj : j = tgt <;> simp [hj]
      have hsame_y : (fun i : Fin (k + 1) ↦ Function.update x tgt (!x tgt) (ctrls' i)) = y :=
        funext fun i ↦ Function.update_of_ne (hdisj' i) (!x tgt) x
      have hCNOT_on : ∀ a b : ℂ,
          (placeCNOT cLast tgt hLast).eval (a • ket x + b • ket (Function.update x tgt (!x tgt))) =
            if x cLast then
              (place1 Gate.not tgt).eval (a • ket x + b • ket (Function.update x tgt (!x tgt)))
            else a • ket x + b • ket (Function.update x tgt (!x tgt)) := by
        intro a b
        have h1 := placeCNOT_eval_as_place1 cLast tgt hLast x (x tgt)
        have h2 := placeCNOT_eval_as_place1 cLast tgt hLast x (!x tgt)
        rw [hupd] at h1
        cases hxL : x cLast <;>
          (simp only [hxL, Bool.false_eq_true, ↓reduceIte, PlacedGate.eval, map_add, map_smul]
            at h1 h2 ⊢; rw [h1, h2])
      have hInv_on : ∀ a b : ℂ,
          unitaryEquiv (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y)))⁻¹
              (a • ket x + b • ket (Function.update x tgt (!x tgt))) =
            (place1 (ryGate (γ y)) tgt).eval
              (a • ket x + b • ket (Function.update x tgt (!x tgt))) := by
        intro a b
        exact eval_on_subspace_of_eval_ket _ tgt (γ y) x (hInv x)
          (by simpa only [hsame_y] using hInv (Function.update x tgt (!x tgt))) a b
      have hnot_comb : ∀ a b : ℂ,
          (place1 Gate.not tgt).eval (a • ket x + b • ket (Function.update x tgt (!x tgt))) =
            b • ket x + a • ket (Function.update x tgt (!x tgt)) := by
        intro a b
        have h1 := place1_not_eval_ket tgt x
        have h2 := place1_not_eval_ket tgt (Function.update x tgt (!x tgt))
        simp only [Function.update_self, Bool.not_not, Function.update_idem, hupd] at h2
        simp only [PlacedGate.eval, map_add, map_smul] at h1 h2 ⊢
        rw [h1, h2, add_comm]
      have hstep :
          Circuit.eval (ucrCircuit tgt ctrls hdisj α) (ket x) =
            if x cLast then
              (place1 (Gate.not * ryGate (γ y) * Gate.not * ryGate (β y)) tgt).eval (ket x)
            else
              (place1 (ryGate (γ y) * ryGate (β y)) tgt).eval (ket x) := by
        rw [Circuit.eval, hmat]
        simp only [unitaryEquiv_mul]
        change (placeCNOT cLast tgt hLast).eval
          (unitaryEquiv (Circuit.matrix (ucrCircuit tgt ctrls' hdisj' (fun y ↦ -γ y)))⁻¹
            ((placeCNOT cLast tgt hLast).eval
              (Circuit.eval (ucrCircuit tgt ctrls' hdisj' β) (ket x)))) = _
        rw [ucrCircuit_eval_ket tgt ctrls' hdisj' β x, place1_ryGate_eval_ket, hCNOT_on]
        cases hxL : x cLast
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hInv_on, ← place1_ryGate_eval_ket]
          have hcomp : (place1 (ryGate (γ y)) tgt).eval
                ((place1 (ryGate (β y)) tgt).eval (ket x)) =
              (place1 (ryGate (γ y + β y)) tgt).eval (ket x) := by
            simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul, ← ryGate_add]
          rw [hcomp, place1_ryGate_eval_ket, hCNOT_on]
          simp only [hxL, Bool.false_eq_true, ↓reduceIte, ← place1_ryGate_eval_ket, ryGate_add]
        · simp only [↓reduceIte]
          rw [hnot_comb, hInv_on, ← hnot_comb, ← place1_ryGate_eval_ket]
          have hcomp :
              (place1 (ryGate (γ y)) tgt).eval
                ((place1 Gate.not tgt).eval ((place1 (ryGate (β y)) tgt).eval (ket x))) =
              (place1 Gate.not tgt).eval ((place1 (ryGate (-γ y + β y)) tgt).eval (ket x)) := by
            simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul, ryGate_add,
              ← not_mul_ryGate_mul_not]
            refine congrArg (fun g ↦ (place1 g tgt).eval (ket x)) ?_
            calc
              ryGate (γ y) * (Gate.not * ryGate (β y))
                  = 1 * ryGate (γ y) * Gate.not * ryGate (β y) := by simp [mul_assoc]
              _ = Gate.not * Gate.not * ryGate (γ y) * Gate.not * ryGate (β y) := by
                    rw [not_mul_not]
              _ = Gate.not * (Gate.not * ryGate (γ y) * Gate.not * ryGate (β y)) := by
                    simp [mul_assoc]
          rw [hcomp, place1_ryGate_eval_ket, hnot_comb, hCNOT_on]
          simp only [hxL, ↓reduceIte]
          rw [← hnot_comb, ← place1_ryGate_eval_ket, ← hcomp]
          simp only [PlacedGate.eval, ← unitaryEquiv_mul, place1_matrix_mul, mul_assoc]
      rw [hstep]
      have hsnoc : Fin.snoc y (x cLast) = fun i ↦ x (ctrls i) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [cLast]
        · intro j; simp [y, ctrls']
      rw [← hsnoc]
      cases hxL : x cLast
      · simp only [Bool.false_eq_true, ↓reduceIte, ← ryGate_add]
        have hsum : γ y + β y = α (Fin.snoc y false) := by dsimp [β, γ]; ring
        rw [hsum]
      · simp only [↓reduceIte, not_mul_ryGate_mul_not, ← ryGate_add]
        have hsum : -γ y + β y = α (Fin.snoc y true) := by dsimp [β, γ]; ring
        rw [hsum]

/-- Explicit `2 ^ (k + 1)`-CNOT decomposition of `multiControlledRY` (`main.tex:431, 442`) for
`k + 1` controls `ctrls` disjoint from target `tgt`. -/
noncomputable def multiControlledRYCircuit {n k : ℕ} (ctrls : Fin (k + 1) → Fin n)
    (tgt : Fin n) (hdisj : ∀ i, ctrls i ≠ tgt) (φ : ℝ) : Circuit n :=
  ucrCircuit tgt ctrls hdisj (fun y ↦ if ∀ i, y i = true then φ else 0)

theorem cnotCount_multiControlledRYCircuit {n k : ℕ} (ctrls : Fin (k + 1) → Fin n)
    (tgt : Fin n) (hdisj : ∀ i, ctrls i ≠ tgt) (φ : ℝ) :
    cnotCount (multiControlledRYCircuit ctrls tgt hdisj φ) = 2 ^ (k + 1) :=
  cnotCount_ucrCircuit tgt ctrls hdisj _

theorem isSingleQubitOrCNOT_multiControlledRYCircuit {n k : ℕ} (ctrls : Fin (k + 1) → Fin n)
    (tgt : Fin n) (hdisj : ∀ i, ctrls i ≠ tgt) (φ : ℝ) :
    IsSingleQubitOrCNOTCircuit (multiControlledRYCircuit ctrls tgt hdisj φ) :=
  isSingleQubitOrCNOT_ucrCircuit tgt ctrls hdisj _

/-- Exactness of `multiControlledRYCircuit`: its circuit matrix equals
`multiControlledRY (Finset.univ.image ctrls) tgt _ φ`. -/
theorem multiControlledRYCircuit_matrix {n k : ℕ} (ctrls : Fin (k + 1) → Fin n)
    (tgt : Fin n) (hdisj : ∀ i, ctrls i ≠ tgt) (φ : ℝ) :
    Circuit.matrix (multiControlledRYCircuit ctrls tgt hdisj φ) =
      multiControlledRY (Finset.univ.image ctrls) tgt
        (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨i, hi⟩
          exact hdisj i hi) φ := by
  apply unitaryGroup_eq_of_eval_ket
  intro x
  change Circuit.eval (multiControlledRYCircuit ctrls tgt hdisj φ) (ket x) = _
  rw [multiControlledRYCircuit, ucrCircuit_eval_ket]
  have hall_iff : (∀ i : Fin (k + 1), x (ctrls i) = true) ↔
      ∀ c ∈ Finset.univ.image ctrls, x c = true :=
    ⟨fun h c hc ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; exact h i,
      fun h i ↦ h (ctrls i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  by_cases hall : ∀ i : Fin (k + 1), x (ctrls i) = true
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hall hn, place1_ryGate_eval_ket,
      multiControlledRY_eval_ket_of_all _ _ _ _ (hall_iff.mp hall)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall, ryGate_zero,
      multiControlledRY_eval_ket_of_not_all _ _ _ _ (fun h ↦ hall (hall_iff.mpr h))]
    simp [PlacedGate.eval, place1_matrix_one]

/-! ### Full proposed `m`-excitation circuit (`main.tex:376, 429`) -/

/-- Enumeration of the `m` odd-indexed control qubits `{q_1, q_3, …, q_{2m-1}}` for `m ≥ 1`. -/
def oddQubitsFun (m : ℕ) (hm : 1 ≤ m) : Fin ((m - 1) + 1) → Fin (2 * m) :=
  fun i ↦ ⟨2 * i.1 + 1, by omega⟩

theorem oddQubitsFun_ne_zero {m : ℕ} (hm : 1 ≤ m) (i : Fin ((m - 1) + 1)) :
    oddQubitsFun m hm i ≠ ⟨0, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp [oddQubitsFun] at hv

theorem image_oddQubitsFun (m : ℕ) (hm : 1 ≤ m) :
    Finset.univ.image (oddQubitsFun m hm) = oddQubits m := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, oddQubitsFun, mem_oddQubits_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.1, by omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j.1, by omega⟩, rfl⟩

/-- **Complete single-qubit-plus-CNOT circuit for the proposed `m`-excitation unitary**
(`main.tex:376, 429, 431`):
`U_m ++ multiControlledRYCircuit(oddQubits, q_0, -2θ) ++ U_m†`. -/
noncomputable def proposedFullCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) : Circuit (2 * m) :=
  basisTransformCircuit m hm ++
    multiControlledRYCircuit (oddQubitsFun m hm) ⟨0, by omega⟩ (oddQubitsFun_ne_zero hm) (-2 * θ) ++
    circuitDagger (basisTransformCircuit m hm)

theorem isSingleQubitOrCNOT_proposedFullCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    IsSingleQubitOrCNOTCircuit (proposedFullCircuit m hm θ) :=
  isSingleQubitOrCNOT_append
    (isSingleQubitOrCNOT_append (isSingleQubitOrCNOT_basisTransformCircuit m hm)
      (isSingleQubitOrCNOT_multiControlledRYCircuit _ _ _ _))
    (isSingleQubitOrCNOT_dagger (isSingleQubitOrCNOT_basisTransformCircuit m hm))

/-- **Exact CNOT count of `proposedFullCircuit`** (`main.tex:429, 431`):
`cnotCount = (8 * m - 6) + 2 ^ m`. -/
theorem cnotCount_proposedFullCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    cnotCount (proposedFullCircuit m hm θ) = (8 * m - 6) + 2 ^ m := by
  simp only [proposedFullCircuit, cnotCount_append, cnotCount_basisTransformCircuit,
    cnotCount_multiControlledRYCircuit, cnotCount_dagger]
  have hsub : (m - 1) + 1 = m := by omega
  rw [hsub]
  omega

/-- `proposedFullCircuit m hm θ` realizes `proposedUnitary m hm θ` exactly. -/
theorem proposedFullCircuit_matrix (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    Circuit.matrix (proposedFullCircuit m hm θ) = proposedUnitary m hm θ := by
  rw [proposedUnitary_eq, proposedFullCircuit, Circuit.matrix_append, Circuit.matrix_append,
    circuitDagger_matrix, multiControlledRYCircuit_matrix, ← mul_assoc]
  congr 2
  apply Subtype.ext
  ext y x
  simp only [multiControlledRY_apply, image_oddQubitsFun]

/-- **End-to-end circuit correctness on `physicalSubspace m`**: for every `m ≥ 1`, `θ : ℝ`, and
`ψ ∈ physicalSubspace m`, evaluating `proposedFullCircuit m hm θ` produces the exact
`m`-excitation rotation `excitationUnitary m θ` with `(8 * m - 6) + 2 ^ m` CNOT gates. -/
theorem proposedFullCircuit_eval_eq_on_physicalSubspace {m : ℕ} (hm : 1 ≤ m) (θ : ℝ)
    {ψ : Qubits (2 * m)} (hψ : ψ ∈ physicalSubspace m) :
    Circuit.eval (proposedFullCircuit m hm θ) ψ = unitaryEquiv (excitationUnitary m θ) ψ := by
  rw [Circuit.eval, proposedFullCircuit_matrix]
  exact proposedUnitary_eval_eq_on_physicalSubspace hm θ hψ

/-! ### Complete Givens-rotation circuit (`main.tex:364-367, 429`, eq. `eq:U_decomp`) -/

/-- Fan-out of `2 * m - 1` CNOT gates `CX(q_0, q_1), …, CX(q_0, q_{2m-1})`. -/
noncomputable def givensCNOTFanout (m : ℕ) (hm : 1 ≤ m) :
    (r : ℕ) → r ≤ 2 * m - 1 → Circuit (2 * m)
  | 0, _ => []
  | r + 1, hr =>
      givensCNOTFanout m hm r (by omega) ++
        [placeCNOT ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by intro h; simp [Fin.ext_iff] at h)]

/-- Single-qubit `X` flips on the even qubits `q_2, q_4, …, q_{2m-2}` (`0` CNOT gates). -/
noncomputable def givensEvenFlips (m : ℕ) : (r : ℕ) → r ≤ m - 1 → Circuit (2 * m)
  | 0, _ => []
  | r + 1, hr =>
      givensEvenFlips m r (by omega) ++ [place1 Gate.not ⟨2 * (r + 1), by omega⟩]

/-- Basis-transformation circuit `U_m^{\text{Givens}}` (`main.tex:364-367`): `2 * m - 1` CNOT gates
mapping `|g_m⟩ ↦ |1⋯1⟩` and `|e_m⟩ ↦ |1⋯10⟩` bijectively on the entire `4^m`-dimensional Hilbert
space. -/
noncomputable def givensBasisCircuit (m : ℕ) (hm : 1 ≤ m) : Circuit (2 * m) :=
  givensCNOTFanout m hm (2 * m - 1) le_rfl ++ givensEvenFlips m (m - 1) le_rfl

private theorem cnotCount_givensCNOTFanout (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ 2 * m - 1) :
    cnotCount (givensCNOTFanout m hm r hr) = r := by
  induction r with
  | zero => simp [givensCNOTFanout]
  | succ r ih => simp [givensCNOTFanout, ih (by omega)]

private theorem cnotCount_givensEvenFlips (m : ℕ) (r : ℕ) (hr : r ≤ m - 1) :
    cnotCount (givensEvenFlips m r hr) = 0 := by
  induction r with
  | zero => simp [givensEvenFlips]
  | succ r ih => simp [givensEvenFlips, ih (by omega)]

/-- Exact CNOT count of `givensBasisCircuit`: `2 * m - 1` (`main.tex:367`). -/
theorem cnotCount_givensBasisCircuit (m : ℕ) (hm : 1 ≤ m) :
    cnotCount (givensBasisCircuit m hm) = 2 * m - 1 := by
  simp [givensBasisCircuit, cnotCount_givensCNOTFanout, cnotCount_givensEvenFlips]

private theorem isSingleQubitOrCNOT_givensCNOTFanout (m : ℕ) (hm : 1 ≤ m)
    (r : ℕ) (hr : r ≤ 2 * m - 1) :
    IsSingleQubitOrCNOTCircuit (givensCNOTFanout m hm r hr) := by
  induction r with
  | zero => exact isSingleQubitOrCNOT_nil
  | succ r ih =>
      exact isSingleQubitOrCNOT_append (ih (by omega))
        (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_placeCNOT _ _ _) isSingleQubitOrCNOT_nil)

private theorem isSingleQubitOrCNOT_givensEvenFlips (m : ℕ) (r : ℕ) (hr : r ≤ m - 1) :
    IsSingleQubitOrCNOTCircuit (givensEvenFlips m r hr) := by
  induction r with
  | zero => exact isSingleQubitOrCNOT_nil
  | succ r ih =>
      exact isSingleQubitOrCNOT_append (ih (by omega))
        (isSingleQubitOrCNOT_cons (isSingleQubitOrCNOT_place1 _ _) isSingleQubitOrCNOT_nil)

theorem isSingleQubitOrCNOT_givensBasisCircuit (m : ℕ) (hm : 1 ≤ m) :
    IsSingleQubitOrCNOTCircuit (givensBasisCircuit m hm) :=
  isSingleQubitOrCNOT_append (isSingleQubitOrCNOT_givensCNOTFanout m hm _ _)
    (isSingleQubitOrCNOT_givensEvenFlips m _ _)

private theorem givensCNOTFanout_eval_ket (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ 2 * m - 1)
    (x : Fin (2 * m) → Bool) :
    Circuit.eval (givensCNOTFanout m hm r hr) (ket x) =
      ket (fun k ↦ if 1 ≤ k.1 ∧ k.1 ≤ r then x k ^^ x ⟨0, by omega⟩ else x k) := by
  induction r with
  | zero =>
      simp only [givensCNOTFanout, Circuit.eval_nil]
      congr 1
      funext k
      exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  | succ r ih =>
      rw [givensCNOTFanout, Circuit.eval_append, ih (by omega), Circuit.eval_cons,
        Circuit.eval_nil, placeCNOT_eval_ket]
      congr 1
      funext k
      have h0 : (if (1 : ℕ) ≤ 0 ∧ 0 ≤ r then x ⟨0, by omega⟩ ^^ x ⟨0, by omega⟩
          else x ⟨0, by omega⟩) = x ⟨0, by omega⟩ := by simp
      have hr1 : (if 1 ≤ r + 1 ∧ r + 1 ≤ r then x ⟨r + 1, by omega⟩ ^^ x ⟨0, by omega⟩
          else x ⟨r + 1, by omega⟩) = x ⟨r + 1, by omega⟩ :=
        ite_eq_right_iff.mpr fun h ↦ by omega
      by_cases hk : k = ⟨r + 1, by omega⟩
      · subst hk
        simp only [Function.update_self, h0, hr1]
        have hcond : 1 ≤ r + 1 ∧ r + 1 ≤ r + 1 := by omega
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn]
      · rw [Function.update_of_ne hk]
        have hkval : k.1 ≠ r + 1 := fun h ↦ hk (Fin.ext h)
        have hiff : (1 ≤ k.1 ∧ k.1 ≤ r) ↔ (1 ≤ k.1 ∧ k.1 ≤ r + 1) := by omega
        exact if_congr hiff rfl rfl

private theorem givensEvenFlips_eval_ket (m : ℕ) (r : ℕ) (hr : r ≤ m - 1)
    (x : Fin (2 * m) → Bool) :
    Circuit.eval (givensEvenFlips m r hr) (ket x) =
      ket (fun k ↦ if k.1 % 2 = 0 ∧ 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r then !x k else x k) := by
  induction r with
  | zero =>
      simp only [givensEvenFlips, Circuit.eval_nil]
      congr 1
      funext k
      exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  | succ r ih =>
      rw [givensEvenFlips, Circuit.eval_append, ih (by omega), Circuit.eval_cons,
        Circuit.eval_nil, place1_not_eval_ket]
      congr 1
      funext k
      by_cases hk : k = ⟨2 * (r + 1), by omega⟩
      · subst hk
        have hprev : ¬ ((2 * (r + 1)) % 2 = 0 ∧ 1 ≤ (2 * (r + 1)) / 2 ∧
            (2 * (r + 1)) / 2 ≤ r) := by omega
        have hnow : (2 * (r + 1)) % 2 = 0 ∧ 1 ≤ (2 * (r + 1)) / 2 ∧
            (2 * (r + 1)) / 2 ≤ r + 1 := by omega
        simp only [Function.update_self]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hprev,
          ite_eq_left_iff.mpr fun hn ↦ absurd hnow hn]
      · rw [Function.update_of_ne hk]
        have hkval : k.1 ≠ 2 * (r + 1) := fun h ↦ hk (Fin.ext h)
        have hiff : (k.1 % 2 = 0 ∧ 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r) ↔
            (k.1 % 2 = 0 ∧ 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ r + 1) := by omega
        exact if_congr hiff rfl rfl

/-- Closed-form bitstring bijection implemented by `givensBasisCircuit m hm`. -/
def givensBasisBits (m : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → Bool) : Fin (2 * m) → Bool :=
  fun k ↦
    if k.1 = 0 then x k
    else if k.1 % 2 = 0 then !(x k ^^ x ⟨0, by omega⟩)
    else x k ^^ x ⟨0, by omega⟩

theorem givensBasisCircuit_eval_ket (m : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → Bool) :
    Circuit.eval (givensBasisCircuit m hm) (ket x) = ket (givensBasisBits m hm x) := by
  rw [givensBasisCircuit, Circuit.eval_append, givensCNOTFanout_eval_ket, givensEvenFlips_eval_ket]
  congr 1
  funext k
  simp only [givensBasisBits]
  by_cases hk0 : k.1 = 0
  · have h1 : ¬ (k.1 % 2 = 0 ∧ 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ m - 1) := by omega
    have h2 : ¬ (1 ≤ k.1 ∧ k.1 ≤ 2 * m - 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_left_iff.mpr fun hn ↦ absurd hk0 hn]
  · have h2 : 1 ≤ k.1 ∧ k.1 ≤ 2 * m - 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    by_cases hpar : k.1 % 2 = 0
    · have h1 : k.1 % 2 = 0 ∧ 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ m - 1 := by omega
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hpar hn]
    · have h1 : ¬ (k.1 % 2 = 0 ∧ 1 ≤ k.1 / 2 ∧ k.1 / 2 ≤ m - 1) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpar]

/-- Enumeration of all `2 * m - 1` non-zero qubits `{q_1, …, q_{2m-1}}` used as controls in the
Givens decomposition `eq:U_decomp` (`main.tex:364`). -/
def nonZeroQubitsFun (m : ℕ) (hm : 1 ≤ m) : Fin ((2 * m - 2) + 1) → Fin (2 * m) :=
  fun i ↦ ⟨i.1 + 1, by omega⟩

theorem nonZeroQubitsFun_ne_zero {m : ℕ} (hm : 1 ≤ m) (i : Fin ((2 * m - 2) + 1)) :
    nonZeroQubitsFun m hm i ≠ ⟨0, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp [nonZeroQubitsFun] at hv

/-- **Complete single-qubit-plus-CNOT circuit for the Givens-rotation decomposition**
(`main.tex:364-367, 429`, eq. `eq:U_decomp`). -/
noncomputable def givensFullCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) : Circuit (2 * m) :=
  givensBasisCircuit m hm ++
    multiControlledRYCircuit (nonZeroQubitsFun m hm) ⟨0, by omega⟩
      (nonZeroQubitsFun_ne_zero hm) (-2 * θ) ++
    circuitDagger (givensBasisCircuit m hm)

theorem isSingleQubitOrCNOT_givensFullCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    IsSingleQubitOrCNOTCircuit (givensFullCircuit m hm θ) :=
  isSingleQubitOrCNOT_append
    (isSingleQubitOrCNOT_append (isSingleQubitOrCNOT_givensBasisCircuit m hm)
      (isSingleQubitOrCNOT_multiControlledRYCircuit _ _ _ _))
    (isSingleQubitOrCNOT_dagger (isSingleQubitOrCNOT_givensBasisCircuit m hm))

/-- **Exact CNOT count of `givensFullCircuit`** (`main.tex:367, 429, 431`):
`cnotCount = 2 * (2 * m - 1) + 2 ^ (2 * m - 1)`. -/
theorem cnotCount_givensFullCircuit (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    cnotCount (givensFullCircuit m hm θ) = 2 * (2 * m - 1) + 2 ^ (2 * m - 1) := by
  simp only [givensFullCircuit, cnotCount_append, cnotCount_givensBasisCircuit,
    cnotCount_multiControlledRYCircuit, cnotCount_dagger]
  have hsub : (2 * m - 2) + 1 = 2 * m - 1 := by omega
  rw [hsub]
  omega

/-- **Global Hilbert-space exactness of `givensFullCircuit`** (`main.tex:364, 369`):
unlike `proposedFullCircuit`, the Givens decomposition equals `excitationUnitary m θ` on the
entire `4^m`-dimensional Hilbert space. -/
theorem givensFullCircuit_matrix (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    Circuit.matrix (givensFullCircuit m hm θ) = excitationUnitary m θ := by
  apply unitaryGroup_eq_of_eval_ket
  intro x
  have hUinv : ∀ φ : Qubits (2 * m),
      unitaryEquiv (Circuit.matrix (givensBasisCircuit m hm))⁻¹
        (Circuit.eval (givensBasisCircuit m hm) φ) = φ := by
    intro φ
    rw [Circuit.eval, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]
  have hG : Circuit.eval (givensBasisCircuit m hm) (groundKet m) = ket (fun _ ↦ true) := by
    rw [groundKet_eq, givensBasisCircuit_eval_ket]
    congr 1
    funext k
    simp only [givensBasisBits, groundBitstring_apply]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hpar : k.1 % 2 = 0 <;> simp [hk0, hpar]
  have hE : Circuit.eval (givensBasisCircuit m hm) (excitedKet m) =
      ket (fun k ↦ decide (k.1 ≠ 0)) := by
    rw [excitedKet_eq, givensBasisCircuit_eval_ket]
    congr 1
    funext k
    simp only [givensBasisBits, excitedBitstring_apply]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hpar : k.1 % 2 = 0
      · simp [hk0, hpar]
      · have hmod : k.1 % 2 = 1 := by omega
        simp [hk0, hmod]
  have hinvG : unitaryEquiv (Circuit.matrix (givensBasisCircuit m hm))⁻¹ (ket (fun _ ↦ true)) =
      groundKet m := by rw [← hG, hUinv]
  have hinvE : unitaryEquiv (Circuit.matrix (givensBasisCircuit m hm))⁻¹
      (ket (fun k ↦ decide (k.1 ≠ 0))) = excitedKet m := by rw [← hE, hUinv]
  have hstep :
      unitaryEquiv (Circuit.matrix (givensFullCircuit m hm θ)) (ket x) =
        unitaryEquiv (Circuit.matrix (givensBasisCircuit m hm))⁻¹
          (unitaryEquiv
            (multiControlledRY (Finset.univ.image (nonZeroQubitsFun m hm)) ⟨0, by omega⟩
              (by
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                rintro ⟨i, hi⟩
                exact nonZeroQubitsFun_ne_zero hm i hi) (-2 * θ))
            (Circuit.eval (givensBasisCircuit m hm) (ket x))) := by
    simp only [givensFullCircuit, Circuit.matrix_append, circuitDagger_matrix,
      multiControlledRYCircuit_matrix, Circuit.eval, unitaryEquiv_mul]
  rw [hstep]
  by_cases hxg : x = groundBitstring m
  · subst hxg
    have hupd : Function.update (fun _ : Fin (2 * m) ↦ true) ⟨0, by omega⟩ false =
        fun k ↦ decide (k.1 ≠ 0) := by
      funext k
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk; simp
      · have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [Function.update_of_ne hk, hk0]
    rw [← groundKet_eq, excitationUnitary_apply_ground hm θ, hG,
      multiControlledRY_eval_ket_of_all _ _ _ _ (fun _ _ ↦ rfl)]
    simp only [show (-2 * θ) / 2 = -θ by ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      neg_neg, Bool.not_true, ↓reduceIte, hupd, map_add, map_smul, hinvG, hinvE]
  · by_cases hxe : x = excitedBitstring m
    · subst hxe
      have hall : ∀ c ∈ Finset.univ.image (nonZeroQubitsFun m hm),
          (fun k : Fin (2 * m) ↦ decide (k.1 ≠ 0)) c = true := by
        intro c hc
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        simp [nonZeroQubitsFun]
      have hupd : Function.update (fun k : Fin (2 * m) ↦ decide (k.1 ≠ 0)) ⟨0, by omega⟩ true =
          fun _ ↦ true := by
        funext k
        by_cases hk : k = ⟨0, by omega⟩
        · subst hk; simp
        · have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
          simp [Function.update_of_ne hk, hk0]
      have hd0 : decide ((⟨0, by omega⟩ : Fin (2 * m)).1 ≠ 0) = false := by simp
      rw [← excitedKet_eq, excitationUnitary_apply_excited hm θ, hE,
        multiControlledRY_eval_ket_of_all _ _ _ _ hall]
      simp only [show (-2 * θ) / 2 = -θ by ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
        hd0, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hupd, map_add, map_smul, map_neg,
        neg_smul, hinvG, hinvE, add_comm]
    · rw [excitationUnitary_apply_ket_of_ne hm θ hxg hxe]
      have hnot : ¬ ∀ c ∈ Finset.univ.image (nonZeroQubitsFun m hm),
          givensBasisBits m hm x c = true := by
        intro hall
        have hval : ∀ k : Fin (2 * m), k.1 ≠ 0 → givensBasisBits m hm x k = true := by
          intro k hk
          exact hall k (Finset.mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by simp [nonZeroQubitsFun]; omega)⟩)
        cases hx0 : x ⟨0, by omega⟩
        · apply hxe
          funext k
          by_cases hk0 : k.1 = 0
          · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hx0]; simp [excitedBitstring_apply]
          · have hv := hval k hk0
            simp only [givensBasisBits, hk0, ↓reduceIte, hx0, Bool.xor_false] at hv
            by_cases hpar : k.1 % 2 = 0
            · simp only [hpar, ↓reduceIte, Bool.not_eq_true'] at hv
              simp [excitedBitstring_apply, hpar, hv]
            · simp only [hpar, ↓reduceIte] at hv
              have hmod : k.1 % 2 = 1 := by omega
              simp [excitedBitstring_apply, hmod, hv]
        · apply hxg
          funext k
          by_cases hk0 : k.1 = 0
          · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hx0]; simp [groundBitstring_apply]
          · have hv := hval k hk0
            simp only [givensBasisBits, hk0, ↓reduceIte, hx0, Bool.xor_true] at hv
            by_cases hpar : k.1 % 2 = 0
            · simp only [hpar, ↓reduceIte, Bool.not_not] at hv
              simp [groundBitstring_apply, hpar, hv]
            · simp only [hpar, ↓reduceIte, Bool.not_eq_true'] at hv
              simp [groundBitstring_apply, hpar, hv]
      rw [givensBasisCircuit_eval_ket,
        multiControlledRY_eval_ket_of_not_all _ _ _ _ hnot, ← givensBasisCircuit_eval_ket, hUinv]

end Papers.arxiv_2412_03955
