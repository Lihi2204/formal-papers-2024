module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10553.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Gate Placements, Circuit Adjoints, and `SU(2)` Algebra (`arXiv:2408.10553`)

Elementary single-qubit and controlled single-qubit gate placements on `Cslib.Quantum.Circuit`,
circuit adjoints (`circuitDagger`), exact `U(2)` / `SU(2)` square roots, and Barenco Lemma 4.3
`A X B X C` factorizations for arbitrary `U ∈ SU(2)`.
-/

public section

namespace Papers.arxiv_2408_10553

open Matrix Complex Cslib.Quantum

/-! ### Elementary gate placements and circuit adjoint -/

section BasicGates

/-- Wire embedding for a single-qubit gate on wire `t`. -/
def oneEmb {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := t
  inj' i j _ := Subsingleton.elim i j

/-- Wire embedding for a two-qubit gate with control wire `c` and target wire `t`. -/
def twoEmb {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n where
  toFun i := if i = 0 then c else t
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Place a single-qubit gate `U : Gate 1` on wire `t`. -/
noncomputable def placeOne {n : ℕ} (U : Gate 1) (t : Fin n) : PlacedGate n :=
  ⟨1, U, oneEmb t⟩

/-- Place a controlled single-qubit gate `C(V)` with control wire `c` and target wire `t`. -/
noncomputable def placeCtrl {n : ℕ} (V : Gate 1) (c t : Fin n) (hct : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.controlled V, twoEmb c t hct⟩

/-- Place a Pauli-`X` gate on wire `t`. -/
noncomputable def placeNot {n : ℕ} (t : Fin n) : PlacedGate n :=
  placeOne Gate.not t

/-- Place a `CNOT` gate with control wire `c` and target wire `t`. -/
noncomputable def placeCnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) : PlacedGate n :=
  placeCtrl Gate.not c t hct

/-- Every single-qubit placement belongs to `elementaryGateSet`. -/
theorem placeOne_mem_elementary {n : ℕ} (U : Gate 1) (t : Fin n) :
    (⟨(placeOne U t).arity, (placeOne U t).gate⟩ : Σ k, Gate k) ∈ elementaryGateSet :=
  (mem_elementaryGateSet_iff _).mpr (Or.inl rfl)

/-- Every controlled single-qubit placement belongs to `elementaryGateSet`. -/
theorem placeCtrl_mem_elementary {n : ℕ} (V : Gate 1) (c t : Fin n) (hct : c ≠ t) :
    (⟨(placeCtrl V c t hct).arity, (placeCtrl V c t hct).gate⟩ : Σ k, Gate k) ∈
      elementaryGateSet :=
  (mem_elementaryGateSet_iff _).mpr (Or.inr ⟨rfl, V, rfl⟩)

/-- Characterization of `placeNot` in terms of `placeOne`. -/
theorem placeNot_eq {n : ℕ} (t : Fin n) : placeNot t = placeOne Gate.not t := by
  unfold placeNot; rfl

/-- Characterization of `placeCnot` in terms of `placeCtrl`. -/
theorem placeCnot_eq {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    placeCnot c t hct = placeCtrl Gate.not c t hct := by
  unfold placeCnot; rfl

/-- Every Pauli-`X` placement belongs to `elementaryGateSet`. -/
theorem placeNot_mem_elementary {n : ℕ} (t : Fin n) :
    (⟨(placeNot t).arity, (placeNot t).gate⟩ : Σ k, Gate k) ∈ elementaryGateSet := by
  rw [placeNot_eq]; exact placeOne_mem_elementary Gate.not t

/-- Every `CNOT` placement belongs to `elementaryGateSet`. -/
theorem placeCnot_mem_elementary {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (⟨(placeCnot c t hct).arity, (placeCnot c t hct).gate⟩ : Σ k, Gate k) ∈ elementaryGateSet := by
  rw [placeCnot_eq]; exact placeCtrl_mem_elementary Gate.not c t hct

/-- Any 1-qubit placed gate equals `placeOne` on its wire `wires 0`. -/
theorem placedGate_eq_placeOne {n : ℕ} (U : Gate 1) (wires : Fin 1 ↪ Fin n) :
    (⟨1, U, wires⟩ : PlacedGate n) = placeOne U (wires 0) := by
  unfold placeOne oneEmb
  cases wires with
  | mk fn hinj =>
    congr 1
    ext i
    fin_cases i
    rfl

/-- Any 2-qubit controlled placed gate equals `placeCtrl` on `(wires 0, wires 1)`. -/
theorem placedGate_eq_placeCtrl {n : ℕ} (V : Gate 1) (wires : Fin 2 ↪ Fin n) :
    (⟨2, Gate.controlled V, wires⟩ : PlacedGate n) =
      placeCtrl V (wires 0) (wires 1) (fun h ↦ absurd (wires.injective h) (by decide)) := by
  unfold placeCtrl twoEmb
  cases wires with
  | mk fn hinj =>
    congr 1
    ext i
    fin_cases i <;> rfl

/-- Explicit action of `placeOne U t` on a computational basis state `|x⟩`. -/
theorem placeOne_eval_ket {n : ℕ} (U : Gate 1) (t : Fin n) (x : Fin n → Bool) :
    (placeOne U t).eval (ket x) =
      ∑ b : Bool, (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x t) •
        ket (Function.update x t b) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j : Fin n, (¬ ∃ _ : Fin 1, t = j) → y j = x j then
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y t) (fun _ ↦ x t) else 0) = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  have hcond : (∀ j : Fin n, (¬ ∃ _ : Fin 1, t = j) → y j = x j) ↔ ∀ j ≠ t, y j = x j := by
    constructor
    · intro h j hj; exact h j (fun ⟨_, ht⟩ ↦ hj ht.symm)
    · intro h j hj; exact h j (fun ht ↦ hj ⟨0, ht.symm⟩)
  rw [if_congr hcond rfl rfl]
  split_ifs with hagree
  · have hy_eq : ∀ b : Bool, (y = Function.update x t b) ↔ b = y t := by
      intro b
      constructor
      · intro h; simpa using (congrFun h t).symm
      · intro h
        ext j
        by_cases hjt : j = t
        · subst hjt; simp [h]
        · simp [Function.update_of_ne hjt, hagree j hjt]
    rw [Fintype.sum_bool]
    cases hyt : y t
    · have htrue : y ≠ Function.update x t true := by
        rw [ne_eq, hy_eq]; simp [hyt]
      have hfalse : y = Function.update x t false := (hy_eq false).mpr hyt.symm
      simp only [htrue, ↓reduceIte, mul_zero, zero_add]
      simp [hfalse]
    · have htrue : y = Function.update x t true := (hy_eq true).mpr hyt.symm
      have hfalse : y ≠ Function.update x t false := by
        rw [ne_eq, hy_eq]; simp [hyt]
      simp only [hfalse, ↓reduceIte, mul_zero, add_zero]
      simp [htrue]
  · symm
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : y ≠ Function.update x t b := by
      intro h
      apply hagree
      intro j hj
      simpa [Function.update_of_ne hj] using congrFun h j
    simp [hne]

/-- Multiplicativity of `placeOne` on the same wire: applying `U` then `V` applies `V * U`. -/
theorem placeOne_eval_placeOne {n : ℕ} (U V : Gate 1) (t : Fin n) (ψ : Qubits n) :
    (placeOne V t).eval ((placeOne U t).eval ψ) = (placeOne (V * U) t).eval ψ := by
  dsimp only [placeOne, PlacedGate.eval, PlacedGate.matrix]
  rw [← unitaryEquiv_mul, ← map_mul]

/-- Placing the identity `Gate 1` acts as the identity. -/
theorem placeOne_one_eval {n : ℕ} (t : Fin n) (ψ : Qubits n) :
    (placeOne 1 t).eval ψ = ψ := by
  dsimp only [placeOne, PlacedGate.eval, PlacedGate.matrix]
  rw [map_one, unitaryEquiv_one]

/-- Action of `placeNot t` on a basis state `|x⟩`: flips bit `t`. -/
theorem placeNot_eval_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placeNot t).eval (ket x) = ket (Function.update x t (!x t)) := by
  rw [placeNot, placeOne_eval_ket, Fintype.sum_bool]
  have hnot : ∀ a b : Bool,
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ b) =
        if a = !b then 1 else 0 := by
    intro a b
    simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  simp only [hnot]
  cases hxt : x t <;> simp

/-- Action of `placeOne Gate.not t` on a basis state `|x⟩`: flips bit `t`. -/
theorem placeOne_not_eval_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (placeOne Gate.not t).eval (ket x) = ket (Function.update x t (!x t)) := by
  rw [← placeNot_eq]
  exact placeNot_eval_ket t x

/-- Action of `placeCtrl V c t hct` on a computational basis state `|x⟩`. -/
theorem placeCtrl_eval_ket {n : ℕ} (V : Gate 1) (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (placeCtrl V c t hct).eval (ket x) =
      if x c = true then (placeOne V t).eval (ket x) else ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hcond : (∀ j : Fin n, (¬ ∃ i : Fin 2, twoEmb c t hct i = j) → y j = x j) ↔
      (∀ j : Fin n, j ≠ c → j ≠ t → y j = x j) := by
    constructor
    · intro h j hjc hjt
      refine h j ?_
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hjc hi.symm
      · exact hjt hi.symm
    · intro h j hj
      exact h j (fun hc ↦ hj ⟨0, hc.symm⟩) (fun ht ↦ hj ⟨1, ht.symm⟩)
  change (if ∀ j : Fin n, (¬ ∃ i : Fin 2, twoEmb c t hct i = j) → y j = x j then
      (Gate.controlled V : Matrix _ _ ℂ) (y ∘ twoEmb c t hct) (x ∘ twoEmb c t hct) else 0) = _
  rw [if_congr hcond rfl rfl, Gate.controlled_apply]
  have h0y : (y ∘ twoEmb c t hct) 0 = y c := rfl
  have h0x : (x ∘ twoEmb c t hct) 0 = x c := rfl
  have h1y : (y ∘ twoEmb c t hct) 1 = y t := rfl
  have h1x : (x ∘ twoEmb c t hct) 1 = x t := rfl
  rw [h0y, h0x, h1y, h1x]
  by_cases hxc : x c = true
  · simp only [hxc, ↓reduceIte]
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    change _ = if ∀ j : Fin n, (¬ ∃ _ : Fin 1, t = j) → y j = x j then
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y t) (fun _ ↦ x t) else 0
    have hcond1 : (∀ j : Fin n, (¬ ∃ _ : Fin 1, t = j) → y j = x j) ↔
        ∀ j : Fin n, j ≠ t → y j = x j := by
      constructor
      · intro h j hj; exact h j (fun ⟨_, ht⟩ ↦ hj ht.symm)
      · intro h j hj; exact h j (fun ht ↦ hj ⟨0, ht.symm⟩)
    rw [if_congr hcond1 rfl rfl]
    by_cases hagree : ∀ j : Fin n, j ≠ t → y j = x j
    · have h1 : ∀ j : Fin n, j ≠ c → j ≠ t → y j = x j := fun j _ hjt ↦ hagree j hjt
      have hyc : y c = true := by rw [hagree c hct, hxc]
      split_ifs; rfl
    · push Not at hagree
      obtain ⟨j₀, hj₀t, hj₀ne⟩ := hagree
      have h2 : ¬ ∀ j : Fin n, j ≠ t → y j = x j := fun h ↦ hj₀ne (h j₀ hj₀t)
      by_cases hj₀c : j₀ = c
      · subst hj₀c
        have hyc : y j₀ ≠ true := by rw [← hxc]; exact hj₀ne
        split_ifs <;> rfl
      · have h1 : ¬ ∀ j : Fin n, j ≠ c → j ≠ t → y j = x j := fun h ↦ hj₀ne (h j₀ hj₀c hj₀t)
        split_ifs; rfl
  · simp only [hxc, Bool.false_eq_true, ↓reduceIte]
    rw [ket_apply]
    have hxcf : x c = false := Bool.eq_false_iff.mpr hxc
    by_cases hyx : y = x
    · subst hyx; simp [hxcf]
    · simp only [hyx, ↓reduceIte]
      split_ifs with h1 hyc hyt
      · exfalso
        apply hyx
        ext j
        by_cases hjc : j = c
        · exact hjc ▸ (hyc.trans hxcf.symm)
        · by_cases hjt : j = t
          · exact hjt ▸ hyt
          · exact h1 j hjc hjt
      · rfl
      · rfl
      · rfl

/-- Action of `placeCnot c t hct` on a computational basis state `|x⟩`. -/
theorem placeCnot_eval_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (placeCnot c t hct).eval (ket x) =
      ket (if x c = true then Function.update x t (!x t) else x) := by
  rw [placeCnot, placeCtrl_eval_ket]
  split_ifs with hxc
  · exact placeNot_eval_ket t x
  · rfl

/-- Adjoint of a single placed gate. -/
noncomputable def placedGateDagger {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, star g.gate, g.wires⟩

/-- Adjoint (inverse) of a quantum circuit, reversing gate order and taking each gate's adjoint. -/
noncomputable def circuitDagger {n : ℕ} (C : Circuit n) : Circuit n :=
  C.reverse.map placedGateDagger

/-- `circuitDagger` preserves circuit length. -/
@[simp]
theorem circuitDagger_length {n : ℕ} (C : Circuit n) : (circuitDagger C).length = C.length := by
  simp [circuitDagger]

private lemma star_gate_controlled (V : Gate 1) :
    star (Gate.controlled V) = Gate.controlled (star V) := by
  ext y x
  change star ((Gate.controlled V : Matrix _ _ ℂ) x y) = _
  rw [Gate.controlled_apply, Gate.controlled_apply]
  by_cases hxy : x 0 = y 0
  · simp only [hxy, ↓reduceIte]
    cases hy0 : y 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : x 1 = y 1
      · simp [h1]
      · simp [h1, Ne.symm h1]
    · simp only [↓reduceIte]
      rfl
  · have hyx : y 0 ≠ x 0 := Ne.symm hxy
    simp [hxy, hyx]

/-- `circuitDagger` preserves `IsElementaryCircuit`. -/
theorem isElementaryCircuit_dagger {n : ℕ} {C : Circuit n} (hC : IsElementaryCircuit C) :
    IsElementaryCircuit (circuitDagger C) := by
  rw [isElementaryCircuit_iff] at hC ⊢
  intro g hg
  simp only [circuitDagger, List.mem_map, List.mem_reverse] at hg
  obtain ⟨⟨arity, gate, wires⟩, hg₀, rfl⟩ := hg
  rw [mem_elementaryGateSet_iff]
  rcases (mem_elementaryGateSet_iff _).mp (hC _ hg₀) with h1 | ⟨h2, V, hV⟩
  · exact Or.inl h1
  · dsimp only at h2 hV
    subst h2
    refine Or.inr ⟨rfl, star V, ?_⟩
    simp only [placedGateDagger]
    have hV' : gate = Gate.controlled V := hV
    rw [hV', star_gate_controlled]

private lemma place_star {k n : ℕ} (A : Fin k ↪ Fin n) (U : Gate k) :
    place A (star U) = star (place A U) := by
  have h1 : place A (star U) * place A U = 1 := by
    rw [← map_mul, (Subtype.ext (Unitary.star_mul_self_of_mem U.2) : star U * U = 1)]
    exact map_one _
  have h2 : place A U * star (place A U) = 1 :=
    Subtype.ext (Unitary.mul_star_self_of_mem (place A U).2)
  calc place A (star U) = place A (star U) * (place A U * star (place A U)) := by
        rw [h2, mul_one]
    _ = (place A (star U) * place A U) * star (place A U) := by rw [mul_assoc]
    _ = star (place A U) := by rw [h1, one_mul]

/-- The unitary matrix of `circuitDagger C` is the adjoint `star (Circuit.matrix C)`. -/
theorem circuitDagger_matrix {n : ℕ} (C : Circuit n) :
    Circuit.matrix (circuitDagger C) = star (Circuit.matrix C) := by
  induction C with
  | nil => simp [circuitDagger]
  | cons g C ih =>
    simp only [circuitDagger, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    rw [← circuitDagger, ih, star_mul]
    congr 1
    exact place_star g.wires g.gate

/-- Applying `circuitDagger C` after `C` restores any state `ψ`. -/
theorem circuitDagger_eval_eval {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    (circuitDagger C).eval (C.eval ψ) = ψ := by
  simp only [Circuit.eval, ← unitaryEquiv_mul, circuitDagger_matrix]
  have h : star (Circuit.matrix C) * Circuit.matrix C = 1 :=
    Subtype.ext (Unitary.star_mul_self_of_mem (Circuit.matrix C).2)
  rw [h, unitaryEquiv_one]

/-- Applying `C` after `circuitDagger C` restores any state `ψ`. -/
theorem eval_circuitDagger_eval {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    C.eval ((circuitDagger C).eval ψ) = ψ := by
  simp only [Circuit.eval, ← unitaryEquiv_mul, circuitDagger_matrix]
  have h : Circuit.matrix C * star (Circuit.matrix C) = 1 :=
    Subtype.ext (Unitary.mul_star_self_of_mem (Circuit.matrix C).2)
  rw [h, unitaryEquiv_one]

end BasicGates

/-! ### Exact `U(2)` and `SU(2)` single-qubit gate algebra -/

section SU2Algebra

/-- View a single-qubit gate `U : Gate 1` as a `Bool × Bool` complex matrix. -/
noncomputable def gate1Matrix (U : Gate 1) : Matrix Bool Bool ℂ :=
  (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix (fun b _ ↦ b) (fun b _ ↦ b)

/-- Construct a `Gate 1` from a unitary `Bool × Bool` matrix. -/
noncomputable def gate1OfMatrix (M : Matrix Bool Bool ℂ) (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    Gate 1 :=
  ⟨M.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr hM⟩

@[simp]
theorem gate1Matrix_ofMatrix (M : Matrix Bool Bool ℂ) (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    gate1Matrix (gate1OfMatrix M hM) = M := by
  ext a b; rfl

theorem gate1Matrix_injective : Function.Injective gate1Matrix := by
  intro U V h
  ext y x
  have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
  have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hy, hx]
  exact congrFun (congrFun h (y 0)) (x 0)

theorem gate1Matrix_mul (U V : Gate 1) :
    gate1Matrix (U * V) = gate1Matrix U * gate1Matrix V := by
  ext a b
  simp only [gate1Matrix, Matrix.submatrix_apply, Submonoid.coe_mul, Matrix.mul_apply]
  let eqv : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  exact (Fintype.sum_equiv eqv.symm _ _ fun z ↦ by
    have hz : z = fun _ ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    conv_lhs => rw [hz]
    rfl)

theorem gate1Matrix_one : gate1Matrix (1 : Gate 1) = 1 := by
  ext a b
  simp only [gate1Matrix, Matrix.submatrix_apply, OneMemClass.coe_one, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩

theorem gate1Matrix_star (U : Gate 1) : gate1Matrix (star U) = star (gate1Matrix U) := by
  ext a b; rfl

theorem gate1Matrix_not :
    gate1Matrix Gate.not = Matrix.of (fun a b : Bool ↦ if a = !b then (1 : ℂ) else 0) := by
  ext a b
  simp only [gate1Matrix, Matrix.submatrix_apply, Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply,
    Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩

/-- A single-qubit gate `U : Gate 1` belongs to `SU(2)` when its `2 × 2` determinant equals `1`. -/
def IsSU2 (U : Gate 1) : Prop :=
  gate1Matrix U false false * gate1Matrix U true true -
    gate1Matrix U false true * gate1Matrix U true false = 1

/-- Construct an `SU(2)` gate directly from `α, β : ℂ` with `‖α‖^2 + ‖β‖^2 = 1`:
`[[α, -star β], [β, star α]]`. -/
noncomputable def su2Gate (α β : ℂ) (h : α * star α + β * star β = 1) : Gate 1 :=
  gate1OfMatrix
    (Matrix.of fun a b : Bool ↦
      match a, b with
      | false, false => α
      | false, true => -star β
      | true, false => β
      | true, true => star α)
    (by
      rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
      cases a <;> cases b <;> simp only [Matrix.star_apply, Matrix.of_apply, star_neg, star_star,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      · simpa [mul_comm, add_comm] using h
      · ring
      · ring
      · simpa [mul_comm, add_comm] using h)

/-- Every `su2Gate` has determinant `1`. -/
theorem isSU2_su2Gate (α β : ℂ) (h : α * star α + β * star β = 1) :
    IsSU2 (su2Gate α β h) := by
  simp only [IsSU2, su2Gate, gate1Matrix_ofMatrix, Matrix.of_apply]
  linear_combination h

/-- `IsSU2` characterization: every `U ∈ SU(2)` has the standard form `[[α, -β*], [β, α*]]`
with `α * α* + β * β* = 1`. -/
theorem isSU2_entries {U : Gate 1} (hU : IsSU2 U) :
    gate1Matrix U true true = star (gate1Matrix U false false) ∧
    gate1Matrix U false true = -star (gate1Matrix U true false) ∧
    gate1Matrix U false false * star (gate1Matrix U false false) +
      gate1Matrix U true false * star (gate1Matrix U true false) = 1 := by
  rw [IsSU2] at hU
  set M := gate1Matrix U
  have hMunit : star M * M = 1 := by
    have hU : star U * U = 1 := Subtype.ext (Unitary.star_mul_self_of_mem U.2)
    rw [← gate1Matrix_star, ← gate1Matrix_mul, hU, gate1Matrix_one]
  let N : Matrix Bool Bool ℂ := Matrix.of fun a b ↦
    match a, b with
    | false, false => M true true
    | false, true => -M false true
    | true, false => -M true false
    | true, true => M false false
  have hMN : M * N = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
    cases a <;> cases b <;> simp only [N, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte]
    · linear_combination hU
    · ring
    · ring
    · linear_combination hU
  have hstar_eq : star M = N := by
    calc star M = star M * (M * N) := by rw [hMN, mul_one]
      _ = (star M * M) * N := by rw [Matrix.mul_assoc]
      _ = N := by rw [hMunit, one_mul]
  have h00 := congrFun (congrFun hstar_eq false) false
  have h10 := congrFun (congrFun hstar_eq true) false
  simp only [Matrix.star_apply, N, Matrix.of_apply] at h00 h10
  have hd : M true true = star (M false false) := h00.symm
  have hb : M false true = -star (M true false) := by
    have := congrArg star h10
    simpa [star_neg, star_star] using this
  refine ⟨hd, hb, ?_⟩
  rw [hd, hb] at hU
  linear_combination hU

private lemma unit_complex_sqrt (z : ℂ) (hz : z * star z = 1) :
    ∃ w : ℂ, w * star w = 1 ∧ w * w = z := by
  have hnorm : ‖z‖ = 1 := by
    have hns : Complex.normSq z = 1 := by
      have := congrArg Complex.re hz
      simpa [Complex.star_def, Complex.mul_conj] using this
    rw [Complex.norm_def, hns, Real.sqrt_one]
  refine ⟨Complex.exp (Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ)), ?_, ?_⟩
  · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, conj_ofReal,
      ← Complex.exp_add]
    have h0 : Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ) +
        -Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  · rw [← Complex.exp_add]
    have hsum : Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ) +
        Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ) = (Complex.arg z : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsum]
    have hpol := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at hpol
    exact hpol

/-- Every gate in `SU(2)` admits a square root in `SU(2)`. -/
theorem exists_sq_eq_of_isSU2 (U : Gate 1) (hU : IsSU2 U) :
    ∃ V : Gate 1, IsSU2 V ∧ V * V = U := by
  obtain ⟨hd, hb, hnorm⟩ := isSU2_entries hU
  set α := gate1Matrix U false false
  set β := gate1Matrix U true false
  by_cases hneg : α = -1
  · have hβ0 : β = 0 := by
      have h1 : β * star β = 0 := by
        rw [hneg] at hnorm
        have : (-1 : ℂ) * star (-1 : ℂ) = 1 := by simp
        linear_combination hnorm - this
      have hns : Complex.normSq β = 0 := by
        have := congrArg Complex.re h1
        simpa [Complex.star_def, Complex.mul_conj] using this
      exact Complex.normSq_eq_zero.mp hns
    have hI : Complex.I * star Complex.I + 0 * star (0 : ℂ) = 1 := by simp
    refine ⟨su2Gate Complex.I 0 hI, isSU2_su2Gate _ _ _, ?_⟩
    apply gate1Matrix_injective
    rw [gate1Matrix_mul]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases a <;> cases b <;>
      simp [su2Gate, gate1Matrix_ofMatrix, hd, hb, α, β] at hneg hβ0 ⊢ <;>
      simp [hneg, hβ0]
  · have hre_gt : -1 < α.re := by
      have hre_le : α.re ^ 2 ≤ 1 := by
        have hns : α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2) = 1 := by
          have := congrArg Complex.re hnorm
          simpa [Complex.star_def, Complex.mul_conj, Complex.normSq_apply, sq] using this
        nlinarith [sq_nonneg α.im, sq_nonneg β.re, sq_nonneg β.im]
      by_contra hle
      push Not at hle
      have hre_eq : α.re = -1 := by nlinarith
      have hns : α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2) = 1 := by
        have := congrArg Complex.re hnorm
        simpa [Complex.star_def, Complex.mul_conj, Complex.normSq_apply, sq] using this
      have him0 : α.im = 0 := by nlinarith [sq_nonneg β.re, sq_nonneg β.im]
      exact hneg (Complex.ext hre_eq (by simpa using him0))
    set s : ℝ := Real.sqrt (2 * (1 + α.re))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 2 * (1 + α.re) := Real.sq_sqrt (by linarith)
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hα_add : α + star α = ((2 * α.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    have hs_star : star (s : ℂ) = (s : ℂ) := by simp
    have hVnorm : ((1 + α) / (s : ℂ)) * star ((1 + α) / (s : ℂ)) +
        (β / (s : ℂ)) * star (β / (s : ℂ)) = 1 := by
      rw [star_div₀, star_div₀, hs_star, star_add, star_one]
      field_simp [hs_ne]
      have h1 : (1 + α) * (1 + star α) + β * star β =
        1 + (α + star α) + (α * star α + β * star β) :=
        by ring
      rw [h1, hnorm, hα_add]
      have hsc : (s : ℂ) * (s : ℂ) = ((2 * (1 + α.re) : ℝ) : ℂ) := by
        rw [← sq, ← Complex.ofReal_pow, hs_sq]
      rw [sq, hsc]
      push_cast
      ring
    refine ⟨su2Gate ((1 + α) / s) (β / s) hVnorm, isSU2_su2Gate _ _ _, ?_⟩
    apply gate1Matrix_injective
    rw [gate1Matrix_mul]
    have hsc : (s : ℂ) * (s : ℂ) = ((2 * (1 + α.re) : ℝ) : ℂ) := by
      rw [← sq, ← Complex.ofReal_pow, hs_sq]
    have hα_quad : (1 + α) * (1 + α) - β * star β = ((2 * (1 + α.re) : ℝ) : ℂ) * α := by
      have hsub : β * star β = 1 - α * star α := by linear_combination hnorm
      rw [hsub]
      calc (1 + α) * (1 + α) - (1 - α * star α)
          = (2 + (α + star α)) * α := by ring
        _ = (2 + ((2 * α.re : ℝ) : ℂ)) * α := by rw [hα_add]
        _ = ((2 * (1 + α.re) : ℝ) : ℂ) * α := by push_cast; ring
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases a <;> cases b <;>
      simp only [su2Gate, gate1Matrix_ofMatrix, Matrix.of_apply, star_div₀, hs_star, star_add,
        star_one]
    · -- (false, false) -> α
      change -(star β / (s : ℂ)) * (β / (s : ℂ)) + (1 + α) / (s : ℂ) * ((1 + α) / (s : ℂ)) = α
      rw [show -(star β / (s : ℂ)) * (β / (s : ℂ)) + (1 + α) / (s : ℂ) * ((1 + α) / (s : ℂ)) =
          ((1 + α) * (1 + α) - β * star β) / ((s : ℂ) * (s : ℂ)) by ring]
      rw [hα_quad, hsc]
      have hne : ((2 * (1 + α.re) : ℝ) : ℂ) ≠ 0 := by
        rw [← hsc]; exact mul_ne_zero hs_ne hs_ne
      exact mul_div_cancel_left₀ α hne
    · -- (false, true) -> -star β
      rw [hb]
      have hnum : (1 + α) * (-star β) + (-star β) * (1 + star α) =
          ((2 * (1 + α.re) : ℝ) : ℂ) * (-star β) := by
        calc (1 + α) * (-star β) + (-star β) * (1 + star α)
            = (2 + (α + star α)) * (-star β) := by ring
          _ = (2 + ((2 * α.re : ℝ) : ℂ)) * (-star β) := by rw [hα_add]
          _ = ((2 * (1 + α.re) : ℝ) : ℂ) * (-star β) := by push_cast; ring
      calc -(star β / (s : ℂ)) * ((1 + star α) / (s : ℂ)) + (1 + α) / (s : ℂ) * -(star β / (s : ℂ))
          = ((1 + α) * (-star β) + (-star β) * (1 + star α)) / ((s : ℂ) * (s : ℂ)) := by ring
        _ = (((2 * (1 + α.re) : ℝ) : ℂ) * (-star β)) / ((2 * (1 + α.re) : ℝ) : ℂ) := by
            rw [hnum, hsc]
        _ = -star β := by
            have hne : ((2 * (1 + α.re) : ℝ) : ℂ) ≠ 0 := by
              rw [← hsc]; exact mul_ne_zero hs_ne hs_ne
            exact mul_div_cancel_left₀ (-star β) hne
    · -- (true, false) -> β
      change (1 + star α) / (s : ℂ) * (β / (s : ℂ)) + β / (s : ℂ) * ((1 + α) / (s : ℂ)) = β
      have hnum : β * (1 + α) + (1 + star α) * β = ((2 * (1 + α.re) : ℝ) : ℂ) * β := by
        calc β * (1 + α) + (1 + star α) * β
            = (2 + (α + star α)) * β := by ring
          _ = (2 + ((2 * α.re : ℝ) : ℂ)) * β := by rw [hα_add]
          _ = ((2 * (1 + α.re) : ℝ) : ℂ) * β := by push_cast; ring
      calc (1 + star α) / (s : ℂ) * (β / (s : ℂ)) + β / (s : ℂ) * ((1 + α) / (s : ℂ))
          = (β * (1 + α) + (1 + star α) * β) / ((s : ℂ) * (s : ℂ)) := by ring
        _ = (((2 * (1 + α.re) : ℝ) : ℂ) * β) / ((2 * (1 + α.re) : ℝ) : ℂ) := by
            rw [hnum, hsc]
        _ = β := by
            have hne : ((2 * (1 + α.re) : ℝ) : ℂ) ≠ 0 := by
              rw [← hsc]; exact mul_ne_zero hs_ne hs_ne
            exact mul_div_cancel_left₀ β hne
    · -- (true, true) -> star α
      rw [hd]
      have hα_quad_conj : (1 + star α) * (1 + star α) - β * star β =
          ((2 * (1 + α.re) : ℝ) : ℂ) * star α := by
        have := congrArg star hα_quad
        simpa [map_sub, map_mul, map_add, map_one, Complex.star_def, mul_comm] using this
      calc (1 + star α) / (s : ℂ) * ((1 + star α) / (s : ℂ)) + β / (s : ℂ) * -(star β / (s : ℂ))
          = ((1 + star α) * (1 + star α) - β * star β) / ((s : ℂ) * (s : ℂ)) := by ring
        _ = (((2 * (1 + α.re) : ℝ) : ℂ) * star α) / ((2 * (1 + α.re) : ℝ) : ℂ) := by
            rw [hα_quad_conj, hsc]
        _ = star α := by
            have hne : ((2 * (1 + α.re) : ℝ) : ℂ) ≠ 0 := by
              rw [← hsc]; exact mul_ne_zero hs_ne hs_ne
            exact mul_div_cancel_left₀ (star α) hne

/-- Every single-qubit gate `U ∈ U(2)` admits a square root `V ∈ U(2)` with `V * V = U`. -/
theorem exists_sq_eq (U : Gate 1) : ∃ V : Gate 1, V * V = U := by
  set M := gate1Matrix U
  have hMunit : M * star M = 1 := by
    have hU : U * star U = 1 := Subtype.ext (Unitary.mul_star_self_of_mem U.2)
    rw [← gate1Matrix_star, ← gate1Matrix_mul, hU, gate1Matrix_one]
  set d := M false false * M true true - M false true * M true false
  have hd_unit : d * star d = 1 := by
    have h00 := congrFun (congrFun hMunit false) false
    have h01 := congrFun (congrFun hMunit false) true
    have h10 := congrFun (congrFun hMunit true) false
    have h11 := congrFun (congrFun hMunit true) true
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h00 h01 h10 h11
    have hident : d * star d =
        (M false true * star (M false true) + M false false * star (M false false)) *
          (M true true * star (M true true) + M true false * star (M true false)) -
        (M false true * star (M true true) + M false false * star (M true false)) *
          (M true true * star (M false true) + M true false * star (M false false)) := by
      simp only [d, star_sub, star_mul']
      ring
    rw [hident, h00, h11, h01, h10]
    norm_num
  obtain ⟨ζ, hζ_unit, hζ_sq⟩ := unit_complex_sqrt d hd_unit
  obtain ⟨η, hη_unit, hη_sq⟩ := unit_complex_sqrt ζ hζ_unit
  have hζ_mem : star ζ • M ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [star_smul, star_star, smul_mul_smul_comm, hMunit,
      show star ζ * ζ = 1 by rw [mul_comm]; exact hζ_unit, one_smul]
  let U₀ : Gate 1 := gate1OfMatrix (star ζ • M) hζ_mem
  have hU₀_su2 : IsSU2 U₀ := by
    simp only [IsSU2, U₀, gate1Matrix_ofMatrix, Matrix.smul_apply, smul_eq_mul]
    have hfac : star ζ * M false false * (star ζ * M true true) -
        star ζ * M false true * (star ζ * M true false) = (star ζ * star ζ) * d := by
      simp only [d]; ring
    rw [hfac, ← hζ_sq]
    calc star ζ * star ζ * (ζ * ζ) = (ζ * star ζ) * (ζ * star ζ) := by ring
      _ = 1 := by rw [hζ_unit, mul_one]
  obtain ⟨V₀, _, hV₀_sq⟩ := exists_sq_eq_of_isSU2 U₀ hU₀_su2
  have hV_mem : η • gate1Matrix V₀ ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hη_unit, one_smul]
    have hV₀ : V₀ * star V₀ = 1 := Subtype.ext (Unitary.mul_star_self_of_mem V₀.2)
    rw [← gate1Matrix_star, ← gate1Matrix_mul, hV₀, gate1Matrix_one]
  refine ⟨gate1OfMatrix (η • gate1Matrix V₀) hV_mem, ?_⟩
  apply gate1Matrix_injective
  rw [gate1Matrix_mul, gate1Matrix_ofMatrix, smul_mul_smul_comm, hη_sq, ← gate1Matrix_mul, hV₀_sq,
    gate1Matrix_ofMatrix, smul_smul, hζ_unit, one_smul]

/-- Diagonal single-qubit `SU(2)` gate `diag(z, star z)` for `z * star z = 1`. -/
private noncomputable def diagSU2 (z : ℂ) (hz : z * star z = 1) : Gate 1 :=
  su2Gate z 0 (by simpa using hz)

/-- Real `R_y`-type `SU(2)` gate `[[c, -d], [d, c]]` for real `c, d` with `c^2 + d^2 = 1`. -/
private noncomputable def rotYGate (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) : Gate 1 :=
  su2Gate (c : ℂ) (d : ℂ) (by
    simp only [Complex.star_def, conj_ofReal]
    exact_mod_cast (by linear_combination h : c * c + d * d = 1))

/-- **Barenco Lemma 4.3 (`A X B X C` decomposition for `SU(2)`):**
Every single-qubit gate `U ∈ SU(2)` decomposes as `U = A * X * B * X * C` with
`A * B * C = 1`. -/
theorem exists_abc_decomp_of_isSU2 (U : Gate 1) (hU : IsSU2 U) :
    ∃ A B C : Gate 1, A * B * C = 1 ∧ A * Gate.not * B * Gate.not * C = U := by
  obtain ⟨hd, hb, hnorm⟩ := isSU2_entries hU
  set α := gate1Matrix U false false
  set β := gate1Matrix U true false
  set r : ℝ := ‖α‖
  set s : ℝ := ‖β‖
  have hr0 : 0 ≤ r := norm_nonneg α
  have hs0 : 0 ≤ s := norm_nonneg β
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    have h1 := congrArg Complex.re hnorm
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.one_re, Complex.normSq_eq_norm_sq] at h1
    exact h1
  have hr_le : r ≤ 1 := by nlinarith [sq_nonneg s]
  set c : ℝ := Real.sqrt ((1 + r) / 2)
  set d : ℝ := Real.sqrt ((1 - r) / 2)
  have hc_sq : c ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hd_sq : d ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have hcd_sum : c ^ 2 + d ^ 2 = 1 := by linarith
  have hcd_diff : c ^ 2 - d ^ 2 = r := by linarith
  have hcd_prod : 2 * c * d = s := by
    have hpos : 0 ≤ 2 * c * d := by positivity
    refine (sq_eq_sq₀ hpos hs0).mp ?_
    have h1 : (2 * c * d) ^ 2 = 4 * c ^ 2 * d ^ 2 := by ring
    rw [h1, hc_sq, hd_sq]
    nlinarith
  let uα : ℂ := if r = 0 then 1 else α / (r : ℂ)
  let uβ : ℂ := if s = 0 then 1 else β / (s : ℂ)
  have huα_unit : uα * star uα = 1 := by
    by_cases hr : r = 0
    · simp [uα, hr]
    · simp only [uα, hr, ↓reduceIte, map_div₀, Complex.star_def, conj_ofReal]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      field_simp [hrc]
      have hmul : α * (starRingEnd ℂ) α = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simpa [sq] using hmul
  have huβ_unit : uβ * star uβ = 1 := by
    by_cases hs : s = 0
    · simp [uβ, hs]
    · simp only [uβ, hs, ↓reduceIte, map_div₀, Complex.star_def, conj_ofReal]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      field_simp [hsc]
      have hmul : β * (starRingEnd ℂ) β = ((s ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simpa [sq] using hmul
  have hα_eq : (r : ℂ) * uα = α := by
    by_cases hr : r = 0
    · have hα0 : α = 0 := norm_eq_zero.mp hr
      simp [hr, hα0]
    · simp only [uα, hr, ↓reduceIte]
      exact mul_div_cancel₀ α (Complex.ofReal_ne_zero.mpr hr)
  have hβ_eq : (s : ℂ) * uβ = β := by
    by_cases hs : s = 0
    · have hβ0 : β = 0 := norm_eq_zero.mp hs
      simp [hs, hβ0]
    · simp only [uβ, hs, ↓reduceIte]
      exact mul_div_cancel₀ β (Complex.ofReal_ne_zero.mpr hs)
  have huαβ_unit : (uα * uβ) * star (uα * uβ) = 1 := by
    calc (uα * uβ) * star (uα * uβ) = uα * (uβ * star uβ) * star uα := by rw [star_mul']; ring
      _ = 1 := by rw [huβ_unit, mul_one, huα_unit]
  obtain ⟨z₂, hz₂_unit, hz₂_sq⟩ := unit_complex_sqrt (uα * uβ) huαβ_unit
  let z₁ : ℂ := uα * star z₂
  have hz₁_unit : z₁ * star z₁ = 1 := by
    calc z₁ * star z₁ = uα * (z₂ * star z₂) * star uα := by
          simp only [z₁, star_mul', star_star]; ring
      _ = 1 := by rw [hz₂_unit, mul_one, huα_unit]
  have hz₁₂ : z₁ * z₂ = uα := by
    simp only [z₁]
    calc uα * star z₂ * z₂ = uα * (z₂ * star z₂) := by ring
      _ = uα := by rw [hz₂_unit, mul_one]
  have hz₁₂' : star z₁ * z₂ = uβ := by
    calc star z₁ * z₂ = star uα * (z₂ * z₂) := by
          simp only [z₁, star_mul', star_star]; ring
      _ = star uα * (uα * uβ) := by rw [hz₂_sq]
      _ = (uα * star uα) * uβ := by ring
      _ = uβ := by rw [huα_unit, one_mul]
  obtain ⟨p₁, hp₁_unit, hp₁_sq⟩ := unit_complex_sqrt z₁ hz₁_unit
  obtain ⟨p₂, hp₂_unit, hp₂_sq⟩ := unit_complex_sqrt z₂ hz₂_unit
  let D₁ : Gate 1 := diagSU2 z₁ hz₁_unit
  let P₁ : Gate 1 := diagSU2 p₁ hp₁_unit
  let P₂ : Gate 1 := diagSU2 p₂ hp₂_unit
  let R : Gate 1 := rotYGate c d hcd_sum
  let A : Gate 1 := D₁ * R
  let B : Gate 1 := star R * star P₁ * star P₂
  let C : Gate 1 := P₂ * star P₁
  have hX_Rstar_X : Gate.not * star R * Gate.not = R := by
    apply gate1Matrix_injective
    rw [gate1Matrix_mul, gate1Matrix_mul, gate1Matrix_star, gate1Matrix_not]
    ext a b
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
      R, rotYGate, su2Gate, gate1Matrix_ofMatrix]
    cases a <;> cases b <;> simp
  have hX_diag_X : ∀ (w : ℂ) (hw : w * star w = 1),
      Gate.not * star (diagSU2 w hw) * Gate.not = diagSU2 w hw := by
    intro w hw
    apply gate1Matrix_injective
    rw [gate1Matrix_mul, gate1Matrix_mul, gate1Matrix_star, gate1Matrix_not]
    ext a b
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
      diagSU2, su2Gate, gate1Matrix_ofMatrix]
    cases a <;> cases b <;> simp
  have hnot_sq : Gate.not * Gate.not = 1 := by
    apply gate1Matrix_injective
    rw [gate1Matrix_mul, gate1Matrix_one, gate1Matrix_not]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
    cases a <;> cases b <;> simp
  have hP₁_sq : P₁ * P₁ = D₁ := by
    apply gate1Matrix_injective
    rw [gate1Matrix_mul]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases a <;> cases b <;>
      simp [P₁, D₁, diagSU2, su2Gate, gate1Matrix_ofMatrix, hp₁_sq, ← map_mul]
  refine ⟨A, B, C, ?_, ?_⟩
  · -- A * B * C = 1
    have hRstar : R * star R = 1 := Subtype.ext (Unitary.mul_star_self_of_mem R.2)
    have hP₂star : star P₂ * P₂ = 1 := Subtype.ext (Unitary.star_mul_self_of_mem P₂.2)
    have hD₁star : D₁ * star D₁ = 1 := Subtype.ext (Unitary.mul_star_self_of_mem D₁.2)
    have hP₁_star_sq : star P₁ * star P₁ = star D₁ := by
      rw [← star_mul, hP₁_sq]
    calc A * B * C
        = D₁ * (R * star R) * star P₁ * (star P₂ * P₂) * star P₁ := by
            simp only [A, B, C, mul_assoc]
      _ = D₁ * (star P₁ * star P₁) := by rw [hRstar, hP₂star, mul_one, mul_one, mul_assoc]
      _ = 1 := by rw [hP₁_star_sq, hD₁star]
  · -- A * X * B * X * C = U
    have hXBX : Gate.not * B * Gate.not = R * P₁ * P₂ := by
      calc Gate.not * B * Gate.not
          = Gate.not * (star R * (Gate.not * Gate.not) * star P₁ *
              (Gate.not * Gate.not) * star P₂) * Gate.not := by
              rw [hnot_sq]; simp only [B, mul_one]
        _ = (Gate.not * star R * Gate.not) * (Gate.not * star P₁ * Gate.not) *
              (Gate.not * star P₂ * Gate.not) := by simp only [mul_assoc]
        _ = R * P₁ * P₂ := by rw [hX_Rstar_X, hX_diag_X, hX_diag_X]
    have hcomm : P₁ * P₂ = P₂ * P₁ := by
      apply gate1Matrix_injective
      rw [gate1Matrix_mul, gate1Matrix_mul]
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool]
      cases a <;> cases b <;> simp [P₁, P₂, diagSU2, su2Gate, gate1Matrix_ofMatrix, mul_comm]
    have hP₁star : P₁ * star P₁ = 1 := Subtype.ext (Unitary.mul_star_self_of_mem P₁.2)
    have hprod : A * Gate.not * B * Gate.not * C = D₁ * (R * R) * (P₂ * P₂) := by
      calc A * Gate.not * B * Gate.not * C
          = A * (Gate.not * B * Gate.not) * C := by simp only [mul_assoc]
        _ = D₁ * R * (R * P₁ * P₂) * (P₂ * star P₁) := by rw [hXBX]
        _ = D₁ * (R * R) * ((P₁ * P₂) * P₂ * star P₁) := by simp only [mul_assoc]
        _ = D₁ * (R * R) * ((P₂ * P₁) * P₂ * star P₁) := by rw [hcomm]
        _ = D₁ * (R * R) * (P₂ * (P₁ * P₂) * star P₁) := by simp only [mul_assoc]
        _ = D₁ * (R * R) * (P₂ * (P₂ * P₁) * star P₁) := by rw [hcomm]
        _ = D₁ * (R * R) * (P₂ * P₂ * (P₁ * star P₁)) := by simp only [mul_assoc]
        _ = D₁ * (R * R) * (P₂ * P₂) := by rw [hP₁star, mul_one]
    rw [hprod]
    apply gate1Matrix_injective
    rw [gate1Matrix_mul, gate1Matrix_mul, gate1Matrix_mul, gate1Matrix_mul]
    have hR2 : gate1Matrix R * gate1Matrix R =
        Matrix.of fun a b : Bool ↦
          match a, b with
          | false, false => (r : ℂ)
          | false, true => -(s : ℂ)
          | true, false => (s : ℂ)
          | true, true => (r : ℂ) := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_bool]
      cases a <;> cases b <;>
        simp only [R, rotYGate, su2Gate, gate1Matrix_ofMatrix, Matrix.of_apply, Complex.star_def,
          conj_ofReal]
      · exact_mod_cast (by linear_combination hcd_diff : -d * d + c * c = r)
      · exact_mod_cast (by linear_combination -hcd_prod : -d * c + c * -d = -s)
      · exact_mod_cast (by linear_combination hcd_prod : c * d + d * c = s)
      · exact_mod_cast (by linear_combination hcd_diff : c * c + d * -d = r)
    have hP2 : gate1Matrix P₂ * gate1Matrix P₂ =
        Matrix.of fun a b : Bool ↦
          match a, b with
          | false, false => z₂
          | false, true => 0
          | true, false => 0
          | true, true => star z₂ := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_bool]
      cases a <;> cases b <;>
        simp [P₂, diagSU2, su2Gate, gate1Matrix_ofMatrix, hp₂_sq, ← map_mul]
    rw [hR2, hP2]
    ext a b
    simp only [Matrix.mul_apply, Fintype.sum_bool, D₁, diagSU2, su2Gate, gate1Matrix_ofMatrix,
      Matrix.of_apply, star_zero, neg_zero]
    cases a <;> cases b <;> simp only [mul_zero, zero_mul, add_zero, zero_add]
    · -- (false, false) -> α
      calc z₁ * (r : ℂ) * z₂ = (r : ℂ) * (z₁ * z₂) := by ring
        _ = α := by rw [hz₁₂, hα_eq]
    · -- (false, true) -> -star β
      rw [hb]
      have h1 : z₁ * star z₂ = star uβ := by
        have := congrArg star hz₁₂'
        simpa [star_mul', star_star, mul_comm] using this
      calc z₁ * -(s : ℂ) * star z₂ = -((s : ℂ) * (z₁ * star z₂)) := by ring
        _ = -((s : ℂ) * star uβ) := by rw [h1]
        _ = -star ((s : ℂ) * uβ) := by simp
        _ = -star β := by rw [hβ_eq]
    · -- (true, false) -> β
      calc star z₁ * (s : ℂ) * z₂ = (s : ℂ) * (star z₁ * z₂) := by ring
        _ = β := by rw [hz₁₂', hβ_eq]
    · -- (true, true) -> star α
      rw [hd]
      have h1 : star z₁ * star z₂ = star uα := by
        rw [← star_mul', hz₁₂]
      calc star z₁ * (r : ℂ) * star z₂ = (r : ℂ) * (star z₁ * star z₂) := by ring
        _ = (r : ℂ) * star uα := by rw [h1]
        _ = star ((r : ℂ) * uα) := by simp
        _ = star α := by rw [hα_eq]


/-- Entrywise evaluation of `gate1OfMatrix` on `Fin 1 → Bool`. -/
theorem gate1OfMatrix_apply (M : Matrix Bool Bool ℂ) (hM : M ∈ Matrix.unitaryGroup Bool ℂ)
    (y x : Fin 1 → Bool) :
    ((gate1OfMatrix M hM : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      M (y 0) (x 0) := by
  unfold gate1OfMatrix
  rfl

/-- Entrywise evaluation of `su2Gate` on `Fin 1 → Bool`. -/
theorem su2Gate_apply (α β : ℂ) (h : α * star α + β * star β = 1) (y x : Fin 1 → Bool) :
    ((su2Gate α β h : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => α
      | false, true => -star β
      | true, false => β
      | true, true => star α := by
  unfold su2Gate gate1OfMatrix
  rfl

end SU2Algebra

end Papers.arxiv_2408_10553
