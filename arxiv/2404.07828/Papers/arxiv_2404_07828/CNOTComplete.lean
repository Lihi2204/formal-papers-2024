module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.Completeness
public import CslibFrontier.Computability.Circuit.Quantum.Basic

import Mathlib.Tactic.FinCases

/-!
# Section 3 (Part 3): Completeness for CNOT + T Circuits (Corollary 3.6)

This module formalizes **Corollary 3.6 (`cor:CNOT+T`)** of Kissinger and van de Wetering
(`arXiv:2404.07828`) over `Cslib.Quantum.Circuit` from `CslibFrontier`, unconditionally under
standard Lean axioms:

* `phaseTGate : Cslib.Quantum.Gate 1` and `cnotTGateSet`: the `{CNOT, T}` gate set on
  `Cslib.Quantum.Gate`.
* `cnotTToZX`: faithful translation of any `CNOT + T` circuit `C : Cslib.Quantum.Circuit n` into
  a ZX-diagram `ZXDiagram n n` (`sem_cnotTToZX`).
* `CliffordZXEq.cnotT_normalForm`: every `CNOT + T` circuit rewrites in the Clifford ZX-calculus
  to `arrow A ∘ phaseGadgetDiag M (π / 4)` with `A ∈ GL(n, 𝔽₂)`.
* **Corollary 3.6 (`cor:CNOT+T`)**: `CliffordS4Eq.cnotT_complete` and
  `CliffordS4Eq.cnotT_complete_scalarEq` — two `CNOT + T` circuits have provably equal ZX-diagrams
  in `CliffordS4Eq` if and only if they implement the same unitary matrix (equivalently, have
  scalar-equal ZX semantics).
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real Cslib.Quantum

/-- The single-qubit `T` gate `diag(1, e^{i π / 4})` as a `Cslib.Quantum.Gate 1`. -/
noncomputable def phaseTGate : Gate 1 :=
  diagGate fun x ↦ if x 0 then π / 4 else 0

theorem phaseTGate_eq_diagGate :
    phaseTGate = diagGate fun x ↦ if x 0 then π / 4 else 0 := by rfl

/-- The `{CNOT, T}` gate set over `Cslib.Quantum.Gate` (Corollary 3.6). -/
noncomputable def cnotTGateSet : Set (Σ k, Gate k) :=
  {⟨2, Gate.cnot⟩, ⟨1, phaseTGate⟩}

/-- The `n × n` binary transvection `I + E_{t,c}` over `ZMod 2` representing `CNOT(c, t)`. -/
@[expose] def cnotTransvection {n : ℕ} (c t : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = t ∧ j = c then 1 else 0)

/-- The `1 × n` binary row matrix selecting qubit `q` for a single-qubit `T` gate. -/
@[expose] def tGateRow {n : ℕ} (q : Fin n) : Matrix (Fin 1) (Fin n) (ZMod 2) :=
  Matrix.of fun _ j ↦ if j = q then 1 else 0

/-- Translate a placed gate of a `CNOT + T` circuit into a `ZXDiagram n n`. -/
@[expose] noncomputable def cnotTPlacedToZX {n : ℕ} (g : PlacedGate n) : ZXDiagram n n :=
  if h2 : g.arity = 2 then
    ZXDiagram.arrow
      (cnotTransvection (g.wires (Fin.cast h2.symm 0)) (g.wires (Fin.cast h2.symm 1)))
  else if h1 : g.arity = 1 then
    ZXDiagram.phaseGadgetDiag (tGateRow (g.wires (Fin.cast h1.symm 0))) (π / 4)
  else
    ZXDiagram.id n

/-- Translate a `CNOT + T` circuit `C : Cslib.Quantum.Circuit n` into a `ZXDiagram n n`, matching
the right-to-left composition order of `Circuit.matrix`. -/
@[expose] noncomputable def cnotTToZX {n : ℕ} : Circuit n → ZXDiagram n n
  | [] => ZXDiagram.id n
  | g :: C => ZXDiagram.comp (cnotTToZX C) (cnotTPlacedToZX g)

private theorem cnotTransvection_mulVec {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (v : Fin n → ZMod 2) (i : Fin n) :
    (cnotTransvection c t *ᵥ v) i = if i = t then v t + v c else v i := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin n, cnotTransvection c t i j * v j =
      (if i = j then v j else 0) + (if i = t ∧ j = c then v j else 0) := by
    intro j
    simp only [cnotTransvection, Matrix.of_apply, add_mul]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin n, if i = j then v j else 0) = v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1]
  by_cases hit : i = t
  · subst hit
    have h2 : (∑ j : Fin n, if i = i ∧ j = c then v j else 0) = v c := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hjc; simp [hjc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h2]; simp
  · have h2 : (∑ j : Fin n, if i = t ∧ j = c then v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hit]
    rw [h2, add_zero]; simp [hit]

private theorem cnotTransvection_mul_self {n : ℕ} {c t : Fin n} (hct : c ≠ t) :
    cnotTransvection c t * cnotTransvection c t = 1 := by
  ext i j
  have hcol : ∀ k : Fin n,
      (cnotTransvection c t * cnotTransvection c t) k j =
        (cnotTransvection c t *ᵥ (fun r ↦ cnotTransvection c t r j)) k := fun _ ↦ rfl
  rw [hcol, cnotTransvection_mulVec hct]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> decide
  by_cases hit : i = t
  · subst hit
    simp only [↓reduceIte, cnotTransvection, Matrix.of_apply, Matrix.one_apply]
    by_cases htc : i = j
    · subst htc; simp [hct, Ne.symm hct]
    · by_cases hcj : c = j
      · subst hcj; simp [hct, Ne.symm hct, h2 1]
      · simp [htc, hcj, Ne.symm hcj]
  · simp [hit, cnotTransvection, Matrix.one_apply]

private theorem placedGate_cnot_matrix_apply {n : ℕ} (w : Fin 2 ↪ Fin n)
    (y x : Fin n → Bool) :
    ((PlacedGate.mk 2 Gate.cnot w).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if vecToZMod2 y = cnotTransvection (w 0) (w 1) *ᵥ vecToZMod2 x then 1 else 0 := by
  have hct : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
  rw [PlacedGate.matrix_apply]
  dsimp only
  have hcnot : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ w) (x ∘ w) =
      if y (w 0) = x (w 0) ∧ y (w 1) = (x (w 1) ^^ x (w 0)) then 1 else 0 := by
    rw [Gate.cnot]
    unfold Gate.ofInvolutive
    rw [Gate.ofPerm_apply]
    have hiff : (y ∘ w = Function.update (x ∘ w) 1 (x (w 1) ^^ x (w 0))) ↔
        (y (w 0) = x (w 0) ∧ y (w 1) = (x (w 1) ^^ x (w 0))) := by
      constructor
      · intro h
        exact ⟨by simpa [Function.update] using congrFun h 0,
          by simpa [Function.update] using congrFun h 1⟩
      · rintro ⟨h0, h1⟩
        funext i; fin_cases i
        · simpa [Function.update] using h0
        · simpa [Function.update] using h1
    change (if y ∘ w = Function.update (x ∘ w) 1 (x (w 1) ^^ x (w 0)) then (1 : ℂ) else 0) = _
    rw [if_congr hiff rfl rfl]
  rw [hcnot]
  have hcond : ((∀ j, (¬∃ i : Fin 2, w i = j) → y j = x j) ∧
      (y (w 0) = x (w 0) ∧ y (w 1) = (x (w 1) ^^ x (w 0)))) ↔
      vecToZMod2 y = cnotTransvection (w 0) (w 1) *ᵥ vecToZMod2 x := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      ext j
      rw [cnotTransvection_mulVec hct]
      by_cases hj1 : j = w 1
      · subst hj1
        simp only [↓reduceIte, vecToZMod2_apply, h1, boolToZMod2_xor]
      · simp only [hj1, ↓reduceIte, vecToZMod2_apply]
        by_cases hj0 : j = w 0
        · subst hj0; rw [h0]
        · have hnot : ¬∃ i : Fin 2, w i = j := by
            rintro ⟨i, hi⟩; fin_cases i
            · exact hj0 hi.symm
            · exact hj1 hi.symm
          rw [hoff j hnot]
    · intro hvec
      have hpoint : ∀ j : Fin n,
          boolToZMod2 (y j) =
            if j = w 1 then boolToZMod2 (x (w 1)) + boolToZMod2 (x (w 0))
            else boolToZMod2 (x j) := by
        intro j
        have hj := congrFun hvec j
        rw [cnotTransvection_mulVec hct] at hj
        simpa [vecToZMod2_apply] using hj
      have hinj : Function.Injective boolToZMod2 := boolToZMod2.injective
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have hne1 : j ≠ w 1 := fun h ↦ hj ⟨1, h.symm⟩
        have h := hpoint j
        simp only [hne1, ↓reduceIte] at h
        exact hinj h
      · have h := hpoint (w 0)
        simp only [hct, ↓reduceIte] at h
        exact hinj h
      · have h := hpoint (w 1)
        simp only [↓reduceIte, ← boolToZMod2_xor] at h
        exact hinj h
  split_ifs
  · rfl
  · exact absurd (hcond.mp ⟨‹_›, ‹_›⟩) ‹_›
  · exact absurd (hcond.mpr ‹_›).2 ‹_›
  · rfl
  · exact absurd (hcond.mpr ‹_›).1 ‹_›
  · rfl

private theorem placedGate_phaseT_matrix_eq {n : ℕ} (w : Fin 1 ↪ Fin n) :
    (PlacedGate.mk 1 phaseTGate w).matrix = phaseGadgetUnitary (tGateRow (w 0)) := by
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply, phaseGadgetUnitary_eq_withAngle,
    phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply]
  dsimp only
  rw [phaseTGate, diagGate_apply]
  have hwt : phasePolyWeight (tGateRow (w 0)) (vecToZMod2 y) = if y (w 0) then 1 else 0 := by
    rw [phasePolyWeight_eq_sum, Fin.sum_univ_one]
    have hdot : tGateRow (w 0) 0 ⬝ᵥ vecToZMod2 y = boolToZMod2 (y (w 0)) := by
      rw [dotProduct, Finset.sum_eq_single (w 0)]
      · simp [tGateRow, vecToZMod2_apply]
      · intro j _ hj; simp [tGateRow, hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hdot]
    cases y (w 0)
    · simp only [boolToZMod2_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [boolToZMod2_true, ↓reduceIte]; decide
  have hiff : ((∀ j, (¬∃ i : Fin 1, w i = j) → y j = x j) ∧ y ∘ w = x ∘ w) ↔ y = x := by
    constructor
    · rintro ⟨hoff, hon⟩
      ext j
      by_cases hj : j = w 0
      · subst hj; exact congrFun hon 0
      · exact hoff j (by rintro ⟨i, hi⟩; fin_cases i; exact hj hi.symm)
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, hwt]
    cases hy0 : y (w 0) <;> simp [hy0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyx)]
    split_ifs <;> first | rfl | exact absurd (hiff.mp ⟨‹_›, ‹_›⟩) hyx

private theorem mem_cnotTGateSet_cases {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cnotTGateSet) :
    (∃ w : Fin 2 ↪ Fin n, g = PlacedGate.mk 2 Gate.cnot w) ∨
    (∃ w : Fin 1 ↪ Fin n, g = PlacedGate.mk 1 phaseTGate w) := by
  rcases g with ⟨arity, gate, wires⟩
  simp only [cnotTGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h
  · have har : arity = 2 := congrArg Sigma.fst h
    subst har
    have hgate : gate = Gate.cnot := eq_of_heq (Sigma.mk.inj h).2
    subst hgate
    exact Or.inl ⟨wires, rfl⟩
  · have har : arity = 1 := congrArg Sigma.fst h
    subst har
    have hgate : gate = phaseTGate := eq_of_heq (Sigma.mk.inj h).2
    subst hgate
    exact Or.inr ⟨wires, rfl⟩

/-- **Semantic soundness of `cnotTToZX`**: every `CNOT + T` circuit `C` translates to a ZX-diagram
whose semantics agrees with `C.matrix` up to a nonzero global scalar. -/
theorem sem_cnotTToZX {n : ℕ} {C : Circuit n} (hC : C.IsOver cnotTGateSet) :
    ZXDiagram.ScalarEq (cnotTToZX C).sem
      ((C.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  induction C with
  | nil =>
    rw [cnotTToZX, Circuit.matrix_nil, Submonoid.coe_one, ZXDiagram.sem_id]
    exact ZXDiagram.ScalarEq.refl _
  | cons g C ih =>
    have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cnotTGateSet := hC g List.mem_cons_self
    have hC' : Circuit.IsOver cnotTGateSet C := fun x hx ↦ hC x (List.mem_cons_of_mem g hx)
    rw [cnotTToZX, ZXDiagram.sem_comp, Circuit.matrix_cons, Submonoid.coe_mul]
    refine ZXDiagram.ScalarEq.mul (ih hC') ?_
    rcases mem_cnotTGateSet_cases hg with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have heq : cnotTPlacedToZX (PlacedGate.mk 2 Gate.cnot w) =
          ZXDiagram.arrow (cnotTransvection (w 0) (w 1)) := by
        simp [cnotTPlacedToZX]
      rw [heq]
      refine ZXDiagram.ScalarEq.trans (ZXDiagram.sem_arrow (cnotTransvection (w 0) (w 1))) ?_
      have hmat :
          Matrix.of (fun y x : Fin n → Bool ↦
            if vecToZMod2 y = cnotTransvection (w 0) (w 1) *ᵥ vecToZMod2 x then (1 : ℂ) else 0) =
          ((PlacedGate.mk 2 Gate.cnot w).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        ext y x
        rw [Matrix.of_apply, placedGate_cnot_matrix_apply]
      rw [hmat]
      exact ZXDiagram.ScalarEq.refl _
    · have heq : cnotTPlacedToZX (PlacedGate.mk 1 phaseTGate w) =
          ZXDiagram.phaseGadgetDiag (tGateRow (w 0)) (π / 4) := by
        simp [cnotTPlacedToZX]
      rw [heq, placedGate_phaseT_matrix_eq, phaseGadgetUnitary_eq_withAngle]
      exact ZXDiagram.sem_phaseGadgetDiag (tGateRow (w 0)) (π / 4)

/-- Every `CNOT + T` circuit fixes the `|0...0⟩` computational basis state with amplitude `1`. -/
private theorem cnotT_matrix_zero_col {n : ℕ} {C : Circuit n} (hC : C.IsOver cnotTGateSet)
    (y : Fin n → Bool) :
    ((C.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        y (fun _ ↦ false) = if y = (fun _ ↦ false) then 1 else 0 := by
  induction C generalizing y with
  | nil =>
    rw [Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply]
  | cons g C ih =>
    have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cnotTGateSet := hC g List.mem_cons_self
    have hC' : Circuit.IsOver cnotTGateSet C := fun x hx ↦ hC x (List.mem_cons_of_mem g hx)
    rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    have hg0 : ∀ z : Fin n → Bool,
        ((g.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          z (fun _ ↦ false) = if z = (fun _ ↦ false) then 1 else 0 := by
      intro z
      rcases mem_cnotTGateSet_cases hg with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [placedGate_cnot_matrix_apply]
        have hz0 : vecToZMod2 (fun _ : Fin n ↦ false) = 0 := by
          ext i; simp
        rw [hz0, Matrix.mulVec_zero]
        have hiff : vecToZMod2 z = 0 ↔ z = (fun _ ↦ false) := by
          constructor
          · intro h; ext i
            have hi := congrFun h i
            cases hz : z i <;> simp_all
          · rintro rfl; exact hz0
        rw [if_congr hiff rfl rfl]
      · rw [placedGate_phaseT_matrix_eq, phaseGadgetUnitary_eq_withAngle,
          phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply]
        by_cases hz : z = (fun _ ↦ false)
        · subst hz
          have hw0 : phasePolyWeight (tGateRow (w 0)) (vecToZMod2 (fun _ : Fin n ↦ false)) = 0 := by
            rw [phasePolyWeight_eq_sum, Fin.sum_univ_one]
            have hz0 : vecToZMod2 (fun _ : Fin n ↦ false) = 0 := by ext i; simp
            rw [hz0, dotProduct_zero]; rfl
          simp [hw0]
        · simp [hz]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp only [hg0, ↓reduceIte, mul_one, ih hC' y]
    · intro z _ hz; rw [hg0 z, ite_eq_right_iff.mpr (fun h ↦ absurd h hz), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm

namespace ZXDiagram

/-- **CNOT + T normal form (Corollary 3.6 proof, pure Clifford ZX-calculus)**:
every `CNOT + T` circuit rewrites in `CliffordZXEq` to `arrow A ∘ phaseGadgetDiag M (π / 4)` for an
invertible binary matrix `A` (`A * Ainv = 1 ∧ Ainv * A = 1`). -/
theorem CliffordZXEq.cnotT_normalForm {n : ℕ} {C : Circuit n} (hC : C.IsOver cnotTGateSet) :
    ∃ (A Ainv : Matrix (Fin n) (Fin n) (ZMod 2)) (k : ℕ) (M : Matrix (Fin k) (Fin n) (ZMod 2)),
      A * Ainv = 1 ∧ Ainv * A = 1 ∧
      CliffordZXEq (cnotTToZX C) (comp (arrow A) (phaseGadgetDiag M (π / 4))) := by
  induction C with
  | nil =>
    refine ⟨1, 1, 0, 0, one_mul 1, one_mul 1, ?_⟩
    rw [cnotTToZX]
    exact CliffordZXEq.symm (CliffordZXEq.trans
      (CliffordZXEq.comp_cong (CliffordZXEq.arrow_id n)
        (CliffordZXEq.phaseGadgetDiag_nil 0 (π / 4)))
      (CliffordZXEq.id_comp _))
  | cons g C ih =>
    have hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cnotTGateSet := hC g List.mem_cons_self
    have hC' : Circuit.IsOver cnotTGateSet C := fun x hx ↦ hC x (List.mem_cons_of_mem g hx)
    rcases ih hC' with ⟨A, Ainv, k, M, hAA, hAA', hnf⟩
    rcases mem_cnotTGateSet_cases hg with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hct : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
      let T := cnotTransvection (w 0) (w 1)
      have hTT : T * T = 1 := cnotTransvection_mul_self hct
      refine ⟨A * T, T * Ainv, k, M * T, ?_, ?_, ?_⟩
      · calc (A * T) * (T * Ainv) = A * ((T * T) * Ainv) := by simp [Matrix.mul_assoc]
          _ = A * Ainv := by rw [hTT, Matrix.one_mul]
          _ = 1 := hAA
      · calc (T * Ainv) * (A * T) = T * ((Ainv * A) * T) := by simp [Matrix.mul_assoc]
          _ = T * T := by rw [hAA', Matrix.one_mul]
          _ = 1 := hTT
      · have hpl : cnotTPlacedToZX (PlacedGate.mk 2 Gate.cnot w) = arrow T := by
          simp [cnotTPlacedToZX, T]
        rw [cnotTToZX, hpl]
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong hnf (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
          (CliffordZXEq.phaseGadgetDiag_comp_arrow M T (π / 4))) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
        exact CliffordZXEq.comp_cong (CliffordZXEq.arrow_comp A T) (CliffordZXEq.refl _)
    · let R := tGateRow (w 0)
      refine ⟨A, Ainv, k + 1, vstack M R, hAA, hAA', ?_⟩
      have hpl : cnotTPlacedToZX (PlacedGate.mk 1 phaseTGate w) = phaseGadgetDiag R (π / 4) := by
        simp [cnotTPlacedToZX, R]
      rw [cnotTToZX, hpl]
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong hnf (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
      exact CliffordZXEq.comp_cong (CliffordZXEq.refl _)
        (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack M R (π / 4)))

/-- Helper: extracting the invertible linear part `A₁ = A₂` from scalar-equivalent normal forms. -/
private theorem linearPart_eq_of_scalarEq {k₁ k₂ n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2))
    (M₁ : Matrix (Fin k₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin n) (ZMod 2))
    (hs : ScalarEq (comp (arrow A₁) (phaseGadgetDiag M₁ (π / 4))).sem
      (comp (arrow A₂) (phaseGadgetDiag M₂ (π / 4))).sem) :
    A₁ = A₂ := by
  have hnf_sem : ∀ {k : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
      (M : Matrix (Fin k) (Fin n) (ZMod 2)),
      ∃ c : ℂ, c ≠ 0 ∧ ∀ y x : Fin n → Bool,
        (comp (arrow A) (phaseGadgetDiag M (π / 4))).sem y x =
          if vecToZMod2 y = A *ᵥ vecToZMod2 x then
            c * Complex.exp (Complex.I * ((π / 4 * (phasePolyWeight M (vecToZMod2 x) : ℝ) : ℝ) : ℂ))
          else 0 := by
    intro k A M
    rcases sem_arrow A with ⟨c₁, hc₁, hA⟩
    rcases sem_phaseGadgetDiag M (π / 4) with ⟨c₂, hc₂, hM⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun y x ↦ ?_⟩
    rw [sem_comp, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [hA, hM, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.of_apply, phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply]
      simp only [↓reduceIte]
      split_ifs <;> ring
    · intro z _ hz
      rw [hM, Matrix.smul_apply, smul_eq_mul, phaseGadgetUnitaryWithAngle_eq_diagGate,
        diagGate_apply]
      simp [hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rcases hnf_sem A₁ M₁ with ⟨c₁, hc₁, h1⟩
  rcases hnf_sem A₂ M₂ with ⟨c₂, hc₂, h2⟩
  rcases hs with ⟨c, hc, hEq⟩
  have hmulVec : ∀ v : Fin n → ZMod 2, A₁ *ᵥ v = A₂ *ᵥ v := by
    intro v
    let x : Fin n → Bool := vecToZMod2.symm v
    let y : Fin n → Bool := vecToZMod2.symm (A₁ *ᵥ v)
    have hx : vecToZMod2 x = v := Equiv.apply_symm_apply vecToZMod2 v
    have hy : vecToZMod2 y = A₁ *ᵥ v := Equiv.apply_symm_apply vecToZMod2 (A₁ *ᵥ v)
    have hxy := congrFun (congrFun hEq y) x
    simp only [h1 y x, Matrix.smul_apply, smul_eq_mul, h2 y x, hx, hy, ↓reduceIte] at hxy
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero] at hxy
    exact mul_ne_zero hc₁ (Complex.exp_ne_zero _) hxy
  ext i j
  have hv := congrFun (hmulVec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hv

/-- **Corollary 3.6 (`cor:CNOT+T`, unitary equality form)**:
the Clifford ZX-calculus plus the S4 rule is complete for `CNOT + T` circuits:
two `CNOT + T` circuits over `Cslib.Quantum.Circuit` have provably equal ZX-diagrams in
`CliffordS4Eq` if and only if they implement the same unitary matrix. -/
theorem CliffordS4Eq.cnotT_complete {n : ℕ} {C₁ C₂ : Circuit n}
    (hC₁ : C₁.IsOver cnotTGateSet) (hC₂ : C₂.IsOver cnotTGateSet) :
    CliffordS4Eq (cnotTToZX C₁) (cnotTToZX C₂) ↔ C₁.matrix = C₂.matrix := by
  constructor
  · intro h
    have hs : ScalarEq
        ((C₁.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        ((C₂.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
      ScalarEq.trans (ScalarEq.symm (sem_cnotTToZX hC₁))
        (ScalarEq.trans (CliffordS4Eq.sound h) (sem_cnotTToZX hC₂))
    rcases hs with ⟨c, _, hmat⟩
    have h00 := congrFun (congrFun hmat (fun _ ↦ false)) (fun _ ↦ false)
    simp only [cnotT_matrix_zero_col hC₁, Matrix.smul_apply, smul_eq_mul,
      cnotT_matrix_zero_col hC₂, ↓reduceIte, mul_one] at h00
    subst h00
    apply Subtype.ext; simpa using hmat
  · intro hU
    rcases CliffordZXEq.cnotT_normalForm hC₁ with ⟨A₁, A₁inv, k₁, M₁, hAA₁, hAA₁', hnf₁⟩
    rcases CliffordZXEq.cnotT_normalForm hC₂ with ⟨A₂, A₂inv, k₂, M₂, _, _, hnf₂⟩
    have hsem_C : ScalarEq (cnotTToZX C₁).sem (cnotTToZX C₂).sem := by
      refine ScalarEq.trans (sem_cnotTToZX hC₁) ?_
      rw [hU]
      exact ScalarEq.symm (sem_cnotTToZX hC₂)
    have hsem_nf : ScalarEq (comp (arrow A₁) (phaseGadgetDiag M₁ (π / 4))).sem
        (comp (arrow A₂) (phaseGadgetDiag M₂ (π / 4))).sem :=
      ScalarEq.trans (ScalarEq.symm (CliffordZXEq.sound hnf₁))
        (ScalarEq.trans hsem_C (CliffordZXEq.sound hnf₂))
    have hA : A₁ = A₂ := linearPart_eq_of_scalarEq A₁ A₂ M₁ M₂ hsem_nf
    subst hA
    have hcancel : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)),
        CliffordZXEq (comp (arrow A₁inv) (comp (arrow A₁) (phaseGadgetDiag M (π / 4))))
          (phaseGadgetDiag M (π / 4)) := fun M ↦ by
      refine CliffordZXEq.trans (CliffordZXEq.comp_assoc _ _ _) ?_
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.trans (CliffordZXEq.arrow_comp A₁inv A₁)
          (by rw [hAA₁']; exact CliffordZXEq.arrow_id n)) (CliffordZXEq.refl _)) ?_
      exact CliffordZXEq.id_comp _
    have hsem_D : ScalarEq (phaseGadgetDiag M₁ (π / 4)).sem (phaseGadgetDiag M₂ (π / 4)).sem := by
      have hmul := ScalarEq.mul (ScalarEq.refl (arrow A₁inv).sem) hsem_nf
      rw [← sem_comp, ← sem_comp] at hmul
      exact ScalarEq.trans (ScalarEq.symm (CliffordZXEq.sound (hcancel M₁)))
        (ScalarEq.trans hmul (CliffordZXEq.sound (hcancel M₂)))
    have hD : CliffordS4Eq (phaseGadgetDiag M₁ (π / 4)) (phaseGadgetDiag M₂ (π / 4)) :=
      (CliffordS4Eq.phaseGadgetDiag_complete M₁ M₂).mpr hsem_D
    exact CliffordS4Eq.trans (CliffordS4Eq.ofClifford hnf₁)
      (CliffordS4Eq.trans (CliffordS4Eq.comp_cong (CliffordS4Eq.refl _) hD)
        (CliffordS4Eq.symm (CliffordS4Eq.ofClifford hnf₂)))

/-- **Corollary 3.6 (`cor:CNOT+T`, ZX semantic form)**:
two `CNOT + T` circuits have provably equal ZX-diagrams in `CliffordS4Eq` if and only if their
ZX-diagrams are semantically equal up to a nonzero global scalar. -/
theorem CliffordS4Eq.cnotT_complete_scalarEq {n : ℕ} {C₁ C₂ : Circuit n}
    (hC₁ : C₁.IsOver cnotTGateSet) (hC₂ : C₂.IsOver cnotTGateSet) :
    CliffordS4Eq (cnotTToZX C₁) (cnotTToZX C₂) ↔
      ScalarEq (cnotTToZX C₁).sem (cnotTToZX C₂).sem := by
  constructor
  · exact CliffordS4Eq.sound
  · intro hs
    have hmat_s : ScalarEq
        ((C₁.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        ((C₂.matrix : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
      ScalarEq.trans (ScalarEq.symm (sem_cnotTToZX hC₁))
        (ScalarEq.trans hs (sem_cnotTToZX hC₂))
    rcases hmat_s with ⟨c, _, hmat⟩
    have h00 := congrFun (congrFun hmat (fun _ ↦ false)) (fun _ ↦ false)
    simp only [cnotT_matrix_zero_col hC₁, Matrix.smul_apply, smul_eq_mul,
      cnotT_matrix_zero_col hC₂, ↓reduceIte, mul_one] at h00
    subst h00
    exact (CliffordS4Eq.cnotT_complete hC₁ hC₂).mpr (Subtype.ext (by simpa using hmat))

end ZXDiagram

end Papers.arxiv_2404_07828
