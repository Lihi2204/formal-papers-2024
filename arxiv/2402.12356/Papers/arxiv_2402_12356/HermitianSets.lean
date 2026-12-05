module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Zindorf, Sougato Bose, "All You Need is
   pi: Quantum Computing with Hermitian Gates", arXiv:2402.12356,
   https://arxiv.org/abs/2402.12356, DOI: https://doi.org/10.22331/q-2025-12-02-1925. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12356.SingleQubit
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermitian Universal and Clifford Gate Sets (Section 2.3)

This module formalizes Section 2.3 and Table 1 of Ben Zindorf and Sougato Bose,
*All You Need is pi: Quantum Computing with Hermitian Gates* (`arXiv:2402.12356`):

## Main definitions

* `Papers.arxiv_2402_12356.stdSetUniversal`, `hermSetUniversal`, `stdSetHadamardRz`,
  `hermSetHadamardPiXY`, `stdSetClifford`, `hermSetClifford`, `stdSetCliffordT`,
  `hermSetCliffordTWithX`, `hermSetMinimal`: the standard and Hermitian gate sets in Table 1.
* `Papers.arxiv_2402_12356.toffoliHermitianWithXCircuit`,
  `toffoliMinimalHermitianCircuit`: the two explicit 3-qubit Hermitian Toffoli circuits from
  Section 2.3 (`main.tex:660-672`, `696-708`).

## Main results

* `Papers.arxiv_2402_12356.gateS_eq_phase_piRotS_mul_X`,
  `gateT_eq_phase_piRotT_mul_X`: exact decompositions `S = e^{iπ/4} Π_S X`, `T = e^{iπ/8} Π_T X`.
* `Papers.arxiv_2402_12356.ancilla_X_via_piRotT`,
  `ancilla_X_via_cnot_hadamard`: exact ancilla-assisted implementations of `X` using `{CNOT, Π_T}`
  and `{CNOT, H}` on an arbitrary ancilla state (`main.tex:676-693`).
* `Papers.arxiv_2402_12356.stdSetUniversal_to_hermSetUniversal`,
  `stdSetHadamardRz_to_hermSetHadamardPiXY`, `stdSetClifford_to_hermSetClifford`,
  `stdSetCliffordT_to_hermSetCliffordTWithX`, `stdSetCliffordT_to_hermSetMinimal`: exact
  circuit-level compilation (up to global phase) for every row of Table 1.
* `Papers.arxiv_2402_12356.toffoliHermitianWithXCircuit_correct`,
  `toffoliMinimalHermitianCircuit_correct`: verification of both Hermitian Toffoli circuits up to
  global phase `e^{-iπ/8}`.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

/-! ### Phase gate relations `S = e^{iπ/4} Π_S X` and `T = e^{iπ/8} Π_T X` -/

/-- Exact relation `P(2φ) = e^{iφ} Π(π/2, φ) X` (`main.tex:655`). -/
theorem phaseGate_two_mul_eq_piRotSph_mul_X (φ : ℝ) :
    phaseGate (2 * φ) =
      Complex.exp (Complex.I * (φ : ℂ)) • (piRotSph (Real.pi / 2) φ * pauliXMat) := by
  rw [phaseGate_eq_exp_smul_rotZ, rotZ_eq_piRotSph_mul_X,
    show (2 * φ) / 2 = φ by ring]

/-- Exact relation `S = e^{iπ/4} Π_S X` (`main.tex:655`). -/
theorem gateS_eq_phase_piRotS_mul_X :
    gateS = Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) • (piRotS * pauliXMat) := by
  simpa [gateS_eq_phaseGate, piRotS_eq_piRotSph, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]
    using phaseGate_two_mul_eq_piRotSph_mul_X (Real.pi / 4)

/-- Exact relation `T = e^{iπ/8} Π_T X` (`main.tex:655`). -/
theorem gateT_eq_phase_piRotT_mul_X :
    gateT = Complex.exp (Complex.I * (Real.pi / 8 : ℝ)) • (piRotT * pauliXMat) := by
  simpa [gateT_eq_phaseGate, piRotT_eq_piRotSph, show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
    using phaseGate_two_mul_eq_piRotSph_mul_X (Real.pi / 8)

/-- Exact relation `T† = e^{-iπ/8} X Π_T` (`main.tex:673`). -/
theorem star_gateT_eq_phase_X_mul_piRotT :
    star gateT = Complex.exp (Complex.I * (-(Real.pi / 8) : ℝ)) • (pauliXMat * piRotT) := by
  rw [gateT_eq_phase_piRotT_mul_X, star_smul, star_mul, pauliXMat_eq_piRot_eX, piRotT_eq_piRotSph,
    piRotSph_eq_piRot, star_piRot, star_piRot]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

/-- Gate-level version: `S = e^{iπ/4} Π_S X`. -/
theorem gateSU_eq_phaseMul_piRotS_mul_not :
    gateSU = phaseMulGate (Real.pi / 4) (piRotSGate * Cslib.Quantum.Gate.not) := by
  rw [← piRotGate_eX_eq_not]
  have hR : phaseMulGate (Real.pi / 4) (piRotSGate * piRotGate isUnitVec_eX) =
      gate1OfUnitary ⟨Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) • (piRotS * pauliXMat),
        exp_I_smul_mem_unitaryGroup (Real.pi / 4)
          (Submonoid.mul_mem _ (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))
            (piRot_mem_unitaryGroup isUnitVec_eX))⟩ := by
    apply Subtype.ext; ext y x
    have hmul : piRotSGate * piRotGate isUnitVec_eX =
        gate1OfUnitary ⟨piRotS * pauliXMat,
          Submonoid.mul_mem _ (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))
            (piRot_mem_unitaryGroup isUnitVec_eX)⟩ := by
      rw [piRotSGate_eq_piRotSphGate, piRotSphGate_eq_piRotGate, piRotGate_eq_gate1,
        piRotGate_eq_gate1, ← map_mul]; rfl
    rw [hmul, phaseMulGate_val_apply, gate1OfUnitary_apply, gate1OfUnitary_apply]; rfl
  rw [hR, gateSU_eq_phaseGateU, phaseGateU_eq_gate1]
  congr 1
  exact Subtype.ext gateS_eq_phase_piRotS_mul_X

/-- Gate-level version: `T = e^{iπ/8} Π_T X`. -/
theorem gateTU_eq_phaseMul_piRotT_mul_not :
    gateTU = phaseMulGate (Real.pi / 8) (piRotTGate * Cslib.Quantum.Gate.not) := by
  rw [← piRotGate_eX_eq_not]
  have hR : phaseMulGate (Real.pi / 8) (piRotTGate * piRotGate isUnitVec_eX) =
      gate1OfUnitary ⟨Complex.exp (Complex.I * (Real.pi / 8 : ℝ)) • (piRotT * pauliXMat),
        exp_I_smul_mem_unitaryGroup (Real.pi / 8)
          (Submonoid.mul_mem _ (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))
            (piRot_mem_unitaryGroup isUnitVec_eX))⟩ := by
    apply Subtype.ext; ext y x
    have hmul : piRotTGate * piRotGate isUnitVec_eX =
        gate1OfUnitary ⟨piRotT * pauliXMat,
          Submonoid.mul_mem _ (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))
            (piRot_mem_unitaryGroup isUnitVec_eX)⟩ := by
      rw [piRotTGate_eq_piRotSphGate, piRotSphGate_eq_piRotGate, piRotGate_eq_gate1,
        piRotGate_eq_gate1, ← map_mul]; rfl
    rw [hmul, phaseMulGate_val_apply, gate1OfUnitary_apply, gate1OfUnitary_apply]; rfl
  rw [hR, gateTU_eq_phaseGateU, phaseGateU_eq_gate1]
  congr 1
  exact Subtype.ext gateT_eq_phase_piRotT_mul_X

/-! ### Ancilla-assisted `X` gate implementations (`main.tex:676-693`) -/

/-- Action of `mkGate1 t (piRotSphGate (π/2) φ)` on a basis ket `|x⟩`. -/
private lemma eval_mkPiRotXY_ket {n : ℕ} (t : Fin n) (φ : ℝ) (x : Fin n → Bool) :
    (mkGate1 t (piRotSphGate (Real.pi / 2) φ)).eval (Cslib.Quantum.ket x) =
      (if x t then Complex.exp (-(Complex.I * (φ : ℂ))) else Complex.exp (Complex.I * (φ : ℂ))) •
        Cslib.Quantum.ket (Function.update x t (!x t)) := by
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, mkGate1_matrix, place1_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
  rw [piRotSphGate_eq_piRotGate, piRotGate_val_apply]
  have hpi : piRot (sphVec (Real.pi / 2) φ) =
      !![0, Complex.exp (-(Complex.I * (φ : ℂ))); Complex.exp (Complex.I * (φ : ℂ)), 0] := by
    simpa [piRotSph_eq_piRot] using piRotSph_apply (Real.pi / 2) φ
  rw [hpi]
  by_cases hoff : ∀ j : Fin n, j ≠ t → y j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    have hy_iff : y = Function.update x t (!x t) ↔ y t = !x t := by
      constructor
      · intro hy; rw [hy]; simp
      · intro hyt; funext j; by_cases hj : j = t
        · subst hj; simpa using hyt
        · rw [Function.update_of_ne hj]; exact hoff j hj
    rw [if_congr hy_iff rfl rfl]
    cases hyt : y t <;> cases hxt : x t <;> simp [fin1BoolEquivFin2_apply]
  · have h2 : y ≠ Function.update x t (!x t) := by
      intro hy; apply hoff; intro j hj; rw [hy, Function.update_of_ne hj]
    simp only [eq_false hoff, eq_false h2, ↓reduceIte, mul_zero]

/-- Action of `mkCNOT c t h` on a basis ket `|x⟩`. -/
private lemma eval_mkCNOT_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (mkCNOT c t h).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x t (x t ^^ x c)) := by
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, mkCNOT_matrix, cnotAt_eq_place2, place2_apply,
    Cslib.Quantum.Gate.cnot_apply, Cslib.Quantum.ket_apply]
  have hiff : ((∀ j : Fin n, j ≠ c → j ≠ t → y j = x j) ∧
      ![y c, y t] = Function.update ![x c, x t] 1 ((![x c, x t] : Fin 2 → Bool) 1 ^^
        (![x c, x t] : Fin 2 → Bool) 0)) ↔
      y = Function.update x t (x t ^^ x c) := by
    constructor
    · rintro ⟨h1, h2⟩; funext j
      by_cases hjc : j = c
      · subst hjc
        have h0 := congrFun h2 0
        simpa [h] using h0
      · by_cases hjt : j = t
        · subst hjt
          have h1' := congrFun h2 1
          simpa using h1'
        · rw [Function.update_of_ne hjt]
          exact h1 j hjc hjt
    · intro hy; subst hy
      refine ⟨fun j _ hjt => Function.update_of_ne hjt _ _, ?_⟩
      funext i; fin_cases i <;> simp [h]
  by_cases h1 : ∀ j : Fin n, j ≠ c → j ≠ t → y j = x j
  · simp only [eq_true h1, ↓reduceIte]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h2 => hiff.mp ⟨h1, h2⟩, fun hy => (hiff.mpr hy).2⟩
  · have hne : y ≠ Function.update x t (x t ^^ x c) := fun hy => h1 (hiff.mpr hy).1
    simp only [eq_false h1, eq_false hne, ↓reduceIte]

/-- Action of `mkGate1 t Gate.not` on a basis ket `|x⟩`. -/
private lemma eval_mkNot_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (mkGate1 t Cslib.Quantum.Gate.not).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x t (!x t)) := by
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, mkGate1_matrix, place1_apply,
    Cslib.Quantum.Gate.not_apply, Cslib.Quantum.ket_apply]
  have hiff : ((∀ j : Fin n, j ≠ t → y j = x j) ∧
      (fun _ : Fin 1 => y t) = fun _ => !x t) ↔
      y = Function.update x t (!x t) := by
    constructor
    · rintro ⟨h1, h2⟩; funext j
      by_cases hj : j = t
      · subst hj; simpa using congrFun h2 0
      · rw [Function.update_of_ne hj]; exact h1 j hj
    · intro hy; subst hy
      exact ⟨fun j hj => Function.update_of_ne hj _ _, funext fun _ => by simp⟩
  by_cases h1 : ∀ j : Fin n, j ≠ t → y j = x j
  · simp only [eq_true h1, ↓reduceIte]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h2 => hiff.mp ⟨h1, h2⟩, fun hy => (hiff.mpr hy).2⟩
  · have hne : y ≠ Function.update x t (!x t) := fun hy => h1 (hiff.mpr hy).1
    simp only [eq_false h1, eq_false hne, ↓reduceIte]

/-- Action of `mkGate1 t Gate.hadamard` on a basis ket `|x⟩`. -/
private lemma eval_mkHadamard_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (mkGate1 t Cslib.Quantum.Gate.hadamard).eval (Cslib.Quantum.ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Cslib.Quantum.ket (Function.update x t false) +
          (if x t then (-1 : ℂ) else 1) • Cslib.Quantum.ket (Function.update x t true)) := by
  ext y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, mkGate1_matrix, place1_apply,
    Cslib.Quantum.Gate.hadamard_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply]
  by_cases hoff : ∀ j : Fin n, j ≠ t → y j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    have hiff (b : Bool) : y = Function.update x t b ↔ y t = b := by
      constructor
      · intro hy; rw [hy]; simp
      · intro hyt; funext j; by_cases hj : j = t
        · subst hj; simpa using hyt
        · rw [Function.update_of_ne hj]; exact hoff j hj
    rw [if_congr (hiff false) rfl rfl, if_congr (hiff true) rfl rfl]
    cases hyt : y t <;> cases hxt : x t <;> simp
  · have hf : y ≠ Function.update x t false := fun hy =>
      hoff fun j hj => by rw [hy, Function.update_of_ne hj]
    have ht : y ≠ Function.update x t true := fun hy =>
      hoff fun j hj => by rw [hy, Function.update_of_ne hj]
    simp only [eq_false hoff, eq_false hf, eq_false ht, ↓reduceIte, mul_zero, add_zero]

/-- Helper: checking matrix equality of two unitaries via their action on basis kets. -/
private lemma unitary_eq_of_eval_ket {n : ℕ} (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (h : ∀ x : Fin n → Bool,
      Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x) =
        Cslib.Quantum.unitaryEquiv V (Cslib.Quantum.ket x)) :
    U = V := by
  apply Subtype.ext
  ext y x
  have hx := congrFun (congrArg WithLp.ofLp (h x)) y
  simpa [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
    using hx

/-- Helper: checking matrix equality up to scalar phase via action on basis kets. -/
private lemma unitary_eq_smul_of_eval_ket {n : ℕ} (c : ℂ)
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (h : ∀ x : Fin n → Bool,
      Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x) =
        c • Cslib.Quantum.unitaryEquiv V (Cslib.Quantum.ket x)) :
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      c • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  have hx := congrFun (congrArg WithLp.ofLp (h x)) y
  simpa [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
    using hx

/-- **Ancilla-assisted `X` gate via `Π(π/2, φ)` and `CNOT` (`main.tex:682-685`)**:
for any `φ` and any distinct qubits `q, a`,
`[Π(π/2, φ)]_a [X]^a_q [Π(π/2, φ)]_a [X]^a_q = [X]_q` on arbitrary ancilla states. -/
theorem ancilla_X_via_piRotXY {n : ℕ} (q a : Fin n) (h : q ≠ a) (φ : ℝ) :
    place1 a (piRotSphGate (Real.pi / 2) φ) * cnotAt a q h.symm *
      place1 a (piRotSphGate (Real.pi / 2) φ) * cnotAt a q h.symm =
    place1 q Cslib.Quantum.Gate.not := by
  apply unitary_eq_of_eval_ket
  intro x
  simp only [Cslib.Quantum.unitaryEquiv_mul]
  change (mkGate1 a (piRotSphGate (Real.pi / 2) φ)).eval
    ((mkCNOT a q h.symm).eval
      ((mkGate1 a (piRotSphGate (Real.pi / 2) φ)).eval
        ((mkCNOT a q h.symm).eval (Cslib.Quantum.ket x)))) =
    (mkGate1 q Cslib.Quantum.Gate.not).eval (Cslib.Quantum.ket x)
  rw [eval_mkCNOT_ket, eval_mkPiRotXY_ket, map_smul, eval_mkCNOT_ket, map_smul,
    eval_mkPiRotXY_ket, smul_smul, eval_mkNot_ket]
  have hphase :
      (if Function.update x q (x q ^^ x a) a
        then Complex.exp (-(Complex.I * (φ : ℂ))) else Complex.exp (Complex.I * (φ : ℂ))) *
      (if Function.update (Function.update (Function.update x q (x q ^^ x a)) a
          (!(Function.update x q (x q ^^ x a) a))) q
          (Function.update (Function.update x q (x q ^^ x a)) a
            (!(Function.update x q (x q ^^ x a) a)) q ^^
           Function.update (Function.update x q (x q ^^ x a)) a
            (!(Function.update x q (x q ^^ x a) a)) a) a
        then Complex.exp (-(Complex.I * (φ : ℂ))) else Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
    simp only [Function.update_of_ne h.symm, Function.update_self]
    cases x a <;> simp [← Complex.exp_add]
  rw [hphase, one_smul]
  congr 1
  funext j
  by_cases hjq : j = q
  · subst hjq
    simp only [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_self]
    cases x j <;> cases x a <;> rfl
  · by_cases hja : j = a
    · subst hja
      simp only [Function.update_of_ne h.symm, Function.update_self, Bool.not_not]
    · simp [Function.update_of_ne hjq, Function.update_of_ne hja]

/-- **Ancilla-assisted `X` gate via `Π_T` and `CNOT` (`main.tex:682-685`)**. -/
theorem ancilla_X_via_piRotT {n : ℕ} (q a : Fin n) (h : q ≠ a) :
    place1 a piRotTGate * cnotAt a q h.symm * place1 a piRotTGate * cnotAt a q h.symm =
      place1 q Cslib.Quantum.Gate.not :=
  ancilla_X_via_piRotXY q a h (Real.pi / 8)

/-- **Ancilla-assisted `X` gate via `{CNOT, H}` (`main.tex:687-690`)**:
applying `CNOT(a→q), H(q), CNOT(q→a), H(q)` twice implements `[X]_q` on any ancilla state. -/
theorem ancilla_X_via_cnot_hadamard {n : ℕ} (q a : Fin n) (h : q ≠ a) :
    (place1 q Cslib.Quantum.Gate.hadamard * cnotAt q a h *
      place1 q Cslib.Quantum.Gate.hadamard * cnotAt a q h.symm) *
    (place1 q Cslib.Quantum.Gate.hadamard * cnotAt q a h *
      place1 q Cslib.Quantum.Gate.hadamard * cnotAt a q h.symm) =
    place1 q Cslib.Quantum.Gate.not := by
  -- Note: `H(q) CNOT(q→a) H(q) CNOT(a→q)` is `|q, a⟩ ↦ ...`; wait: compute the half-step!
  -- Actually `H(q) CNOT(q→a) H(q) = CZ(q, a)`? No, `H(q)` is on control `q`, not target `a`!
  -- Direct basis-ket verification is clean and exact:
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [sq, hs2]
  have half_eval (x : Fin n → Bool) :
      Cslib.Quantum.unitaryEquiv
          (place1 q Cslib.Quantum.Gate.hadamard * cnotAt q a h *
            place1 q Cslib.Quantum.Gate.hadamard * cnotAt a q h.symm)
          (Cslib.Quantum.ket x) =
        (1 / 2 : ℂ) •
          ((Cslib.Quantum.ket (Function.update (Function.update x q false) a (x a)) +
            (if (x q ^^ x a) then (-1 : ℂ) else 1) •
              Cslib.Quantum.ket (Function.update (Function.update x q false) a (!x a))) +
           (Cslib.Quantum.ket (Function.update (Function.update x q true) a (x a)) -
            (if (x q ^^ x a) then (-1 : ℂ) else 1) •
              Cslib.Quantum.ket (Function.update (Function.update x q true) a (!x a)))) := by
    simp only [Cslib.Quantum.unitaryEquiv_mul]
    change (mkGate1 q Cslib.Quantum.Gate.hadamard).eval
      ((mkCNOT q a h).eval
        ((mkGate1 q Cslib.Quantum.Gate.hadamard).eval
          ((mkCNOT a q h.symm).eval (Cslib.Quantum.ket x)))) = _
    simp only [eval_mkCNOT_ket, eval_mkHadamard_ket, map_smul, map_add, smul_add, smul_smul, hs2]
    have hq_upd (y : Fin n → Bool) (b c : Bool) :
        Function.update (Function.update y q b) q c = Function.update y q c :=
      Function.update_idem b c y
    have hqa_comm (b₁ b₂ : Bool) :
        Function.update (Function.update x q b₁) a b₂ =
          Function.update (Function.update x a b₂) q b₁ :=
      Function.update_comm h b₁ b₂ x
    have hstep0 :
        Function.update (Function.update (Function.update x q (x q ^^ x a)) q false) a
          (Function.update (Function.update x q (x q ^^ x a)) q false a ^^
           Function.update (Function.update x q (x q ^^ x a)) q false q) =
        Function.update (Function.update x q false) a (x a) := by
      simp only [hq_upd, Function.update_of_ne h.symm, Function.update_self, Bool.xor_false]
    have hstep1 :
        Function.update (Function.update (Function.update x q (x q ^^ x a)) q true) a
          (Function.update (Function.update x q (x q ^^ x a)) q true a ^^
           Function.update (Function.update x q (x q ^^ x a)) q true q) =
        Function.update (Function.update x q true) a (!x a) := by
      simp only [hq_upd, Function.update_of_ne h.symm, Function.update_self, Bool.xor_true]
    rw [hstep0, hstep1]
    simp only [Function.update_of_ne h, Function.update_self, hqa_comm, hq_upd]
    ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    cases x q <;> cases x a <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;>
      (ring_nf; simp only [hs2_sq]; ring)
  apply unitary_eq_of_eval_ket
  intro x
  rw [Cslib.Quantum.unitaryEquiv_mul, half_eval x]
  simp only [map_smul, map_add, map_sub, half_eval]
  have hu (b₁ b₂ c₁ c₂ : Bool) :
      Function.update (Function.update (Function.update (Function.update x q b₁) a b₂) q c₁) a c₂ =
        Function.update (Function.update x q c₁) a c₂ := by
    funext j
    by_cases hja : j = a
    · subst hja; simp
    · by_cases hjq : j = q
      · subst hjq; simp [h]
      · simp [hja, hjq]
  have hxa : Function.update (Function.update x q (!x q)) a (x a) = Function.update x q (!x q) := by
    funext j; by_cases hja : j = a
    · subst hja; simp [h.symm]
    · simp [hja]
  change _ = (mkGate1 q Cslib.Quantum.Gate.not).eval (Cslib.Quantum.ket x)
  rw [eval_mkNot_ket]
  simp only [Function.update_self, Function.update_of_ne h, hu]
  ext y
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul]
  rw [← hxa]
  cases x q <;> cases x a <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] <;> ring

/-- On an ancilla qubit `a` initialized in `|0⟩`, removing the first `CNOT` from the `Π_T`
ancilla circuit still implements `[X]_q` (`main.tex:693`). -/
theorem ancilla_zero_X_via_piRotT {n : ℕ} (q a : Fin n) (h : q ≠ a) (x : Fin n → Bool)
    (ha : x a = false) :
    Cslib.Quantum.unitaryEquiv
        (place1 a piRotTGate * cnotAt a q h.symm * place1 a piRotTGate)
        (Cslib.Quantum.ket x) =
      Cslib.Quantum.unitaryEquiv (place1 q Cslib.Quantum.Gate.not) (Cslib.Quantum.ket x) := by
  have hcnot_id :
      Cslib.Quantum.unitaryEquiv (cnotAt a q h.symm) (Cslib.Quantum.ket x) =
        Cslib.Quantum.ket x := by
    change (mkCNOT a q h.symm).eval (Cslib.Quantum.ket x) = _
    rw [eval_mkCNOT_ket, ha, Bool.xor_false]
    congr 1; funext j; by_cases hj : j = q
    · subst hj; simp
    · simp [hj]
  calc Cslib.Quantum.unitaryEquiv
        (place1 a piRotTGate * cnotAt a q h.symm * place1 a piRotTGate) (Cslib.Quantum.ket x)
      = Cslib.Quantum.unitaryEquiv
          (place1 a piRotTGate * cnotAt a q h.symm * place1 a piRotTGate)
          (Cslib.Quantum.unitaryEquiv (cnotAt a q h.symm) (Cslib.Quantum.ket x)) := by
        rw [hcnot_id]
    _ = Cslib.Quantum.unitaryEquiv
          (place1 a piRotTGate * cnotAt a q h.symm * place1 a piRotTGate * cnotAt a q h.symm)
          (Cslib.Quantum.ket x) := (Cslib.Quantum.unitaryEquiv_mul _ _ _).symm
    _ = Cslib.Quantum.unitaryEquiv (place1 q Cslib.Quantum.Gate.not) (Cslib.Quantum.ket x) := by
        rw [ancilla_X_via_piRotT q a h]

/-- On an ancilla qubit `a` initialized in `|1⟩`, a single `CNOT(a→q)` implements `[X]_q`
(`main.tex:693`). -/
theorem ancilla_one_X_via_cnot {n : ℕ} (q a : Fin n) (h : q ≠ a) (x : Fin n → Bool)
    (ha : x a = true) :
    Cslib.Quantum.unitaryEquiv (cnotAt a q h.symm) (Cslib.Quantum.ket x) =
      Cslib.Quantum.unitaryEquiv (place1 q Cslib.Quantum.Gate.not) (Cslib.Quantum.ket x) := by
  change (mkCNOT a q h.symm).eval (Cslib.Quantum.ket x) =
    (mkGate1 q Cslib.Quantum.Gate.not).eval (Cslib.Quantum.ket x)
  rw [eval_mkCNOT_ket, eval_mkNot_ket, ha, Bool.xor_true]

/-! ### Standard and Hermitian Gate Sets (Table 1, `main.tex:713-729`) -/

/-- Standard universal gate set `{CNOT, U(2)}`. -/
@[expose] def stdSetUniversal : Set (Σ k, Cslib.Quantum.Gate k) :=
  {g | g = ⟨2, Cslib.Quantum.Gate.cnot⟩ ∨ g.1 = 1}

/-- Hermitian universal gate set `{CNOT, Π(θ, φ) | θ, φ ∈ [0, π)}`. -/
@[expose] def hermSetUniversal : Set (Σ k, Cslib.Quantum.Gate k) :=
  {g | g = ⟨2, Cslib.Quantum.Gate.cnot⟩ ∨
    ∃ θ φ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ φ ∈ Set.Ico 0 Real.pi ∧ g = ⟨1, piRotSphGate θ φ⟩}

/-- Standard universal gate set `{CNOT, H, R_z(λ)}`. -/
@[expose] def stdSetHadamardRz : Set (Σ k, Cslib.Quantum.Gate k) :=
  {g | g = ⟨2, Cslib.Quantum.Gate.cnot⟩ ∨ g = ⟨1, Cslib.Quantum.Gate.hadamard⟩ ∨
    ∃ lam : ℝ, g = ⟨1, rotZGate lam⟩}

/-- Hermitian universal gate set `{CNOT, H, Π(π/2, φ) | φ ∈ [0, π/2]}`. -/
@[expose] def hermSetHadamardPiXY : Set (Σ k, Cslib.Quantum.Gate k) :=
  {g | g = ⟨2, Cslib.Quantum.Gate.cnot⟩ ∨ g = ⟨1, Cslib.Quantum.Gate.hadamard⟩ ∨
    ∃ φ : ℝ, φ ∈ Set.Icc 0 (Real.pi / 2) ∧ g = ⟨1, piRotSphGate (Real.pi / 2) φ⟩}

/-- Standard Clifford gate set `{CNOT, H, S}`. -/
@[expose] noncomputable def stdSetClifford : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨2, Cslib.Quantum.Gate.cnot⟩, ⟨1, Cslib.Quantum.Gate.hadamard⟩, ⟨1, gateSU⟩}

/-- Hermitian Clifford gate set `{CNOT, H, X, Π_S}`. -/
@[expose] noncomputable def hermSetClifford : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨2, Cslib.Quantum.Gate.cnot⟩, ⟨1, Cslib.Quantum.Gate.hadamard⟩,
    ⟨1, Cslib.Quantum.Gate.not⟩, ⟨1, piRotSGate⟩}

/-- Standard Clifford+T gate set `{CNOT, H, T}`. -/
@[expose] noncomputable def stdSetCliffordT : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨2, Cslib.Quantum.Gate.cnot⟩, ⟨1, Cslib.Quantum.Gate.hadamard⟩, ⟨1, gateTU⟩}

/-- Hermitian Clifford+T gate set `{CNOT, H, X, Π_T}`. -/
@[expose] noncomputable def hermSetCliffordTWithX : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨2, Cslib.Quantum.Gate.cnot⟩, ⟨1, Cslib.Quantum.Gate.hadamard⟩,
    ⟨1, Cslib.Quantum.Gate.not⟩, ⟨1, piRotTGate⟩}

/-- Minimal universal Hermitian gate set `{CNOT, H, Π_T}` (only two fixed single-qubit axes!). -/
@[expose] noncomputable def hermSetMinimal : Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨2, Cslib.Quantum.Gate.cnot⟩, ⟨1, Cslib.Quantum.Gate.hadamard⟩, ⟨1, piRotTGate⟩}

/-- Helper: gate-by-gate compilation preserves `ImplementedUpToPhase` over a target gate set. -/
private lemma compile_circuit_up_to_phase {n : ℕ}
    {B₁ B₂ : Set (Σ k, Cslib.Quantum.Gate k)}
    (hstep : ∀ g : Cslib.Quantum.PlacedGate n, ⟨g.arity, g.gate⟩ ∈ B₁ →
      ∃ D : Cslib.Quantum.Circuit n, D.IsOver B₂ ∧ ImplementedUpToPhase D g.matrix)
    (C : Cslib.Quantum.Circuit n) (hC : C.IsOver B₁) :
    ∃ D : Cslib.Quantum.Circuit n, D.IsOver B₂ ∧ ImplementedUpToPhase D C.matrix := by
  induction C with
  | nil =>
    exact ⟨[], fun _ hg => by simp at hg, 0, by simp⟩
  | cons g C ih =>
    obtain ⟨Dg, hDg_over, γg, hDg_mat⟩ := hstep g (hC g (List.mem_cons_self ..))
    obtain ⟨DC, hDC_over, γC, hDC_mat⟩ :=
      ih (fun x hx => hC x (List.mem_cons_of_mem _ hx))
    refine ⟨Dg ++ DC, ?_, γC + γg, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hDg_over x hx'
      · exact hDC_over x hx'
    · rw [Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_cons]
      simp only [Submonoid.coe_mul, hDg_mat, hDC_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring

/-- Helper: lifting a 1-qubit gate equality up to phase to `place1 t`. -/
private lemma place1_eq_phase_of_gate_eq {n : ℕ} (t : Fin n) (γ : ℝ)
    (U V : Cslib.Quantum.Gate 1)
    (h : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (Complex.I * (γ : ℂ)) • (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) :
    (place1 t U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Complex.exp (Complex.I * (γ : ℂ)) •
        (place1 t V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  simp only [place1_apply, Matrix.smul_apply, smul_eq_mul, h]
  split_ifs <;> simp

/-- **Table 1, Row 1 (`main.tex:653, 719`)**: Every circuit over `{CNOT, U(2)}` can be compiled
(up to global phase) into `{CNOT, Π(θ, φ) | θ, φ ∈ [0, π)}`. -/
theorem stdSetUniversal_to_hermSetUniversal {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (hC : C.IsOver stdSetUniversal) :
    ∃ D : Cslib.Quantum.Circuit n, D.IsOver hermSetUniversal ∧ ImplementedUpToPhase D C.matrix := by
  refine compile_circuit_up_to_phase ?_ C hC
  intro g hg
  rcases hg with hcnot | har1
  · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
    simp only [List.mem_singleton] at hx; subst hx
    exact Or.inl hcnot
  · rcases g with ⟨arity, gate, wires⟩
    dsimp at har1; subst har1
    obtain ⟨γ, θ₁, φ₁, θ₂, φ₂, hθ₁, hφ₁, hθ₂, hφ₂, hmat⟩ :=
      exists_two_piRotSph_hemisphere_of_mem_U2 (gate1OfUnitary.symm gate).2
    let t : Fin n := wires 0
    have hw : wires = wire1 t := by ext i; fin_cases i; rfl
    refine ⟨[mkGate1 t (piRotSphGate θ₁ φ₁), mkGate1 t (piRotSphGate θ₂ φ₂)], ?_, -γ, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨θ₁, φ₁, hθ₁, hφ₁, rfl⟩
      · exact Or.inr ⟨θ₂, φ₂, hθ₂, hφ₂, rfl⟩
    · simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        mkGate1_matrix, ← map_mul]
      have hgm : (Cslib.Quantum.PlacedGate.mk 1 gate wires).matrix = place1 t gate := by
        rw [Cslib.Quantum.PlacedGate.matrix, hw]; rfl
      rw [hgm]
      apply place1_eq_phase_of_gate_eq t (-γ)
      have hgate_eq : gate =
          phaseMulGate γ (piRotSphGate θ₂ φ₂ * piRotSphGate θ₁ φ₁) := by
        rw [← gate1OfUnitary.apply_symm_apply gate]
        have hR : phaseMulGate γ (piRotSphGate θ₂ φ₂ * piRotSphGate θ₁ φ₁) =
            gate1OfUnitary ⟨Complex.exp (Complex.I * (γ : ℂ)) •
              (piRotSph θ₂ φ₂ * piRotSph θ₁ φ₁),
              exp_I_smul_mem_unitaryGroup γ
                (Submonoid.mul_mem _ (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))
                  (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _)))⟩ := by
          apply Subtype.ext; ext y x
          have hmul : piRotSphGate θ₂ φ₂ * piRotSphGate θ₁ φ₁ =
              gate1OfUnitary ⟨piRotSph θ₂ φ₂ * piRotSph θ₁ φ₁,
                Submonoid.mul_mem _ (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))
                  (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))⟩ := by
            rw [piRotSphGate_eq_piRotGate, piRotSphGate_eq_piRotGate, piRotGate_eq_gate1,
              piRotGate_eq_gate1, ← map_mul]; rfl
          rw [hmul, phaseMulGate_val_apply, gate1OfUnitary_apply, gate1OfUnitary_apply]; rfl
        rw [hR]
        congr 1
        exact Subtype.ext hmat
      rw [hgate_eq]
      change (piRotSphGate θ₂ φ₂ * piRotSphGate θ₁ φ₁).val =
        Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) • (Complex.exp (Complex.I * (γ : ℂ)) • _)
      rw [smul_smul, ← Complex.exp_add]
      have h0 : Complex.I * ((-γ : ℝ) : ℂ) + Complex.I * (γ : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_smul]

/-- **Table 1, Row 2 (`main.tex:653, 720`)**: Every circuit over `{CNOT, H, R_z(λ)}` can be
compiled (up to global phase) into `{CNOT, H, Π(π/2, φ) | φ ∈ [0, π/2]}`. -/
theorem stdSetHadamardRz_to_hermSetHadamardPiXY {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (hC : C.IsOver stdSetHadamardRz) :
    ∃ D : Cslib.Quantum.Circuit n,
      D.IsOver hermSetHadamardPiXY ∧ ImplementedUpToPhase D C.matrix := by
  refine compile_circuit_up_to_phase ?_ C hC
  intro g hg
  rcases hg with hcnot | hH | ⟨lam, hrz⟩
  · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
    simp only [List.mem_singleton] at hx; subst hx; exact Or.inl hcnot
  · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
    simp only [List.mem_singleton] at hx; subst hx; exact Or.inr (Or.inl hH)
  · rcases g with ⟨arity, gate, wires⟩
    have har : arity = 1 := congrArg Sigma.fst hrz
    subst har
    have hgate : gate = rotZGate lam := eq_of_heq (Sigma.mk.inj hrz).2
    subst hgate
    obtain ⟨s, φ₁, φ₂, hs, hφ₁, hφ₂, hmat⟩ := exists_rotZ_decomp_half_pi lam
    let t : Fin n := wires 0
    have hw : wires = wire1 t := by ext i; fin_cases i; rfl
    set γ : ℝ := if s = 1 then 0 else Real.pi
    have hs_exp : Complex.exp (Complex.I * (γ : ℂ)) = (s : ℂ) := by
      rcases hs with rfl | rfl
      · simp [γ]
      · simp only [γ, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
        rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_pi_mul_I]
        norm_num
    refine ⟨[mkGate1 t (piRotSphGate (Real.pi / 2) φ₁),
        mkGate1 t (piRotSphGate (Real.pi / 2) φ₂)], ?_, γ, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inr ⟨φ₁, hφ₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨φ₂, hφ₂, rfl⟩)
    · simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        mkGate1_matrix, ← map_mul]
      have hgm : (Cslib.Quantum.PlacedGate.mk 1 (rotZGate lam) wires).matrix =
          place1 t (rotZGate lam) := by
        rw [Cslib.Quantum.PlacedGate.matrix, hw]; rfl
      rw [hgm]
      apply place1_eq_phase_of_gate_eq t γ
      have hmat' : piRotSph (Real.pi / 2) φ₂ * piRotSph (Real.pi / 2) φ₁ =
          (s : ℂ) • rotZMat lam := by
        rw [hmat, smul_smul]
        have hs2 : (s : ℂ) * (s : ℂ) = 1 := by
          rcases hs with rfl | rfl <;> norm_num
        rw [hs2, one_smul]
      have hmul : piRotSphGate (Real.pi / 2) φ₂ * piRotSphGate (Real.pi / 2) φ₁ =
          gate1OfUnitary ⟨piRotSph (Real.pi / 2) φ₂ * piRotSph (Real.pi / 2) φ₁,
            Submonoid.mul_mem _ (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))
              (piRot_mem_unitaryGroup (isUnitVec_sphVec _ _))⟩ := by
        rw [piRotSphGate_eq_piRotGate, piRotSphGate_eq_piRotGate, piRotGate_eq_gate1,
          piRotGate_eq_gate1, ← map_mul]; rfl
      rw [hmul, hs_exp]
      ext y x
      simp only [Matrix.smul_apply, smul_eq_mul, rotZGate_eq_blochRotGate, blochRotGate_val_apply,
        gate1OfUnitary_apply]
      exact congrFun (congrFun hmat' (fin1BoolEquivFin2 y)) (fin1BoolEquivFin2 x)

/-- **Table 1, Row 5 (`main.tex:656, 724`)**: Every Clifford circuit over `{CNOT, H, S}` can be
compiled (up to global phase) into the Hermitian Clifford set `{CNOT, H, X, Π_S}`. -/
theorem stdSetClifford_to_hermSetClifford {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (hC : C.IsOver stdSetClifford) :
    ∃ D : Cslib.Quantum.Circuit n, D.IsOver hermSetClifford ∧ ImplementedUpToPhase D C.matrix := by
  refine compile_circuit_up_to_phase ?_ C hC
  intro g hg
  simp only [stdSetClifford, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with hcnot | hH | hS
  · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
    simp only [List.mem_singleton] at hx; subst hx; simp [hermSetClifford, hcnot]
  · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
    simp only [List.mem_singleton] at hx; subst hx; simp [hermSetClifford, hH]
  · rcases g with ⟨arity, gate, wires⟩
    have har : arity = 1 := congrArg Sigma.fst hS
    subst har
    have hgate : gate = gateSU := eq_of_heq (Sigma.mk.inj hS).2
    subst hgate
    let t : Fin n := wires 0
    have hw : wires = wire1 t := by ext i; fin_cases i; rfl
    refine ⟨[mkGate1 t Cslib.Quantum.Gate.not, mkGate1 t piRotSGate], ?_, -(Real.pi / 4), ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hermSetClifford, mkGate1_arity, mkGate1_gate]
    · simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        mkGate1_matrix, ← map_mul]
      have hgm : (Cslib.Quantum.PlacedGate.mk 1 gateSU wires).matrix = place1 t gateSU := by
        rw [Cslib.Quantum.PlacedGate.matrix, hw]; rfl
      rw [hgm]
      apply place1_eq_phase_of_gate_eq t (-(Real.pi / 4))
      rw [gateSU_eq_phaseMul_piRotS_mul_not]
      change _ = Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) •
        (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) • _)
      rw [smul_smul, ← Complex.exp_add]
      have h0 : Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) +
          Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_smul]

/-- **Table 1, Row 3 (`main.tex:656, 721`)**: Every Clifford+T circuit over `{CNOT, H, T}` can be
compiled (up to global phase) into `{CNOT, H, X, Π_T}`. -/
theorem stdSetCliffordT_to_hermSetCliffordTWithX {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (hC : C.IsOver stdSetCliffordT) :
    ∃ D : Cslib.Quantum.Circuit n,
      D.IsOver hermSetCliffordTWithX ∧ ImplementedUpToPhase D C.matrix := by
  refine compile_circuit_up_to_phase ?_ C hC
  intro g hg
  simp only [stdSetCliffordT, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with hcnot | hH | hT
  · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
    simp only [List.mem_singleton] at hx; subst hx; simp [hermSetCliffordTWithX, hcnot]
  · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
    simp only [List.mem_singleton] at hx; subst hx; simp [hermSetCliffordTWithX, hH]
  · rcases g with ⟨arity, gate, wires⟩
    have har : arity = 1 := congrArg Sigma.fst hT
    subst har
    have hgate : gate = gateTU := eq_of_heq (Sigma.mk.inj hT).2
    subst hgate
    let t : Fin n := wires 0
    have hw : wires = wire1 t := by ext i; fin_cases i; rfl
    refine ⟨[mkGate1 t Cslib.Quantum.Gate.not, mkGate1 t piRotTGate], ?_, -(Real.pi / 8), ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hermSetCliffordTWithX, mkGate1_arity, mkGate1_gate]
    · simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        mkGate1_matrix, ← map_mul]
      have hgm : (Cslib.Quantum.PlacedGate.mk 1 gateTU wires).matrix = place1 t gateTU := by
        rw [Cslib.Quantum.PlacedGate.matrix, hw]; rfl
      rw [hgm]
      apply place1_eq_phase_of_gate_eq t (-(Real.pi / 8))
      rw [gateTU_eq_phaseMul_piRotT_mul_not]
      change _ = Complex.exp (Complex.I * (-(Real.pi / 8) : ℝ)) •
        (Complex.exp (Complex.I * (Real.pi / 8 : ℝ)) • _)
      rw [smul_smul, ← Complex.exp_add]
      have h0 : Complex.I * ((-(Real.pi / 8) : ℝ) : ℂ) +
          Complex.I * ((Real.pi / 8 : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, one_smul]

/-- **Table 1, Row 4 (`main.tex:674, 722`)**: On any `n ≥ 2`-qubit register, every circuit over
`{CNOT, H, T}` can be compiled (up to global phase) into the minimal two-axis Hermitian universal
set `{CNOT, H, Π_T}` (using any other wire as an arbitrary-state ancilla for `X`). -/
theorem stdSetCliffordT_to_hermSetMinimal {n : ℕ} (hn : 2 ≤ n) (C : Cslib.Quantum.Circuit n)
    (hC : C.IsOver stdSetCliffordT) :
    ∃ D : Cslib.Quantum.Circuit n, D.IsOver hermSetMinimal ∧ ImplementedUpToPhase D C.matrix := by
  obtain ⟨D₁, hD₁_over, γ₁, hD₁_mat⟩ := stdSetCliffordT_to_hermSetCliffordTWithX C hC
  have hstep : ∀ g : Cslib.Quantum.PlacedGate n, ⟨g.arity, g.gate⟩ ∈ hermSetCliffordTWithX →
      ∃ D : Cslib.Quantum.Circuit n, D.IsOver hermSetMinimal ∧ ImplementedUpToPhase D g.matrix := by
    intro g hg
    simp only [hermSetCliffordTWithX, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hcnot | hH | hX | hPiT
    · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
      simp only [List.mem_singleton] at hx; subst hx; simp [hermSetMinimal, hcnot]
    · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
      simp only [List.mem_singleton] at hx; subst hx; simp [hermSetMinimal, hH]
    · rcases g with ⟨arity, gate, wires⟩
      have har : arity = 1 := congrArg Sigma.fst hX
      subst har
      have hgate : gate = Cslib.Quantum.Gate.not := eq_of_heq (Sigma.mk.inj hX).2
      subst hgate
      let q : Fin n := wires 0
      have hqlt : q.val < n := q.isLt
      have hw : wires = wire1 q := by ext i; fin_cases i; rfl
      have hanc : ∃ a : Fin n, q ≠ a := by
        by_cases h0 : q.val = 0
        · exact ⟨⟨1, by omega⟩, fun heq => by
            have hv := congrArg Fin.val heq; dsimp at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun heq => by
            have hv := congrArg Fin.val heq; dsimp at hv; omega⟩
      obtain ⟨a, hqa⟩ := hanc
      refine ⟨[mkCNOT a q hqa.symm, mkGate1 a piRotTGate, mkCNOT a q hqa.symm,
          mkGate1 a piRotTGate], ?_, 0, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [hermSetMinimal, mkGate1_arity, mkGate1_gate, mkCNOT_arity, mkCNOT_gate]
      · simp only [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
          mkGate1_matrix, mkCNOT_matrix, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
        have hgm : (Cslib.Quantum.PlacedGate.mk 1 Cslib.Quantum.Gate.not wires).matrix =
            place1 q Cslib.Quantum.Gate.not := by
          rw [Cslib.Quantum.PlacedGate.matrix, hw]; rfl
        rw [hgm, ancilla_X_via_piRotT q a hqa]
    · refine ⟨[g], fun x hx => ?_, 0, by simp⟩
      simp only [List.mem_singleton] at hx; subst hx; simp [hermSetMinimal, hPiT]
  obtain ⟨D₂, hD₂_over, γ₂, hD₂_mat⟩ := compile_circuit_up_to_phase hstep D₁ hD₁_over
  refine ⟨D₂, hD₂_over, γ₂ + γ₁, ?_⟩
  rw [hD₂_mat, hD₁_mat, smul_smul, ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

/-! ### Explicit Hermitian Toffoli circuits (`main.tex:660-672`, `696-708`) -/

/-- Explicit 3-qubit Hermitian Toffoli circuit over `{CNOT, H, X, Π_T}` (`main.tex:668-670`),
with wire `0 = t` (target), `1 = c₁`, `2 = c₂`. Uses 6 `CNOT`, 2 `H`, 1 `X`, and 7 `Π_T` gates. -/
noncomputable def toffoliHermitianWithXCircuit : Cslib.Quantum.Circuit 3 :=
  [ mkGate1 0 Cslib.Quantum.Gate.hadamard,
    mkCNOT 1 2 (by decide),
    mkCNOT 0 1 (by decide),
    mkGate1 1 piRotTGate,
    mkGate1 2 piRotTGate,
    mkCNOT 0 1 (by decide),
    mkCNOT 0 2 (by decide),
    mkGate1 0 Cslib.Quantum.Gate.not,
    mkGate1 1 piRotTGate,
    mkGate1 2 piRotTGate,
    mkCNOT 1 2 (by decide),
    mkGate1 0 piRotTGate,
    mkGate1 2 piRotTGate,
    mkCNOT 0 2 (by decide),
    mkGate1 0 Cslib.Quantum.Gate.hadamard,
    mkGate1 2 piRotTGate ]

/-- Explicit 3-qubit minimal Hermitian Toffoli circuit over `{CNOT, H, Π_T}` (`main.tex:704-706`),
with wire `0 = c₁`, `1 = c₂`, `2 = t` (target). Uses 7 `CNOT`, 7 `Π_T`, and 2 `H` gates. -/
noncomputable def toffoliMinimalHermitianCircuit : Cslib.Quantum.Circuit 3 :=
  [ mkGate1 2 Cslib.Quantum.Gate.hadamard,
    mkCNOT 1 2 (by decide),
    mkCNOT 0 1 (by decide),
    mkGate1 1 piRotTGate,
    mkGate1 2 piRotTGate,
    mkCNOT 0 1 (by decide),
    mkCNOT 2 0 (by decide),
    mkGate1 0 piRotTGate,
    mkGate1 1 piRotTGate,
    mkCNOT 1 0 (by decide),
    mkCNOT 1 2 (by decide),
    mkGate1 0 piRotTGate,
    mkGate1 2 piRotTGate,
    mkCNOT 2 0 (by decide),
    mkGate1 0 piRotTGate,
    mkGate1 2 Cslib.Quantum.Gate.hadamard ]

/-- `toffoliHermitianWithXCircuit` uses only gates from `{CNOT, H, X, Π_T}`. -/
theorem toffoliHermitianWithXCircuit_isOver :
    toffoliHermitianWithXCircuit.IsOver hermSetCliffordTWithX := by
  intro g hg
  simp only [toffoliHermitianWithXCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hermSetCliffordTWithX, mkGate1_arity, mkGate1_gate, mkCNOT_arity, mkCNOT_gate]

/-- `toffoliMinimalHermitianCircuit` uses only gates from the minimal set `{CNOT, H, Π_T}`. -/
theorem toffoliMinimalHermitianCircuit_isOver :
    toffoliMinimalHermitianCircuit.IsOver hermSetMinimal := by
  intro g hg
  simp only [toffoliMinimalHermitianCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hermSetMinimal, mkGate1_arity, mkGate1_gate, mkCNOT_arity, mkCNOT_gate]

/-- `toffoliMinimalHermitianCircuit` uses 7 `CNOT` gates (`main.tex:694`). -/
theorem toffoliMinimalHermitianCircuit_cnotCount :
    cnotCount toffoliMinimalHermitianCircuit = 7 := by
  simp only [toffoliMinimalHermitianCircuit, cnotCount_cons, cnotCount_nil,
    isCNOTGate_mkCNOT, not_isCNOTGate_mkGate1, ↓reduceIte]

/-! ### Fast basis-ket helpers for 3-qubit Hermitian Toffoli verification -/

private lemma upd3_0 (a b c v : Bool) : Function.update ![a, b, c] 0 v = ![v, b, c] := by
  funext i; fin_cases i <;> rfl

private lemma upd3_1 (a b c v : Bool) : Function.update ![a, b, c] 1 v = ![a, v, c] := by
  funext i; fin_cases i <;> rfl

private lemma upd3_2 (a b c v : Bool) : Function.update ![a, b, c] 2 v = ![a, b, v] := by
  funext i; fin_cases i <;> rfl

private lemma vec3_0 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 0 = a := rfl
private lemma vec3_1 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 1 = b := rfl
private lemma vec3_2 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 2 = c := rfl

/-- Atomic abbreviation for `e^{iπ/8}` preventing `ring_nf` from rewriting inside `Complex.exp`. -/
private noncomputable def zeta8 : ℂ := Complex.exp (Complex.I * (Real.pi / 8 : ℝ))

/-- Atomic abbreviation for `e^{-iπ/8}`. -/
private noncomputable def zeta8Inv : ℂ := Complex.exp (-(Complex.I * (Real.pi / 8 : ℝ)))

private lemma eval_mkPiRotT_ket (t : Fin 3) (x : Fin 3 → Bool) :
    (mkGate1 t piRotTGate).eval (Cslib.Quantum.ket x) =
      (if x t then zeta8Inv else zeta8) •
        Cslib.Quantum.ket (Function.update x t (!x t)) :=
  eval_mkPiRotXY_ket t (Real.pi / 8) x

private lemma toffoli_apply_mat (y x : Fin 3 → Bool) :
    (Cslib.Quantum.Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 :=
  Cslib.Quantum.Gate.ofPerm_apply _ y x

/-- Degree-7 monomial reductions for `zeta8 = e^{iπ/8}` and `zeta8Inv = e^{-iπ/8}` used in the
3-qubit Hermitian Toffoli proofs. -/
private lemma exp_pi_div_eight_deg7 :
    zeta8 ^ 7 = -zeta8Inv ∧ zeta8 ^ 3 * zeta8Inv ^ 4 = zeta8Inv ∧
      zeta8Inv ^ 4 * zeta8 ^ 3 = zeta8Inv := by
  have h1 : zeta8 * zeta8Inv = 1 := by
    rw [zeta8, zeta8Inv, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : zeta8Inv * zeta8 = 1 := by
    rw [zeta8, zeta8Inv, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h8 : zeta8 ^ 8 = -1 := by
    rw [zeta8, ← Complex.exp_nat_mul]
    rw [show ((8 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have h8' : zeta8Inv ^ 8 = -1 := by
    have hm : zeta8Inv ^ 8 * zeta8 ^ 8 = 1 := by
      calc zeta8Inv ^ 8 * zeta8 ^ 8 = (zeta8Inv * zeta8) ^ 8 := by ring
        _ = 1 := by rw [h2, one_pow]
    rw [h8, mul_neg_one] at hm; linear_combination -hm
  have h7 : zeta8 ^ 7 = -zeta8Inv := by
    have hm : zeta8 ^ 7 * zeta8Inv ^ 8 = zeta8Inv := by
      calc zeta8 ^ 7 * zeta8Inv ^ 8 = (zeta8 * zeta8Inv) ^ 7 * zeta8Inv := by ring
        _ = zeta8Inv := by rw [h1, one_pow, one_mul]
    rw [h8', mul_neg_one] at hm; linear_combination -hm
  have h34 : zeta8 ^ 3 * zeta8Inv ^ 4 = zeta8Inv := by
    calc zeta8 ^ 3 * zeta8Inv ^ 4 = (zeta8 * zeta8Inv) ^ 3 * zeta8Inv := by ring
      _ = zeta8Inv := by rw [h1, one_pow, one_mul]
  exact ⟨h7, h34, by rw [mul_comm]; exact h34⟩

/-- **Correctness of Hermitian Toffoli Circuit 1 (`main.tex:660-672`)**:
`toffoliHermitianWithXCircuit` implements the Toffoli gate (controls `1, 2`, target `0`) up to
the global phase `e^{-iπ/8}`. -/
theorem toffoliHermitianWithXCircuit_correct :
    (toffoliHermitianWithXCircuit.matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Complex.exp (Complex.I * (-(Real.pi / 8) : ℝ)) •
        (Cslib.Quantum.place (wire3 (1 : Fin 3) 2 0 (by decide) (by decide) (by decide))
          Cslib.Quantum.Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases exp_pi_div_eight_deg7 with ⟨h7, h34, h34'⟩
  have hζ_eq : Complex.exp (Complex.I * (-(Real.pi / 8) : ℝ)) = zeta8Inv := by
    rw [zeta8Inv]; congr 1; push_cast; ring
  apply unitary_eq_smul_of_eval_ket
  intro x
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]
  have htof (b0 b1 b2 : Bool) :
      Cslib.Quantum.unitaryEquiv
          (Cslib.Quantum.place (wire3 (1 : Fin 3) 2 0 (by decide) (by decide) (by decide))
            Cslib.Quantum.Gate.toffoli)
          (Cslib.Quantum.ket ![b0, b1, b2]) =
        Cslib.Quantum.ket ![b0 ^^ (b1 && b2), b1, b2] := by
    ext y
    rw [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp only [Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Cslib.Quantum.place_apply, toffoli_apply_mat]
    have hvac : ∀ j : Fin 3, (¬∃ i : Fin 3, wire3 (1 : Fin 3) 2 0
        (by decide) (by decide) (by decide) i = j) → y j = ![b0, b1, b2] j := by
      intro j hj; exfalso; fin_cases j
      · exact hj ⟨2, rfl⟩
      · exact hj ⟨0, rfl⟩
      · exact hj ⟨1, rfl⟩
    simp only [eq_true hvac, ↓reduceIte]
    refine if_congr ?_ rfl rfl
    constructor
    · intro heq; funext i
      fin_cases i
      · exact congrFun heq 2
      · exact congrFun heq 0
      · exact congrFun heq 1
    · intro heq; subst heq; funext i; fin_cases i <;> rfl
  rw [htof, hζ_eq]
  change toffoliHermitianWithXCircuit.eval (Cslib.Quantum.ket ![x 0, x 1, x 2]) = _
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    · simp only [toffoliHermitianWithXCircuit, Cslib.Quantum.Circuit.eval_cons,
        Cslib.Quantum.Circuit.eval_nil, eval_mkHadamard_ket, eval_mkCNOT_ket, eval_mkNot_ket,
        eval_mkPiRotT_ket, upd3_0, upd3_1, upd3_2, vec3_0, vec3_1, vec3_2,
        Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        map_smul, map_add, smul_add, smul_smul]
      ext y
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← sub_eq_zero]
      ring_nf
      simp only [hs2]
      ring_nf
      simp only [h7, h34, h34']
      ring

/-- **Correctness of Minimal Hermitian Toffoli Circuit 2 (`main.tex:694-708`)**:
`toffoliMinimalHermitianCircuit` implements `Cslib.Quantum.Gate.toffoli` (controls `0, 1`,
target `2`) up to the global phase `e^{-iπ/8}`, using only `{CNOT, H, Π_T}` (7 CNOT, 7 `Π_T`,
2 `H`). -/
theorem toffoliMinimalHermitianCircuit_correct :
    (toffoliMinimalHermitianCircuit.matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Complex.exp (Complex.I * (-(Real.pi / 8) : ℝ)) •
        (Cslib.Quantum.Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases exp_pi_div_eight_deg7 with ⟨h7, h34, h34'⟩
  have hζ_eq : Complex.exp (Complex.I * (-(Real.pi / 8) : ℝ)) = zeta8Inv := by
    rw [zeta8Inv]; congr 1; push_cast; ring
  apply unitary_eq_smul_of_eval_ket
  intro x
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]
  have htof (b0 b1 b2 : Bool) :
      Cslib.Quantum.unitaryEquiv Cslib.Quantum.Gate.toffoli
          (Cslib.Quantum.ket ![b0, b1, b2]) =
        Cslib.Quantum.ket ![b0, b1, b2 ^^ (b0 && b1)] := by
    ext y
    rw [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp only [Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, toffoli_apply_mat, upd3_2, vec3_0, vec3_1, vec3_2]
  rw [htof, hζ_eq]
  change toffoliMinimalHermitianCircuit.eval (Cslib.Quantum.ket ![x 0, x 1, x 2]) = _
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    · simp only [toffoliMinimalHermitianCircuit, Cslib.Quantum.Circuit.eval_cons,
        Cslib.Quantum.Circuit.eval_nil, eval_mkHadamard_ket, eval_mkCNOT_ket,
        eval_mkPiRotT_ket, upd3_0, upd3_1, upd3_2, vec3_0, vec3_1, vec3_2,
        Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        map_smul, map_add, smul_add, smul_smul]
      ext y
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← sub_eq_zero]
      ring_nf
      simp only [hs2]
      ring_nf
      simp only [h7, h34, h34']
      ring

end Papers.arxiv_2402_12356
