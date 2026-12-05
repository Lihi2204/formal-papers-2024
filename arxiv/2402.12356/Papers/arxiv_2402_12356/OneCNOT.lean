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
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Characterization of One-CNOT Controlled Unitaries (Section 2.2)

This module formalizes the one-CNOT characterization in Section 2.2 of Ben Zindorf and Sougato Bose,
*All You Need is pi: Quantum Computing with Hermitian Gates* (`arXiv:2402.12356`):

## Main results

* `Papers.arxiv_2402_12356.lem_1cx_gen_struct`: Lemma 5 (`lem:1cx_gen_struct`) — canonical form
  of any single-controlled unitary implementable with one CNOT.
* `Papers.arxiv_2402_12356.lem_rpi_if_1cx`: Lemma 6 (`lem:rpi_if_1cx`) — necessity of
  `U = e^{iψ} Π(v)` for one-CNOT implementability.
* `Papers.arxiv_2402_12356.thm_1CNOT_iff`: Theorem 1 (`thm:1CNOT_iff`) — exact characterization
  of single-controlled `U(2)` gates implementable with one CNOT gate.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

/-- Reversing the direction of a `CNOT` via `H ⊗ H`. -/
private lemma cnotAt_swap_eq_hadamard_conj {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    cnotAt t c h.symm =
      place1 c Cslib.Quantum.Gate.hadamard * place1 t Cslib.Quantum.Gate.hadamard *
        cnotAt c t h *
        place1 c Cslib.Quantum.Gate.hadamard * place1 t Cslib.Quantum.Gate.hadamard := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcore :
      Cslib.Quantum.place (wire2 (1 : Fin 2) 0 (by decide)) Cslib.Quantum.Gate.cnot =
        place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard *
          place1 (1 : Fin 2) Cslib.Quantum.Gate.hadamard *
          Cslib.Quantum.Gate.cnot *
          place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard *
          place1 (1 : Fin 2) Cslib.Quantum.Gate.hadamard := by
    have hH2 (q : Fin 2) (x : Fin 2 → Bool) :
        Cslib.Quantum.unitaryEquiv (place1 q Cslib.Quantum.Gate.hadamard) (Cslib.Quantum.ket x) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (Cslib.Quantum.ket (Function.update x q false) +
              (if x q then (-1 : ℂ) else 1) • Cslib.Quantum.ket (Function.update x q true)) := by
      ext y
      change ((place1 q Cslib.Quantum.Gate.hadamard : Matrix _ _ ℂ).mulVec
        (Cslib.Quantum.ket x).ofLp) y = _
      rw [Matrix.mulVec, dotProduct]
      simp only [Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, place1_apply, Cslib.Quantum.Gate.hadamard_apply,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      by_cases hoff : ∀ j : Fin 2, j ≠ q → y j = x j
      · simp only [eq_true hoff, ↓reduceIte]
        have hiff (b : Bool) : y = Function.update x q b ↔ y q = b := by
          constructor
          · intro hy; rw [hy]; simp
          · intro hyq; funext j; by_cases hj : j = q
            · subst hj; simpa using hyq
            · rw [Function.update_of_ne hj]; exact hoff j hj
        rw [if_congr (hiff false) rfl rfl, if_congr (hiff true) rfl rfl]
        cases y q <;> cases x q <;> simp
      · have hf : y ≠ Function.update x q false := fun hy =>
          hoff fun j hj => by rw [hy, Function.update_of_ne hj]
        have ht : y ≠ Function.update x q true := fun hy =>
          hoff fun j hj => by rw [hy, Function.update_of_ne hj]
        simp only [eq_false hoff, eq_false hf, eq_false ht, ↓reduceIte, mul_zero, add_zero]
    have hC01 (x : Fin 2 → Bool) :
        Cslib.Quantum.unitaryEquiv Cslib.Quantum.Gate.cnot (Cslib.Quantum.ket x) =
          Cslib.Quantum.ket (Function.update x 1 (x 1 ^^ x 0)) := by
      ext y
      change ((Cslib.Quantum.Gate.cnot : Matrix _ _ ℂ).mulVec (Cslib.Quantum.ket x).ofLp) y = _
      rw [Matrix.mulVec, dotProduct]
      simp only [Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Cslib.Quantum.Gate.cnot_apply]
    have hC10 (x : Fin 2 → Bool) :
        Cslib.Quantum.unitaryEquiv
            (Cslib.Quantum.place (wire2 (1 : Fin 2) 0 (by decide)) Cslib.Quantum.Gate.cnot)
            (Cslib.Quantum.ket x) =
          Cslib.Quantum.ket (Function.update x 0 (x 0 ^^ x 1)) := by
      ext y
      change ((place2 (1 : Fin 2) 0 (by decide) Cslib.Quantum.Gate.cnot : Matrix _ _ ℂ).mulVec
        (Cslib.Quantum.ket x).ofLp) y = _
      rw [Matrix.mulVec, dotProduct]
      simp only [Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, place2_apply, Cslib.Quantum.Gate.cnot_apply]
      have hvac : ∀ j : Fin 2, j ≠ 1 → j ≠ 0 → y j = x j := by
        intro j h1 h0; fin_cases j <;> simp_all
      simp only [eq_true hvac, ↓reduceIte]
      refine if_congr ?_ rfl rfl
      simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Function.update_apply]
      exact ⟨fun ⟨h1, h0⟩ => ⟨h0, h1⟩, fun ⟨h0, h1⟩ => ⟨h1, h0⟩⟩
    apply Subtype.ext; ext y x
    have hket : ∀ x : Fin 2 → Bool,
        Cslib.Quantum.unitaryEquiv
            (Cslib.Quantum.place (wire2 (1 : Fin 2) 0 (by decide)) Cslib.Quantum.Gate.cnot)
            (Cslib.Quantum.ket x) =
          Cslib.Quantum.unitaryEquiv
            (place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard *
              place1 (1 : Fin 2) Cslib.Quantum.Gate.hadamard *
              Cslib.Quantum.Gate.cnot *
              place1 (0 : Fin 2) Cslib.Quantum.Gate.hadamard *
              place1 (1 : Fin 2) Cslib.Quantum.Gate.hadamard)
            (Cslib.Quantum.ket x) := by
      intro x
      have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [hx]
      have u0 (a b v : Bool) : Function.update ![a, b] 0 v = ![v, b] := by
        funext i; fin_cases i <;> rfl
      have u1 (a b v : Bool) : Function.update ![a, b] 1 v = ![a, v] := by
        funext i; fin_cases i <;> rfl
      have v0 (a b : Bool) : (![a, b] : Fin 2 → Bool) 0 = a := rfl
      have v1 (a b : Bool) : (![a, b] : Fin 2 → Bool) 1 = b := rfl
      cases x 0 <;> cases x 1 <;>
        · simp only [Cslib.Quantum.unitaryEquiv_mul, hC10, hH2, hC01, u0, u1, v0, v1,
            Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
            ↓reduceIte, map_smul, map_add, smul_add, smul_smul]
          ext z
          simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [← sub_eq_zero]
          ring_nf
          have hs4 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 = 1 / 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
          simp only [hs4]
          ring
    have hx := congrFun (congrArg WithLp.ofLp (hket x)) y
    simpa [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply] using hx
  -- Now transport `hcore` along `place (wire2 c t h)`!
  have hcomp_place {k : ℕ} (A : Fin k ↪ Fin 2) (G : Cslib.Quantum.Gate k) :
      Cslib.Quantum.place (wire2 c t h) (Cslib.Quantum.place A G) =
        Cslib.Quantum.place (A.trans (wire2 c t h)) G := by
    apply Subtype.ext
    ext y x
    rw [Cslib.Quantum.place_apply, Cslib.Quantum.place_apply]
    by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j
    · simp only [eq_true h1, ↓reduceIte, Cslib.Quantum.place_apply]
      have hiff :
          (∀ j : Fin 2, (¬∃ i : Fin k, A i = j) → (y ∘ wire2 c t h) j = (x ∘ wire2 c t h) j) ↔
          (∀ j : Fin n, (¬∃ i : Fin k, (A.trans (wire2 c t h)) i = j) → y j = x j) := by
        constructor
        · intro h2 j hj
          by_cases hmem : ∃ m : Fin 2, wire2 c t h m = j
          · rcases hmem with ⟨m, rfl⟩
            exact h2 m fun ⟨i, hi⟩ =>
              hj ⟨i, by simpa [Function.Embedding.trans_apply] using congrArg (wire2 c t h) hi⟩
          · exact h1 j hmem
        · intro h2 m hm
          exact h2 (wire2 c t h m) fun ⟨i, hi⟩ => hm ⟨i, (wire2 c t h).injective hi⟩
      rw [if_congr hiff rfl rfl]
      rfl
    · have h2 : ¬(∀ j : Fin n, (¬∃ i : Fin k, (A.trans (wire2 c t h)) i = j) → y j = x j) := by
        intro h2; apply h1; intro j hj
        exact h2 j fun ⟨i, hi⟩ => hj ⟨A i, hi⟩
      rw [Cslib.Quantum.place_apply]
      simp only [eq_false h1, eq_false h2, ↓reduceIte]
  have hmap := congrArg (Cslib.Quantum.place (wire2 c t h)) hcore
  simp only [map_mul, place1_eq_place, hcomp_place] at hmap
  have hw_swap : (wire2 (1 : Fin 2) 0 (by decide)).trans (wire2 c t h) = wire2 t c h.symm := by
    ext i; fin_cases i <;> rfl
  have hw0 : (wire1 (0 : Fin 2)).trans (wire2 c t h) = wire1 c := by
    ext i; fin_cases i; rfl
  have hw1 : (wire1 (1 : Fin 2)).trans (wire2 c t h) = wire1 t := by
    ext i; fin_cases i; rfl
  rw [hw_swap, hw0, hw1] at hmap
  exact hmap

/-- Any 2-qubit circuit with zero CNOT gates and only single-qubit gates factors as
`[U_c]_c [U_t]_t`. -/
private lemma circuit_no_cnot_eq_prod {c t : Fin 2} (h : c ≠ t)
    (C : Cslib.Quantum.Circuit 2) (huse : UsesOnlySingleQubitAndCNOT C) (h0 : cnotCount C = 0) :
    ∃ Uc Ut : Cslib.Quantum.Gate 1, C.matrix = place1 c Uc * place1 t Ut := by
  induction C with
  | nil =>
    exact ⟨1, 1, by simp⟩
  | cons g C ih =>
    have hg : IsSingleQubitGate g := by
      rcases huse g (List.mem_cons_self ..) with hsq | hcnot
      · exact hsq
      · exfalso
        rw [cnotCount_cons] at h0
        simp [hcnot] at h0
    have h0' : cnotCount C = 0 := by
      rw [cnotCount_cons] at h0
      split_ifs at h0 <;> omega
    obtain ⟨Uc, Ut, hC⟩ := ih (fun x hx => huse x (List.mem_cons_of_mem _ hx)) h0'
    rw [Cslib.Quantum.Circuit.matrix_cons, hC]
    rcases g with ⟨arity, gate, wires⟩
    change arity = 1 at hg
    subst hg
    have hw : wires 0 = c ∨ wires 0 = t := by
      fin_cases c <;> fin_cases t <;> try exact (h rfl).elim
      · cases wires 0 using Fin.cases with
        | zero => left; rfl
        | succ j => right; fin_cases j; rfl
      · cases wires 0 using Fin.cases with
        | zero => right; rfl
        | succ j => left; fin_cases j; rfl
    rcases hw with hwc | hwt
    · have hw_eq : wires = wire1 c := Function.Embedding.ext fun i => by fin_cases i; exact hwc
      refine ⟨Uc * gate, Ut, ?_⟩
      change place1 c Uc * place1 t Ut * Cslib.Quantum.place wires gate = _
      rw [hw_eq, show Cslib.Quantum.place (wire1 c) gate = place1 c gate from rfl,
        mul_assoc, place1_comm h.symm, ← mul_assoc, ← map_mul]
    · have hw_eq : wires = wire1 t := Function.Embedding.ext fun i => by fin_cases i; exact hwt
      refine ⟨Uc, Ut * gate, ?_⟩
      change place1 c Uc * place1 t Ut * Cslib.Quantum.place wires gate = _
      rw [hw_eq, show Cslib.Quantum.place (wire1 t) gate = place1 t gate from rfl,
        mul_assoc, ← map_mul]

/-- Any 2-qubit circuit with one CNOT gate (in either direction) and arbitrary single-qubit gates
has the generic form `[U₄]_t [U₃]_c [X]^c_t [U₁]_c [U₂]_t`. -/
private lemma circuit_one_cnot_generic {c t : Fin 2} (h : c ≠ t)
    (C : Cslib.Quantum.Circuit 2) (huse : UsesOnlySingleQubitAndCNOT C) (h1 : cnotCount C = 1) :
    ∃ U₁ U₂ U₃ U₄ : Cslib.Quantum.Gate 1,
      C.matrix = place1 t U₄ * place1 c U₃ * cnotAt c t h * place1 c U₁ * place1 t U₂ := by
  induction C with
  | nil =>
    simp [cnotCount_nil] at h1
  | cons g C ih =>
    by_cases hgc : IsCNOTGate g
    · have hC0 : cnotCount C = 0 := by
        rw [cnotCount_cons] at h1
        simp only [eq_true hgc, ↓reduceIte] at h1
        omega
      obtain ⟨U₃, U₄, hC⟩ :=
        circuit_no_cnot_eq_prod h C (fun x hx => huse x (List.mem_cons_of_mem _ hx)) hC0
      rw [Cslib.Quantum.Circuit.matrix_cons, hC, place1_comm h]
      rcases g with ⟨arity, gate, wires⟩
      rcases hgc with ⟨har, hgate⟩
      dsimp at har hgate
      subst har
      dsimp at hgate
      subst hgate
      have hw : wires = wire2 c t h ∨ wires = wire2 t c h.symm := by
        have hne : wires 0 ≠ wires 1 := fun heq => Fin.zero_ne_one (wires.injective heq)
        have hcases (x : Fin 2) : x = c ∨ x = t := by
          fin_cases c <;> fin_cases t <;> fin_cases x <;>
            first | exact (h rfl).elim | exact Or.inl rfl | exact Or.inr rfl
        rcases hcases (wires 0) with h0 | h0 <;> rcases hcases (wires 1) with h1' | h1'
        · exact (hne (h0.trans h1'.symm)).elim
        · left; exact Function.Embedding.ext fun i => by
            fin_cases i
            · exact h0
            · exact h1'
        · right; exact Function.Embedding.ext fun i => by
            fin_cases i
            · exact h0
            · exact h1'
        · exact (hne (h0.trans h1'.symm)).elim
      rcases hw with rfl | rfl
      · refine ⟨1, 1, U₃, U₄, ?_⟩
        simp [Cslib.Quantum.PlacedGate.matrix, cnotAt_eq_place2, place2_eq_place]
      · refine ⟨Cslib.Quantum.Gate.hadamard, Cslib.Quantum.Gate.hadamard,
          U₃ * Cslib.Quantum.Gate.hadamard, U₄ * Cslib.Quantum.Gate.hadamard, ?_⟩
        change place1 t U₄ * place1 c U₃ * cnotAt t c h.symm = _
        rw [cnotAt_swap_eq_hadamard_conj c t h]
        simp only [map_mul, mul_assoc]
        congr 1
        rw [← mul_assoc (place1 c U₃) (place1 c Cslib.Quantum.Gate.hadamard),
          ← mul_assoc (place1 t Cslib.Quantum.Gate.hadamard) (place1 c U₃),
          place1_comm h.symm, mul_assoc, mul_assoc,
          ← mul_assoc (place1 t Cslib.Quantum.Gate.hadamard) (place1 c Cslib.Quantum.Gate.hadamard),
          place1_comm h.symm, mul_assoc]
    · have hC1 : cnotCount C = 1 := by
        rw [cnotCount_cons] at h1
        simp only [eq_false hgc, ↓reduceIte, zero_add] at h1
        exact h1
      have hgsq : IsSingleQubitGate g := by
        rcases huse g (List.mem_cons_self ..) with hsq | hcnot
        · exact hsq
        · exact (hgc hcnot).elim
      obtain ⟨U₁, U₂, U₃, U₄, hC⟩ :=
        ih (fun x hx => huse x (List.mem_cons_of_mem _ hx)) hC1
      rw [Cslib.Quantum.Circuit.matrix_cons, hC]
      rcases g with ⟨arity, gate, wires⟩
      change arity = 1 at hgsq
      subst hgsq
      have hw : wires 0 = c ∨ wires 0 = t := by
        fin_cases c <;> fin_cases t <;> try exact (h rfl).elim
        · cases wires 0 using Fin.cases with
          | zero => left; rfl
          | succ j => right; fin_cases j; rfl
        · cases wires 0 using Fin.cases with
          | zero => right; rfl
          | succ j => left; fin_cases j; rfl
      rcases hw with hwc | hwt
      · have hw_eq : wires = wire1 c := Function.Embedding.ext fun i => by fin_cases i; exact hwc
        refine ⟨U₁ * gate, U₂, U₃, U₄, ?_⟩
        change place1 t U₄ * place1 c U₃ * cnotAt c t h * place1 c U₁ * place1 t U₂ *
          Cslib.Quantum.place wires gate = _
        rw [hw_eq, show Cslib.Quantum.place (wire1 c) gate = place1 c gate from rfl,
          mul_assoc _ (place1 t U₂), place1_comm h.symm U₂ gate, ← mul_assoc, map_mul]
        simp only [mul_assoc]
      · have hw_eq : wires = wire1 t := Function.Embedding.ext fun i => by fin_cases i; exact hwt
        refine ⟨U₁, U₂ * gate, U₃, U₄, ?_⟩
        change place1 t U₄ * place1 c U₃ * cnotAt c t h * place1 c U₁ * place1 t U₂ *
          Cslib.Quantum.place wires gate = _
        rw [hw_eq, show Cslib.Quantum.place (wire1 t) gate = place1 t gate from rfl,
          mul_assoc, map_mul]

/-- A diagonal `2 × 2` unitary matrix equals `e^{iη} P(ψ)`. -/
private lemma exists_phase_phaseGate_of_diag {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) :
    ∃ η ψ : ℝ, M = Complex.exp (Complex.I * (η : ℂ)) • phaseGate ψ := by
  have hunit := Matrix.mem_unitaryGroup_iff.mp hM
  have hn0 : ‖M 0 0‖ = 1 := by
    have h := congrFun (congrFun hunit 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h
    simp only [Matrix.star_apply, h01, zero_mul, add_zero, Complex.star_def, Complex.mul_conj'] at h
    have hsq : ‖M 0 0‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
    nlinarith [norm_nonneg (M 0 0)]
  have hn1 : ‖M 1 1‖ = 1 := by
    have h := congrFun (congrFun hunit 1) 1
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h
    simp only [Matrix.star_apply, h10, zero_mul, zero_add, Complex.star_def, Complex.mul_conj'] at h
    have hsq : ‖M 1 1‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
    nlinarith [norm_nonneg (M 1 1)]
  set η := Complex.arg (M 0 0)
  set ζ := Complex.arg (M 1 1)
  refine ⟨η, ζ - η, ?_⟩
  have hm0 : M 0 0 = Complex.exp (Complex.I * (η : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (M 0 0)
    rw [hn0, Complex.ofReal_one, one_mul] at h
    rw [← h]; congr 1; ring
  have hm1 : M 1 1 = Complex.exp (Complex.I * (ζ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (M 1 1)
    rw [hn1, Complex.ofReal_one, one_mul] at h
    rw [← h]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [phaseGate_apply, hm0]
  · simp [phaseGate_apply, h01]
  · simp [phaseGate_apply, h10]
  · simp only [Matrix.smul_apply, smul_eq_mul, phaseGate_apply, one_ne_zero, and_self,
      ↓reduceIte, ← Complex.exp_add, hm1]
    congr 1; push_cast; ring

/-- An anti-diagonal `2 × 2` unitary matrix equals `e^{iη} P(ψ) X`. -/
private lemma exists_phase_phaseGate_X_of_antidiag {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) :
    ∃ η ψ : ℝ, M = Complex.exp (Complex.I * (η : ℂ)) • (phaseGate ψ * pauliXMat) := by
  have hMX : M * pauliXMat ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ hM (piRot_mem_unitaryGroup isUnitVec_eX)
  have h01 : (M * pauliXMat) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliXMat_eq_piRot_eX, piRot_apply,
      eX_zero, eX_one, eX_two, h00]
  have h10 : (M * pauliXMat) 1 0 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliXMat_eq_piRot_eX, piRot_apply,
      eX_zero, eX_one, eX_two, h11]
  obtain ⟨η, ψ, h⟩ := exists_phase_phaseGate_of_diag hMX h01 h10
  refine ⟨η, ψ, ?_⟩
  have h' := congrArg (· * pauliXMat) h
  rw [Matrix.mul_assoc, show pauliXMat * pauliXMat = 1 from piRot_mul_self isUnitVec_eX,
    mul_one, Matrix.smul_mul] at h'
  exact h'

/-- **Lemma 5 (`lem:1cx_gen_struct`, `main.tex:486-488`)**: For any `U ∈ U(2)`, if `[U]^c_t` can
be implemented using a single `CNOT` gate, then it can be written as
`[U]^c_t = [P(ψ)]_c [U_b]_t [X]^c_t [U_a]_t` for some `U_a, U_b ∈ U(2)` and angle `ψ`. -/
theorem lem_1cx_gen_struct {c t : Fin 2} (h : c ≠ t) (U : Cslib.Quantum.Gate 1)
    (h1 : ImplementedWithOneCNOT (ctrl1 c t h U)) :
    ∃ (Ua Ub : Cslib.Quantum.Gate 1) (ψ : ℝ),
      ctrl1 c t h U = place1 c (phaseGateU ψ) * place1 t Ub * cnotAt c t h * place1 t Ua := by
  rcases h1 with ⟨C, huse, hcnot, γ, hCeq⟩
  obtain ⟨U₁, U₂, U₃, U₄, hCmat⟩ := circuit_one_cnot_generic h C huse hcnot
  set U₄' : Cslib.Quantum.Gate 1 := phaseMulGate (-γ) U₄
  have hEq : ctrl1 c t h U =
      place1 t U₄' * place1 c U₃ * cnotAt c t h * place1 c U₁ * place1 t U₂ := by
    apply Subtype.ext
    have hsmul : (place1 t U₄').val =
        Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) • (place1 t U₄).val := by
      ext y x
      simp only [place1_apply, U₄', phaseMulGate_val_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    have h1' : (place1 t U₄' * place1 c U₃ * cnotAt c t h * place1 c U₁ * place1 t U₂).val =
        Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) • C.matrix.val := by
      rw [hCmat]
      simp only [Submonoid.coe_mul, hsmul, Matrix.smul_mul]
    rw [h1', hCeq, smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * ((-γ : ℝ) : ℂ) + Complex.I * (γ : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  have hConj :
      place1 t U₄'⁻¹ * ctrl1 c t h U * place1 t U₂⁻¹ =
        place1 c U₃ * cnotAt c t h * place1 c U₁ := by
    rw [hEq, ← mul_assoc (place1 t U₄'⁻¹), ← mul_assoc (place1 t U₄'⁻¹),
      ← mul_assoc (place1 t U₄'⁻¹), ← mul_assoc (place1 t U₄'⁻¹), ← map_mul, inv_mul_cancel,
      map_one, one_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  let x₀ : Fin 2 → Bool := fun _ => false
  have hLHS (y : Fin 2 → Bool) (hyc : y c = true) :
      (place1 t U₄'⁻¹ * ctrl1 c t h U * place1 t U₂⁻¹).val y x₀ = 0 := by
    have hpres (A : Cslib.Quantum.Gate 1) (p q : Fin 2 → Bool) (hpq : p c ≠ q c) :
        (place1 t A).val p q = 0 := by
      rw [place1_apply]
      have hnot : ¬(∀ j : Fin 2, j ≠ t → p j = q j) := fun hall => hpq (hall c h)
      simp only [eq_false hnot, ↓reduceIte]
    have hpresC (p q : Fin 2 → Bool) (hpq : p c ≠ q c) :
        (ctrl1 c t h U).val p q = 0 := by
      rw [ctrl1_eq_multiCtrl, multiCtrl_apply]
      have hnot : ¬(∀ j : Fin 2, j ≠ t → p j = q j) := fun hall => hpq (hall c h)
      simp only [eq_false hnot, ↓reduceIte]
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzc : z c = false
    · have h1' : (∑ w : Fin 2 → Bool, (place1 t U₄'⁻¹).val y w *
          (ctrl1 c t h U).val w z) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hwc : w c = true
        · rw [hpresC w z (by simp [hwc, hzc]), mul_zero]
        · rw [hpres U₄'⁻¹ y w (by simp [hyc, hwc]), zero_mul]
      rw [h1', zero_mul]
    · rw [hpres U₂⁻¹ z x₀ (by simp [x₀, hzc]), mul_zero]
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := gate1OfUnitary.symm U₁
  let M₃ : Matrix (Fin 2) (Fin 2) ℂ := gate1OfUnitary.symm U₃
  have hU_entry (G : Cslib.Quantum.Gate 1) (a b : Bool) :
      G.val (fun _ => a) (fun _ => b) =
        (gate1OfUnitary.symm G : Matrix (Fin 2) (Fin 2) ℂ)
          (if a then 1 else 0) (if b then 1 else 0) := by
    have hG := gate1OfUnitary.apply_symm_apply G
    conv_lhs => rw [← hG]
    rw [gate1OfUnitary_apply]
    cases a <;> cases b <;> rfl
  have hct_cases (j : Fin 2) : j = c ∨ j = t := by
    fin_cases c <;> fin_cases t <;> fin_cases j <;>
      first | exact (h rfl).elim | exact Or.inl rfl | exact Or.inr rfl
  have hRHS_val (yt : Bool) :
      (place1 c U₃ * cnotAt c t h * place1 c U₁).val
        (Function.update (Function.update x₀ c true) t yt) x₀ =
      if yt then M₃ 1 1 * M₁ 1 0 else M₃ 1 0 * M₁ 0 0 := by
    set y : Fin 2 → Bool := Function.update (Function.update x₀ c true) t yt
    simp only [Submonoid.coe_mul, Matrix.mul_apply, place1_apply, cnotAt_eq_place2, place2_apply,
      Cslib.Quantum.Gate.cnot_apply]
    have hvac : ∀ p q : Fin 2 → Bool, ∀ j : Fin 2, j ≠ c → j ≠ t → p j = q j := fun _ _ j h1 h2 =>
      (hct_cases j).elim (fun hj => (h1 hj).elim) (fun hj => (h2 hj).elim)
    simp only [eq_true (hvac _ _), ↓reduceIte]
    let zstar : Fin 2 → Bool := Function.update x₀ c yt
    rw [Finset.sum_eq_single zstar]
    · let wstar : Fin 2 → Bool := Function.update zstar t yt
      rw [Finset.sum_eq_single wstar]
      · have hw1 : ∀ j, j ≠ c → y j = wstar j := by
          intro j hj
          have hjt : j = t := (hct_cases j).resolve_left hj
          subst hjt; simp [y, wstar]
        have hw2 : ![wstar c, wstar t] = Function.update ![zstar c, zstar t] 1
            ((![zstar c, zstar t] : Fin 2 → Bool) 1 ^^ (![zstar c, zstar t] : Fin 2 → Bool) 0) := by
          funext i; fin_cases i <;> simp [wstar, zstar, h, h.symm, x₀]
        have hz1 : ∀ j, j ≠ c → zstar j = x₀ j := fun j hj => Function.update_of_ne hj _ _
        simp only [eq_true hw1, eq_true hw2, eq_true hz1, ↓reduceIte, mul_one]
        have hyc : y c = true := by simp [y, h]
        have hwc : wstar c = yt := by simp [wstar, zstar, h]
        have hzc : zstar c = yt := by simp [zstar]
        have hxc : x₀ c = false := rfl
        rw [hyc, hwc, hzc, hxc, hU_entry U₃, hU_entry U₁]
        cases yt <;> simp [M₁, M₃]
      · intro w _ hwne
        by_cases h2 : ![w c, w t] = Function.update ![zstar c, zstar t] 1
            ((![zstar c, zstar t] : Fin 2 → Bool) 1 ^^ (![zstar c, zstar t] : Fin 2 → Bool) 0)
        · exfalso; apply hwne; funext j
          rcases hct_cases j with rfl | rfl
          · simpa [wstar, zstar, h] using congrFun h2 0
          · simpa [wstar, zstar, h, h.symm, x₀] using congrFun h2 1
        · simp only [eq_false h2, ↓reduceIte, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro z _ hzne
      by_cases hz1 : ∀ j, j ≠ c → z j = x₀ j
      · have hzt : z t = false := hz1 t h.symm
        have hzc : z c ≠ yt := by
          intro hzc; apply hzne; funext j
          by_cases hj : j = c
          · subst hj; simp [zstar, hzc]
          · dsimp only [zstar]; rw [Function.update_of_ne hj]; exact hz1 j hj
        have hsum0 : (∑ w : Fin 2 → Bool,
            (if ∀ j, j ≠ c → y j = w j then U₃.val (fun _ => y c) (fun _ => w c) else 0) *
            if ![w c, w t] = Function.update ![z c, z t] 1
                ((![z c, z t] : Fin 2 → Bool) 1 ^^ (![z c, z t] : Fin 2 → Bool) 0)
            then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hw1 : ∀ j, j ≠ c → y j = w j
          · have hwt : w t = yt := by simpa [y] using (hw1 t h.symm).symm
            have hnot : ![w c, w t] ≠ Function.update ![z c, z t] 1
                ((![z c, z t] : Fin 2 → Bool) 1 ^^ (![z c, z t] : Fin 2 → Bool) 0) := by
              intro heq
              have h1' := congrFun heq 1
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Function.update_self, hwt, hzt, Bool.false_xor] at h1'
              exact hzc h1'.symm
            simp only [eq_false hnot, ↓reduceIte, mul_zero]
          · simp only [eq_false hw1, ↓reduceIte, zero_mul]
        rw [hsum0, zero_mul]
      · simp only [eq_false hz1, ↓reduceIte, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hc0 : M₃ 1 0 * M₁ 0 0 = 0 := by
    have hval := hRHS_val false
    have hL := hLHS (Function.update (Function.update x₀ c true) t false) (by simp [h])
    rw [hConj] at hL
    simpa [hL] using hval.symm
  have hc1 : M₃ 1 1 * M₁ 1 0 = 0 := by
    have hval := hRHS_val true
    have hL := hLHS (Function.update (Function.update x₀ c true) t true) (by simp [h])
    rw [hConj] at hL
    simpa [hL] using hval.symm
  -- From unitarity of `M₁` and `M₃`, deduce both are diagonal or both are anti-diagonal!
  have hM1u : M₁ * star M₁ = 1 := Matrix.mem_unitaryGroup_iff.mp (gate1OfUnitary.symm U₁).2
  have hM1u' : star M₁ * M₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp (gate1OfUnitary.symm U₁).2
  have hM3u : M₃ * star M₃ = 1 := Matrix.mem_unitaryGroup_iff.mp (gate1OfUnitary.symm U₃).2
  have hM3u' : star M₃ * M₃ = 1 := Matrix.mem_unitaryGroup_iff'.mp (gate1OfUnitary.symm U₃).2
  have hzero_of_unit (M : Matrix (Fin 2) (Fin 2) ℂ) (hMu : M * star M = 1) (hMu' : star M * M = 1) :
      (M 0 0 = 0 → M 1 1 = 0) ∧ (M 1 0 = 0 → M 0 1 = 0) ∧
      (M 0 0 = 0 → M 1 0 ≠ 0) ∧ (M 1 0 = 0 → M 1 1 ≠ 0) ∧ (M 1 1 = 0 → M 1 0 ≠ 0) := by
    have hr0 := congrFun (congrFun hMu 0) 0
    have hr1 := congrFun (congrFun hMu 1) 1
    have hc0' := congrFun (congrFun hMu' 0) 0
    have hc1' := congrFun (congrFun hMu' 1) 1
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at hr0 hr1 hc0' hc1'
    simp only [Matrix.star_apply] at hr0 hr1 hc0' hc1'
    have h00_11 : M 0 0 * star (M 0 0) = M 1 1 * star (M 1 1) := by
      have h1' : M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = 1 := hr0
      have h2' : star (M 0 1) * M 0 1 + star (M 1 1) * M 1 1 = 1 := hc1'
      linear_combination h1' - h2'
    have h10_01 : M 1 0 * star (M 1 0) = M 0 1 * star (M 0 1) := by
      have h1' : M 1 0 * star (M 1 0) + M 1 1 * star (M 1 1) = 1 := hr1
      have h2' : star (M 0 1) * M 0 1 + star (M 1 1) * M 1 1 = 1 := hc1'
      linear_combination h1' - h2'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, zero_mul] at h00_11
      have := mul_eq_zero.mp h00_11.symm
      rcases this with h' | h'
      · exact h'
      · exact star_eq_zero.mp h'
    · intro h0
      rw [h0, zero_mul] at h10_01
      have := mul_eq_zero.mp h10_01.symm
      rcases this with h' | h'
      · exact h'
      · exact star_eq_zero.mp h'
    · intro h0 h10
      rw [h0, h10] at hc0'; simp at hc0'
    · intro h0 h11
      rw [h0, h11] at hr1; simp at hr1
    · intro h0 h10
      rw [h0, h10] at hr1; simp at hr1
  have hZ1 := hzero_of_unit M₁ hM1u hM1u'
  have hZ3 := hzero_of_unit M₃ hM3u hM3u'
  -- Helper: `[P(ψ)]_c` commutes with `cnotAt c t h`!
  have hP_comm_cnot (ψ : ℝ) :
      cnotAt c t h * place1 c (phaseGateU ψ) = place1 c (phaseGateU ψ) * cnotAt c t h := by
    apply Subtype.ext
    ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, place1_apply, cnotAt_eq_place2, place2_apply,
      Cslib.Quantum.Gate.cnot_apply]
    have hvac : ∀ p q : Fin 2 → Bool, ∀ j : Fin 2, j ≠ c → j ≠ t → p j = q j := fun _ _ j h1 h2 =>
      (hct_cases j).elim (fun hj => (h1 hj).elim) (fun hj => (h2 hj).elim)
    simp only [eq_true (hvac _ _), ↓reduceIte]
    have hP (a b : Bool) :
        (phaseGateU ψ).val (fun _ => a) (fun _ => b) =
          if a = b then if a then Complex.exp (Complex.I * (ψ : ℂ)) else 1 else 0 := by
      rw [phaseGateU_val_apply]
      cases a <;> cases b <;>
        simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp only [hP, ↓reduceIte, implies_true, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      by_cases hcnot_eq : ![y c, y t] = Function.update ![x c, x t] 1 (x t ^^ x c)
      · have hyc : y c = x c := by simpa using congrFun hcnot_eq 0
        rw [hyc]; split_ifs <;> ring
      · simp [hcnot_eq]
    · intro z _ hne
      by_cases h1 : ∀ j, j ≠ c → y j = z j
      · have hzc : y c ≠ z c := fun hc =>
          hne (funext fun j => if hj : j = c then (hj ▸ hc).symm else (h1 j hj).symm)
        simp only [eq_true h1, ↓reduceIte, hP, eq_false hzc, zero_mul]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro z _ hne
      by_cases h1 : ∀ j, j ≠ c → z j = x j
      · have hzc : z c ≠ x c := fun hc =>
          hne (funext fun j => if hj : j = c then hj ▸ hc else h1 j hj)
        simp only [eq_true h1, ↓reduceIte, hP, eq_false hzc, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- Helper: `[X]_c [X]^c_t [X]_c = [X]^c_t [X]_t`.
  have hXc_cnot_Xc :
      place1 c Cslib.Quantum.Gate.not * cnotAt c t h * place1 c Cslib.Quantum.Gate.not =
        cnotAt c t h * place1 t Cslib.Quantum.Gate.not := by
    apply Subtype.ext
    ext y x
    have hnot_apply (q : Fin 2) (p r : Fin 2 → Bool) :
        (place1 q Cslib.Quantum.Gate.not).val p r =
          if p = Function.update r q (!r q) then 1 else 0 := by
      rw [place1_apply, Cslib.Quantum.Gate.not_apply]
      have hiff : ((∀ j : Fin 2, j ≠ q → p j = r j) ∧
          (fun _ : Fin 1 => p q) = fun _ => !r q) ↔
          p = Function.update r q (!r q) := by
        constructor
        · rintro ⟨h1, h2⟩; funext j
          by_cases hj : j = q
          · subst hj; simpa using congrFun h2 0
          · rw [Function.update_of_ne hj]; exact h1 j hj
        · intro hp; subst hp
          exact ⟨fun j hj => Function.update_of_ne hj _ _, funext fun _ => by simp⟩
      by_cases h1 : ∀ j : Fin 2, j ≠ q → p j = r j
      · simp only [eq_true h1, ↓reduceIte]
        exact if_congr ⟨fun h2 => hiff.mp ⟨h1, h2⟩, fun hp => (hiff.mpr hp).2⟩ rfl rfl
      · have hne : p ≠ Function.update r q (!r q) := fun hp => h1 (hiff.mpr hp).1
        simp only [eq_false h1, eq_false hne, ↓reduceIte]
    have hcnot_apply (p r : Fin 2 → Bool) :
        (cnotAt c t h).val p r =
          if p = Function.update r t (r t ^^ r c) then 1 else 0 := by
      rw [cnotAt_eq_place2, place2_apply, Cslib.Quantum.Gate.cnot_apply]
      have hvac : ∀ j : Fin 2, j ≠ c → j ≠ t → p j = r j := fun j h1 h2 =>
        (hct_cases j).elim (fun hj => (h1 hj).elim) (fun hj => (h2 hj).elim)
      simp only [eq_true hvac, ↓reduceIte]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h1; funext j
        rcases hct_cases j with rfl | rfl
        · simpa [h] using congrFun h1 0
        · simpa [h, h.symm] using congrFun h1 1
      · intro hp; subst hp; funext i; fin_cases i <;> simp [h]
    simp only [Submonoid.coe_mul, Matrix.mul_apply, hnot_apply, hcnot_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine if_congr ?_ rfl rfl
    have hfun : Function.update
        (Function.update (Function.update x c (!x c)) t
          (Function.update x c (!x c) t ^^ Function.update x c (!x c) c)) c
        (!(Function.update (Function.update x c (!x c)) t
          (Function.update x c (!x c) t ^^ Function.update x c (!x c) c) c)) =
        Function.update (Function.update x t (!x t)) t
          (Function.update x t (!x t) t ^^ Function.update x t (!x t) c) := by
      funext j
      rcases hct_cases j with rfl | rfl
      · simp [h, h.symm]
      · simp only [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_self]
        cases x j <;> cases x c <;> rfl
    rw [hfun]
  by_cases h100 : M₁ 0 0 = 0
  · have h111 : M₁ 1 1 = 0 := hZ1.1 h100
    have h110_ne : M₁ 1 0 ≠ 0 := hZ1.2.2.1 h100
    have h311 : M₃ 1 1 = 0 := (mul_eq_zero.mp hc1).resolve_right h110_ne
    have h300 : M₃ 0 0 = 0 := by
      by_contra h300_ne
      have hhr0 := congrFun (congrFun hM3u 0) 0
      have hhc1 := congrFun (congrFun hM3u' 1) 1
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at hhr0 hhc1
      simp only [Matrix.star_apply, h311] at hhr0 hhc1
      have : M₃ 0 0 * star (M₃ 0 0) = 0 := by linear_combination hhr0 - hhc1
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h300_ne h0
      · exact h300_ne (star_eq_zero.mp h0)
    obtain ⟨η₁, ψ₁, hM1⟩ :=
      exists_phase_phaseGate_X_of_antidiag (gate1OfUnitary.symm U₁).2 h100 h111
    obtain ⟨η₃, ψ₃, hM3⟩ :=
      exists_phase_phaseGate_X_of_antidiag (gate1OfUnitary.symm U₃).2 h300 h311
    have hU1_eq : U₁ = phaseMulGate η₁ (phaseGateU ψ₁ * Cslib.Quantum.Gate.not) := by
      rw [← gate1OfUnitary.apply_symm_apply U₁, ← piRotGate_eX_eq_not]
      have hR : phaseMulGate η₁ (phaseGateU ψ₁ * piRotGate isUnitVec_eX) =
          gate1OfUnitary ⟨Complex.exp (Complex.I * (η₁ : ℂ)) • (phaseGate ψ₁ * pauliXMat),
            exp_I_smul_mem_unitaryGroup η₁
              (Submonoid.mul_mem _ (phaseGate_mem_unitaryGroup ψ₁)
                (piRot_mem_unitaryGroup isUnitVec_eX))⟩ := by
        apply Subtype.ext; ext y x
        have hmul : phaseGateU ψ₁ * piRotGate isUnitVec_eX =
            gate1OfUnitary ⟨phaseGate ψ₁ * pauliXMat,
              Submonoid.mul_mem _ (phaseGate_mem_unitaryGroup ψ₁)
                (piRot_mem_unitaryGroup isUnitVec_eX)⟩ := by
          rw [phaseGateU_eq_gate1, piRotGate_eq_gate1, ← map_mul]; rfl
        rw [hmul, phaseMulGate_val_apply, gate1OfUnitary_apply, gate1OfUnitary_apply]; rfl
      rw [hR]; congr 1; exact Subtype.ext hM1
    have hU3_eq : U₃ = phaseMulGate η₃ (phaseGateU ψ₃ * Cslib.Quantum.Gate.not) := by
      rw [← gate1OfUnitary.apply_symm_apply U₃, ← piRotGate_eX_eq_not]
      have hR : phaseMulGate η₃ (phaseGateU ψ₃ * piRotGate isUnitVec_eX) =
          gate1OfUnitary ⟨Complex.exp (Complex.I * (η₃ : ℂ)) • (phaseGate ψ₃ * pauliXMat),
            exp_I_smul_mem_unitaryGroup η₃
              (Submonoid.mul_mem _ (phaseGate_mem_unitaryGroup ψ₃)
                (piRot_mem_unitaryGroup isUnitVec_eX))⟩ := by
        apply Subtype.ext; ext y x
        have hmul : phaseGateU ψ₃ * piRotGate isUnitVec_eX =
            gate1OfUnitary ⟨phaseGate ψ₃ * pauliXMat,
              Submonoid.mul_mem _ (phaseGate_mem_unitaryGroup ψ₃)
                (piRot_mem_unitaryGroup isUnitVec_eX)⟩ := by
          rw [phaseGateU_eq_gate1, piRotGate_eq_gate1, ← map_mul]; rfl
        rw [hmul, phaseMulGate_val_apply, gate1OfUnitary_apply, gate1OfUnitary_apply]; rfl
      rw [hR]; congr 1; exact Subtype.ext hM3
    have hXP : Cslib.Quantum.Gate.not * phaseGateU ψ₁ =
        phaseMulGate ψ₁ (phaseGateU (-ψ₁) * Cslib.Quantum.Gate.not) := by
      rw [← piRotGate_eX_eq_not]
      have hL : piRotGate isUnitVec_eX * phaseGateU ψ₁ =
          gate1OfUnitary ⟨pauliXMat * phaseGate ψ₁,
            Submonoid.mul_mem _ (piRot_mem_unitaryGroup isUnitVec_eX)
              (phaseGate_mem_unitaryGroup ψ₁)⟩ := by
        rw [piRotGate_eq_gate1, phaseGateU_eq_gate1, ← map_mul]; rfl
      have hR : phaseMulGate ψ₁ (phaseGateU (-ψ₁) * piRotGate isUnitVec_eX) =
          gate1OfUnitary ⟨Complex.exp (Complex.I * (ψ₁ : ℂ)) • (phaseGate (-ψ₁) * pauliXMat),
            exp_I_smul_mem_unitaryGroup ψ₁
              (Submonoid.mul_mem _ (phaseGate_mem_unitaryGroup (-ψ₁))
                (piRot_mem_unitaryGroup isUnitVec_eX))⟩ := by
        apply Subtype.ext; ext y x
        have hmul : phaseGateU (-ψ₁) * piRotGate isUnitVec_eX =
            gate1OfUnitary ⟨phaseGate (-ψ₁) * pauliXMat,
              Submonoid.mul_mem _ (phaseGate_mem_unitaryGroup (-ψ₁))
                (piRot_mem_unitaryGroup isUnitVec_eX)⟩ := by
          rw [phaseGateU_eq_gate1, piRotGate_eq_gate1, ← map_mul]; rfl
        rw [hmul, phaseMulGate_val_apply, gate1OfUnitary_apply, gate1OfUnitary_apply]; rfl
      rw [hL, hR]; congr 1; apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Fin.zero_eta, Fin.mk_one, pauliXMat_eq_piRot_eX, piRot_apply, eX_zero, eX_one,
          eX_two, phaseGate_apply, Matrix.mul_apply, ← Complex.exp_add]
    have hPmul (a b : ℝ) : phaseGateU a * phaseGateU b = phaseGateU (a + b) := by
      rw [phaseGateU_eq_gate1, phaseGateU_eq_gate1, phaseGateU_eq_gate1, ← map_mul]
      congr 1; exact Subtype.ext (phaseGate_mul a b)
    have hplace_phase (q : Fin 2) (φ : ℝ) (G : Cslib.Quantum.Gate 1) :
        (place1 q (phaseMulGate φ G)).val =
          Complex.exp (Complex.I * (φ : ℂ)) • (place1 q G).val := by
      ext y x; simp only [place1_apply, phaseMulGate_val_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    refine ⟨Cslib.Quantum.Gate.not * U₂, phaseMulGate (η₁ + η₃ + ψ₁) U₄', ψ₃ - ψ₁, ?_⟩
    rw [hEq, hU1_eq, hU3_eq]
    apply Subtype.ext
    simp only [Submonoid.coe_mul, hplace_phase, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← Complex.exp_add]
    have hcore :
        place1 t U₄' * place1 c (phaseGateU ψ₃ * Cslib.Quantum.Gate.not) * cnotAt c t h *
          place1 c (phaseGateU ψ₁ * Cslib.Quantum.Gate.not) * place1 t U₂ =
        (⟨Complex.exp (Complex.I * (ψ₁ : ℂ)) •
          ((place1 c (phaseGateU (ψ₃ - ψ₁)) * place1 t U₄' * cnotAt c t h *
            place1 t (Cslib.Quantum.Gate.not * U₂) : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ),
          exp_I_smul_mem_unitaryGroup ψ₁
            (place1 c (phaseGateU (ψ₃ - ψ₁)) * place1 t U₄' * cnotAt c t h *
              place1 t (Cslib.Quantum.Gate.not * U₂)).2⟩ :
          Matrix.unitaryGroup (Fin 2 → Bool) ℂ) := by
      have h1' :
          place1 c (phaseGateU ψ₃ * Cslib.Quantum.Gate.not) * cnotAt c t h *
            place1 c (phaseGateU ψ₁ * Cslib.Quantum.Gate.not) =
          place1 c (phaseGateU ψ₃) *
            (place1 c (Cslib.Quantum.Gate.not * phaseGateU ψ₁)) *
            cnotAt c t h * place1 c Cslib.Quantum.Gate.not := by
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc (cnotAt c t h) (place1 c (phaseGateU ψ₁)), hP_comm_cnot ψ₁, mul_assoc]
      have h2' :
          (place1 c (phaseGateU ψ₃) * place1 c (Cslib.Quantum.Gate.not * phaseGateU ψ₁) *
            cnotAt c t h * place1 c Cslib.Quantum.Gate.not).val =
          Complex.exp (Complex.I * (ψ₁ : ℂ)) •
            (place1 c (phaseGateU (ψ₃ - ψ₁)) * cnotAt c t h *
              place1 t Cslib.Quantum.Gate.not).val := by
        rw [hXP]
        simp only [Submonoid.coe_mul, hplace_phase, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        have hstep :
            place1 c (phaseGateU ψ₃) *
              place1 c (phaseGateU (-ψ₁) * Cslib.Quantum.Gate.not) *
              cnotAt c t h * place1 c Cslib.Quantum.Gate.not =
            place1 c (phaseGateU (ψ₃ - ψ₁)) * cnotAt c t h *
              place1 t Cslib.Quantum.Gate.not := by
          rw [map_mul, ← mul_assoc (place1 c (phaseGateU ψ₃)), ← map_mul, hPmul,
            show ψ₃ + -ψ₁ = ψ₃ - ψ₁ by ring, mul_assoc (place1 c (phaseGateU (ψ₃ - ψ₁))),
            mul_assoc (place1 c (phaseGateU (ψ₃ - ψ₁))), hXc_cnot_Xc, ← mul_assoc]
        exact congrArg Subtype.val hstep
      apply Subtype.ext
      change (place1 t U₄' * place1 c (phaseGateU ψ₃ * Cslib.Quantum.Gate.not) * cnotAt c t h *
          place1 c (phaseGateU ψ₁ * Cslib.Quantum.Gate.not) * place1 t U₂).val =
        Complex.exp (Complex.I * (ψ₁ : ℂ)) •
          (place1 c (phaseGateU (ψ₃ - ψ₁)) * place1 t U₄' * cnotAt c t h *
            place1 t (Cslib.Quantum.Gate.not * U₂)).val
      calc (place1 t U₄' * place1 c (phaseGateU ψ₃ * Cslib.Quantum.Gate.not) * cnotAt c t h *
              place1 c (phaseGateU ψ₁ * Cslib.Quantum.Gate.not) * place1 t U₂).val
        _ = (place1 t U₄').val *
              (place1 c (phaseGateU ψ₃ * Cslib.Quantum.Gate.not) * cnotAt c t h *
                place1 c (phaseGateU ψ₁ * Cslib.Quantum.Gate.not)).val *
              (place1 t U₂).val := by
              simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        _ = (place1 t U₄').val *
              (Complex.exp (Complex.I * (ψ₁ : ℂ)) •
                (place1 c (phaseGateU (ψ₃ - ψ₁)) * cnotAt c t h *
                  place1 t Cslib.Quantum.Gate.not).val) *
              (place1 t U₂).val := by rw [h1', h2']
        _ = Complex.exp (Complex.I * (ψ₁ : ℂ)) •
              (place1 c (phaseGateU (ψ₃ - ψ₁)) * place1 t U₄' * cnotAt c t h *
                place1 t (Cslib.Quantum.Gate.not * U₂)).val := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]
              congr 1
              have hcomm :
                  place1 t U₄' *
                    (place1 c (phaseGateU (ψ₃ - ψ₁)) * cnotAt c t h *
                      place1 t Cslib.Quantum.Gate.not) * place1 t U₂ =
                  place1 c (phaseGateU (ψ₃ - ψ₁)) * place1 t U₄' * cnotAt c t h *
                    place1 t (Cslib.Quantum.Gate.not * U₂) := by
                rw [map_mul]
                simp only [← mul_assoc]
                rw [place1_comm h.symm]
              simpa only [Submonoid.coe_mul] using congrArg Subtype.val hcomm
    have hcoreVal := congrArg Subtype.val hcore
    simp only [Submonoid.coe_mul] at hcoreVal
    rw [hcoreVal, smul_smul, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
  · -- Case B: `M₁ 0 0 ≠ 0`, so both `M₁` and `M₃` are diagonal!
    have h310 : M₃ 1 0 = 0 := (mul_eq_zero.mp hc0).resolve_right h100
    have h301 : M₃ 0 1 = 0 := hZ3.2.1 h310
    have h311_ne : M₃ 1 1 ≠ 0 := hZ3.2.2.2.1 h310
    have h110 : M₁ 1 0 = 0 := (mul_eq_zero.mp hc1).resolve_left h311_ne
    have h101 : M₁ 0 1 = 0 := hZ1.2.1 h110
    obtain ⟨η₁, ψ₁, hM1⟩ := exists_phase_phaseGate_of_diag (gate1OfUnitary.symm U₁).2 h101 h110
    obtain ⟨η₃, ψ₃, hM3⟩ := exists_phase_phaseGate_of_diag (gate1OfUnitary.symm U₃).2 h301 h310
    have hU1_eq : U₁ = phaseMulGate η₁ (phaseGateU ψ₁) := by
      apply Subtype.ext; ext y x
      have hL : U₁.val y x =
          (gate1OfUnitary.symm U₁).val (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
        conv_lhs => rw [← gate1OfUnitary.apply_symm_apply U₁]
        rw [gate1OfUnitary_apply]
      rw [hL]
      have := congrFun (congrFun hM1 (fin1BoolEquivFin2 y)) (fin1BoolEquivFin2 x)
      simpa [phaseMulGate_val_apply, phaseGateU_val_apply] using this
    have hU3_eq : U₃ = phaseMulGate η₃ (phaseGateU ψ₃) := by
      apply Subtype.ext; ext y x
      have hL : U₃.val y x =
          (gate1OfUnitary.symm U₃).val (fin1BoolEquivFin2 y) (fin1BoolEquivFin2 x) := by
        conv_lhs => rw [← gate1OfUnitary.apply_symm_apply U₃]
        rw [gate1OfUnitary_apply]
      rw [hL]
      have := congrFun (congrFun hM3 (fin1BoolEquivFin2 y)) (fin1BoolEquivFin2 x)
      simpa [phaseMulGate_val_apply, phaseGateU_val_apply] using this
    have hPmul (a b : ℝ) : phaseGateU a * phaseGateU b = phaseGateU (a + b) := by
      rw [phaseGateU_eq_gate1, phaseGateU_eq_gate1, phaseGateU_eq_gate1, ← map_mul]
      congr 1; exact Subtype.ext (phaseGate_mul a b)
    have hplace_phase (q : Fin 2) (φ : ℝ) (G : Cslib.Quantum.Gate 1) :
        (place1 q (phaseMulGate φ G)).val =
          Complex.exp (Complex.I * (φ : ℂ)) • (place1 q G).val := by
      ext y x; simp only [place1_apply, phaseMulGate_val_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    refine ⟨U₂, phaseMulGate (η₁ + η₃) U₄', ψ₃ + ψ₁, ?_⟩
    rw [hEq, hU1_eq, hU3_eq]
    apply Subtype.ext
    simp only [Submonoid.coe_mul, hplace_phase, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.exp_add]
    have hphase_eq :
        Complex.I * (η₁ : ℂ) + Complex.I * (η₃ : ℂ) = Complex.I * ((η₁ + η₃ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hphase_eq]
    congr 1
    have hstep :
        place1 t U₄' * place1 c (phaseGateU ψ₃) * cnotAt c t h *
          place1 c (phaseGateU ψ₁) * place1 t U₂ =
        place1 c (phaseGateU (ψ₃ + ψ₁)) * place1 t U₄' * cnotAt c t h * place1 t U₂ := by
      rw [mul_assoc (place1 t U₄' * place1 c (phaseGateU ψ₃)), hP_comm_cnot ψ₁,
        ← mul_assoc (place1 t U₄' * place1 c (phaseGateU ψ₃)),
        mul_assoc (place1 t U₄'), ← map_mul, hPmul, place1_comm h.symm]
    exact congrArg Subtype.val hstep

/-- **Lemma 6 (`lem:rpi_if_1cx`, `main.tex:627-629`)**: Any `[U]^c_t` (`U ∈ U(2)`) which can be
implemented using one `CNOT` gate must satisfy `U = e^{iψ} Π(v)` for some unit vector `v` and
angle `ψ`. -/
theorem lem_rpi_if_1cx {c t : Fin 2} (h : c ≠ t) (U : Cslib.Quantum.Gate 1)
    (h1 : ImplementedWithOneCNOT (ctrl1 c t h U)) :
    ∃ (v : Fin 3 → ℝ) (hv : IsUnitVec v) (ψ : ℝ),
      U = phaseMulGate ψ (piRotGate hv) := by
  obtain ⟨Ua, Ub, ψ, hEq⟩ := lem_1cx_gen_struct h U h1
  -- Evaluate the control-`|0⟩` and control-`|1⟩` blocks of `hEq`!
  have hblock (xc : Bool) (yt xt : Bool) :
      (ctrl1 c t h U).val
        (Function.update (fun _ => xc) t yt) (Function.update (fun _ => xc) t xt) =
      if xc then U.val (fun _ => yt) (fun _ => xt)
      else if yt = xt then 1 else 0 := by
    rw [ctrl1_eq_multiCtrl, multiCtrl_apply]
    have hoff : ∀ j : Fin 2, j ≠ t →
        Function.update (fun _ => xc) t yt j =
          Function.update (fun _ => xc) t xt j := fun j hj => by
      simp [Function.update_of_ne hj]
    simp [eq_true hoff, Function.update_of_ne h]
  have hRHS_block (xc : Bool) (yt xt : Bool) :
      (place1 c (phaseGateU ψ) * place1 t Ub * cnotAt c t h * place1 t Ua).val
        (Function.update (fun _ => xc) t yt) (Function.update (fun _ => xc) t xt) =
      if xc then
        Complex.exp (Complex.I * (ψ : ℂ)) *
          (Ub * Cslib.Quantum.Gate.not * Ua).val (fun _ => yt) (fun _ => xt)
      else
        (Ub * Ua).val (fun _ => yt) (fun _ => xt) := by
    have hfactor :
        place1 c (phaseGateU ψ) * place1 t Ub * cnotAt c t h * place1 t Ua =
          place1 c (phaseGateU ψ) * place1 t Ub *
            ctrl1 c t h Cslib.Quantum.Gate.not * place1 t Ua := by
      rw [ctrl1_not_eq_cnotAt]
    rw [hfactor]
    -- Rewrite using `place1_conj_multiCtrl`:
    have hstep :
        place1 t Ub * ctrl1 c t h Cslib.Quantum.Gate.not * place1 t Ua =
          place1 t (Ub * Ua) * ctrl1 c t h (Ua⁻¹ * Cslib.Quantum.Gate.not * Ua) := by
      have h1' := place1_conj_multiCtrl ({c} : Finset (Fin 2)) t (by simp [h.symm])
        Ua⁻¹ Cslib.Quantum.Gate.not
      rw [inv_inv] at h1'
      rw [ctrl1_eq_multiCtrl, ctrl1_eq_multiCtrl, ← h1', map_mul]
      have hinv : place1 t Ua * place1 t Ua⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc place1 t Ub * multiCtrl {c} t (by simp [h.symm]) Cslib.Quantum.Gate.not * place1 t Ua
        _ = place1 t Ub * (place1 t Ua * place1 t Ua⁻¹) *
              multiCtrl {c} t (by simp [h.symm]) Cslib.Quantum.Gate.not * place1 t Ua := by
              rw [hinv, mul_one]
        _ = place1 t Ub * place1 t Ua *
              (place1 t Ua⁻¹ * multiCtrl {c} t (by simp [h.symm]) Cslib.Quantum.Gate.not *
                place1 t Ua) := by simp [mul_assoc]
    have hrew :
        place1 c (phaseGateU ψ) * place1 t Ub * ctrl1 c t h Cslib.Quantum.Gate.not * place1 t Ua =
          place1 c (phaseGateU ψ) *
            (place1 t (Ub * Ua) * ctrl1 c t h (Ua⁻¹ * Cslib.Quantum.Gate.not * Ua)) := by
      rw [← hstep]; simp [mul_assoc]
    rw [hrew]
    -- Evaluate on `(Function.update (fun _ => xc) t yt, Function.update (fun _ => xc) t xt)`.
    set y : Fin 2 → Bool := Function.update (fun _ => xc) t yt
    set x : Fin 2 → Bool := Function.update (fun _ => xc) t xt
    have hP_entry (a b : Bool) :
        (phaseGateU ψ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
          if a = b then if a then Complex.exp (Complex.I * (ψ : ℂ)) else 1 else 0 := by
      rw [phaseGateU_val_apply]
      cases a <;> cases b <;>
        simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
    have hP_mul (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
        ((place1 c (phaseGateU ψ)).val * M) y x =
          (if xc then Complex.exp (Complex.I * (ψ : ℂ)) else 1) * M y x := by
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [place1_apply]
        have hyc : y c = xc := by simp [y, h]
        simp only [implies_true, ↓reduceIte, hyc, hP_entry]
      · intro z _ hne
        rw [place1_apply]
        by_cases h1' : ∀ j : Fin 2, j ≠ c → y j = z j
        · have hzc : y c ≠ z c := fun hc =>
            hne (funext fun j => if hj : j = c then (hj ▸ hc).symm else (h1' j hj).symm)
          simp only [eq_true h1', ↓reduceIte, hP_entry, eq_false hzc, zero_mul]
        · simp only [eq_false h1', ↓reduceIte, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Submonoid.coe_mul, hP_mul]
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Finset.sum_subset (s₁ := {Function.update x t true, Function.update x t false})
      (Finset.subset_univ _)]
    · have hne' : Function.update x t true ≠ Function.update x t false := by
        intro heq; have := congrFun heq t; simp at this
      rw [Finset.sum_pair hne']
      simp only [place1_apply, ctrl1_eq_multiCtrl, multiCtrl_apply, Finset.mem_singleton,
        forall_eq]
      have h1 (b : Bool) : ∀ j : Fin 2, j ≠ t → y j = Function.update x t b j := fun j hj => by
        simp [y, x, Function.update_of_ne hj]
      have h2 (b : Bool) : ∀ j : Fin 2, j ≠ t → Function.update x t b j = x j := fun j hj =>
        Function.update_of_ne hj _ _
      have hxc' : x c = xc := by simp [x, h]
      have hyt' : y t = yt := by simp [y]
      have hxt' : x t = xt := by simp [x]
      simp only [eq_true (h1 true), eq_true (h1 false), eq_true (h2 true), eq_true (h2 false),
        ↓reduceIte, hxc', hyt', hxt', Function.update_self]
      cases xc
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        cases xt <;> simp
      · simp only [↓reduceIte]
        congr 1
        have hprod : Ub * Ua * (Ua⁻¹ * Cslib.Quantum.Gate.not * Ua) =
            Ub * Cslib.Quantum.Gate.not * Ua := by
          simp [mul_assoc]
        rw [← hprod, Submonoid.coe_mul, Matrix.mul_apply]
        exact (Fintype.sum_bool (fun b =>
            (Ub * Ua).val (fun _ => yt) (fun _ => b) *
            (Ua⁻¹ * Cslib.Quantum.Gate.not * Ua).val (fun _ => b) (fun _ => xt))).symm.trans
          (Fintype.sum_equiv eqv1 _
            (fun z => (Ub * Ua).val (fun _ => yt) z *
              (Ua⁻¹ * Cslib.Quantum.Gate.not * Ua).val z (fun _ => xt))
            (fun _ => rfl))
    · intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [ctrl1_eq_multiCtrl, multiCtrl_apply]
      have hnot : ¬(∀ j : Fin 2, j ≠ t → z j = x j) := by
        intro hzx
        cases hzt : z t
        · apply hz.2; funext j; by_cases hj : j = t
          · subst hj; simp [hzt]
          · rw [Function.update_of_ne hj]; exact hzx j hj
        · apply hz.1; funext j; by_cases hj : j = t
          · subst hj; simp [hzt]
          · rw [Function.update_of_ne hj]; exact hzx j hj
      simp only [eq_false hnot, ↓reduceIte, mul_zero]
  have hUbUa : Ub * Ua = 1 := by
    apply Subtype.ext
    ext y x
    have hL := hblock false (y 0) (x 0)
    have hR := hRHS_block false (y 0) (x 0)
    rw [hEq] at hL
    have heq := hL.symm.trans hR
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hy : y = (fun _ => y 0) := funext fun i => by fin_cases i; rfl
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hy, hx, Submonoid.coe_one, Matrix.one_apply]
    exact heq.symm.trans (if_congr ⟨fun h' => funext fun _ => h', fun h' => congrFun h' 0⟩ rfl rfl)
  have hUb : Ub = Ua⁻¹ := eq_inv_of_mul_eq_one_left hUbUa
  have hU_conj : U = phaseMulGate ψ (Ua⁻¹ * Cslib.Quantum.Gate.not * Ua) := by
    apply Subtype.ext
    ext y x
    have hL := hblock true (y 0) (x 0)
    have hR := hRHS_block true (y 0) (x 0)
    rw [hEq, hUb] at hL
    rw [hUb] at hR
    have heq := hL.symm.trans hR
    simp only [↓reduceIte] at heq
    have hy : y = (fun _ => y 0) := funext fun i => by fin_cases i; rfl
    have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
    rw [hy, hx]
    exact heq
  set W : Matrix.unitaryGroup (Fin 2) ℂ := gate1OfUnitary.symm Ua⁻¹
  set v : Fin 3 → ℝ := TauCeti.pauliRotation W *ᵥ eX
  have hv : IsUnitVec v := by
    change v ⬝ᵥ v = 1
    rw [TauCeti.dotProduct_pauliRotation_mulVec]
    exact isUnitVec_eX
  refine ⟨v, hv, ψ, ?_⟩
  rw [hU_conj]
  congr 1
  rw [← piRotGate_eX_eq_not]
  have hpauli := TauCeti.pauli_pauliRotation_mulVec (U := W) eX
  have hstarW : star (W : Matrix (Fin 2) (Fin 2) ℂ) =
      (gate1OfUnitary.symm Ua : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hinv : W⁻¹ = gate1OfUnitary.symm Ua := by simp [W, ← map_inv]
    rw [← hinv]; rfl
  rw [hstarW] at hpauli
  have hUa_inv : Ua⁻¹ = gate1OfUnitary W := (gate1OfUnitary.apply_symm_apply Ua⁻¹).symm
  have hUa_eq : Ua = gate1OfUnitary (gate1OfUnitary.symm Ua) :=
    (gate1OfUnitary.apply_symm_apply Ua).symm
  rw [hUa_inv, piRotGate_eq_gate1, piRotGate_eq_gate1]
  conv_lhs => rw [hUa_eq]
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  exact hpauli.symm

/-- **Theorem 1 (`thm:1CNOT_iff`, `main.tex:644-646`)**: A single-controlled unitary gate
`[U]^c_t` (`U ∈ U(2)`) can be implemented using one `CNOT` gate if and only if
`U = e^{iψ} Π(v)` for some unit vector `v` and angle `ψ`. -/
theorem thm_1CNOT_iff {c t : Fin 2} (h : c ≠ t) (U : Cslib.Quantum.Gate 1) :
    ImplementedWithOneCNOT (ctrl1 c t h U) ↔
      ∃ (v : Fin 3 → ℝ) (hv : IsUnitVec v) (ψ : ℝ),
        U = phaseMulGate ψ (piRotGate hv) := by
  constructor
  · exact lem_rpi_if_1cx h U
  · rintro ⟨v, hv, ψ, rfl⟩
    obtain ⟨vM, hM⟩ := midpointAxes_nonempty hv isUnitVec_eX
    let C : Cslib.Quantum.Circuit 2 :=
      [mkGate1 t (piRotGate hM.1), mkCNOT c t h, mkGate1 c (phaseGateU ψ),
        mkGate1 t (piRotGate hM.1)]
    refine ⟨C, ?_, ?_, 0, ?_⟩
    · intro g hg
      simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (isCNOTGate_mkCNOT c t h)
      · exact Or.inl rfl
      · exact Or.inl rfl
    · simp only [C, cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
        not_isCNOTGate_mkGate1, ↓reduceIte]
    · simp only [C, Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
        mkGate1_matrix, mkCNOT_matrix, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      rw [circuit_crpi c t h ψ hv hM]

end Papers.arxiv_2402_12356
