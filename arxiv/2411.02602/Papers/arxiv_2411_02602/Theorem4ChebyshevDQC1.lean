module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Papers.arxiv_2411_02602.SpectralAndGap
public import Papers.arxiv_2411_02602.MarriottWatrousCircuit
public import Papers.arxiv_2411_02602.AffineShift
public import Mathlib.RingTheory.Polynomial.Chebyshev

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled Szegedy/Chebyshev Walk Family for `DQC₁`

This module constructs the controlled Szegedy/Marriott–Watrous walk circuit family
`chebWalkFamily` for the `BPP^A ⊆ BPP^{DQC₁}` direction of Theorem 4 of Rhodes, Slezak, Chowdhury,
and Subaşı (`arXiv:2411.02602`, Section 3, `main.tex:404-441`): given any
`InputGeneratedCircuitFamily` `D`, builds an input-generated circuit family on inputs
`encPair encBits encUnary (x, d)` using `2 * D.ancillaLength x + 2` pure ancillas (preserving
`IsLogAncilla`) whose normalized trace equals
`(1 + (∑ i, (Chebyshev.T ℝ d).eval (2 * λ_i - 1)) / 2^{w(x)}) / 2`, where `λ_i` are the
eigenvalues of `D.acceptOp x`.

## Main definitions

* `Papers.arxiv_2411_02602.ctrlZPhaseCodes`, `Papers.arxiv_2411_02602.checkAncZeroFwd`,
  `Papers.arxiv_2411_02602.ctrlReflAncZeroCodes`, `Papers.arxiv_2411_02602.ctrlWalkStepCodes`,
  `Papers.arxiv_2411_02602.chebWalkGates`, `Papers.arxiv_2411_02602.chebWalkFamily`

## Main results

* `Papers.arxiv_2411_02602.adjoint_comp_walkPow_eq_chebyshev`
* `Papers.arxiv_2411_02602.chebWalkFamily_isLogAncilla`
* `Papers.arxiv_2411_02602.normTrace_chebWalkFamily`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open GateCode Turing.MultiTapeTM
open Finset Module Polynomial
open scoped InnerProductSpace

/-! ### Part 1: Controlled phase reflection and Szegedy/Chebyshev operator recurrence -/

section ControlledWalkCircuit

/-- Four-gate controlled reflection `H(0) · NOT(0) · CNOT(flag → 0) · H(0)`: applies phase `-1`
iff qubit `0` is `true` and qubit `flag` is `false`, and `+1` otherwise. -/
@[expose] def ctrlZPhaseCodes (flag : ℕ) : List GateCode :=
  [(true, 0, []), (false, 0, []), (false, 0, [flag]), (true, 0, [])]

private theorem eval_hadamard_zero_ket {N : ℕ} (hN0 : 0 < N) (y : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N [(true, 0, [])]) (ket y) =
      (1 / Real.sqrt 2 : ℂ) • ((if y ⟨0, hN0⟩ then (-1 : ℂ) else 1) • ket y +
        ket (Function.update y ⟨0, hN0⟩ (!y ⟨0, hN0⟩))) := by
  let pg : PlacedGate N :=
    ⟨1, Gate.hadamard, ⟨![⟨0, hN0⟩], fun i j _ => Subsingleton.elim i j⟩⟩
  have hto : GateCode.toPlacedGate? N (true, 0, []) = some pg := by
    simp [pg, GateCode.toPlacedGate?, hN0]
  have hcode : Circuit.ofCodes N [(true, 0, [])] = [pg] := by
    simp [Circuit.ofCodes, hto]
  rw [hcode, Circuit.eval_cons, Circuit.eval_nil]
  rw [GateCode.eval_toPlacedGate_hadamard_ket hto hN0 y, Fintype.sum_bool]
  cases hy : y ⟨0, hN0⟩
  · have hupd : Function.update y ⟨0, hN0⟩ false = y := by
      rw [← hy, Function.update_eq_self]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul, hupd,
      one_smul, smul_add, add_comm, one_div, Complex.ofReal_inv]
  · have hupd : Function.update y ⟨0, hN0⟩ true = y := by
      rw [← hy, Function.update_eq_self]
    simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hupd,
      one_mul, neg_one_mul, one_smul, smul_add, smul_neg, neg_smul, one_div,
      Complex.ofReal_inv, add_comm]

theorem eval_ctrlZPhaseCodes_ket {N flag : ℕ} (hN0 : 0 < N) (hflag : flag < N) (hne : flag ≠ 0)
    (y : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N (ctrlZPhaseCodes flag)) (ket y) =
      (if y ⟨0, hN0⟩ = true ∧ y ⟨flag, hflag⟩ = false then (-1 : ℂ) else 1) • ket y := by
  have hcl : IsClassical N [(false, 0, []), (false, 0, [flag])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega
  have hsplit : ctrlZPhaseCodes flag =
      [(true, 0, [])] ++ [(false, 0, []), (false, 0, [flag])] ++ [(true, 0, [])] := rfl
  rw [hsplit, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.eval_append, eval_hadamard_zero_ket hN0 y]
  set y' := Function.update y ⟨0, hN0⟩ (!y ⟨0, hN0⟩)
  have hne_fin : (⟨flag, hflag⟩ : Fin N) ≠ ⟨0, hN0⟩ := fun h => hne (congrArg Fin.val h)
  have hy'_flag : y' ⟨flag, hflag⟩ = y ⟨flag, hflag⟩ := by
    dsimp only [y']; rw [Function.update_of_ne hne_fin]
  have hy'_zero : y' ⟨0, hN0⟩ = !y ⟨0, hN0⟩ := by
    dsimp only [y']; rw [Function.update_self]
  have hy'' : Function.update y' ⟨0, hN0⟩ (!y' ⟨0, hN0⟩) = y := by
    funext q
    by_cases hq : q = ⟨0, hN0⟩
    · subst hq; simp [y']
    · simp [y', hq]
  have hmid (z : Fin N → Bool) (hzf : z ⟨flag, hflag⟩ = y ⟨flag, hflag⟩) :
      classicalRun [(false, 0, []), (false, 0, [flag])] z =
        if y ⟨flag, hflag⟩ then z else Function.update z ⟨0, hN0⟩ (!z ⟨0, hN0⟩) := by
    refine funext_readBit fun c => ?_
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
      GateCode.controls_mk, List.all_nil, List.all_cons, Bool.and_true]
    by_cases hc : c = 0
    · subst hc
      rw [readBit_of_lt _ hN0, readBit_of_lt _ hflag, hzf]
      cases hyf : y ⟨flag, hflag⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, readBit_of_lt _ hN0, Function.update_self, hN0,
          and_self, decide_true, Bool.true_and, Bool.xor_true]
        simp [hne]
      · simp only [↓reduceIte, readBit_of_lt _ hN0, hN0, and_self, decide_true, Bool.true_and,
          Bool.xor_true]
        simp [hne]
    · by_cases hlt : c < N
      · rw [readBit_of_lt _ hlt]
        have hcf : (⟨c, hlt⟩ : Fin N) ≠ ⟨0, hN0⟩ := fun h => hc (congrArg Fin.val h)
        cases y ⟨flag, hflag⟩ <;> simp [hc, readBit_of_lt _ hlt, hcf]
      · cases y ⟨flag, hflag⟩ <;> simp [hc, readBit_of_le _ (not_lt.mp hlt)]
  have hsqrt_sq : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hHy : Circuit.eval (Circuit.ofCodes N [(true, 0, [])]) (ket y) =
      (1 / Real.sqrt 2 : ℂ) • ((if y ⟨0, hN0⟩ then (-1 : ℂ) else 1) • ket y + ket y') :=
    eval_hadamard_zero_ket hN0 y
  have hHy' : Circuit.eval (Circuit.ofCodes N [(true, 0, [])]) (ket y') =
      (1 / Real.sqrt 2 : ℂ) • ((if !y ⟨0, hN0⟩ then (-1 : ℂ) else 1) • ket y' + ket y) := by
    have h := eval_hadamard_zero_ket hN0 y'
    rwa [hy'', hy'_zero] at h
  have hy_upd : Function.update y ⟨0, hN0⟩ (!y ⟨0, hN0⟩) = y' := rfl
  rw [map_smul, map_add, map_smul, map_smul, map_add, map_smul,
    Circuit.eval_ofCodes_ket hcl y, Circuit.eval_ofCodes_ket hcl y',
    hmid y rfl, hmid y' hy'_flag, hy_upd, hy'']
  cases hy0 : y ⟨0, hN0⟩ <;> cases hyf : y ⟨flag, hflag⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, hHy, hHy', hy0, Bool.not_false,
      one_smul, neg_smul, smul_add, smul_neg, false_and]
    simp only [smul_smul, hsqrt_sq]; module
  · simp only [Bool.false_eq_true, ↓reduceIte, hHy, hHy', hy0, Bool.not_false,
      one_smul, neg_smul, smul_add, smul_neg, false_and]
    simp only [smul_smul, hsqrt_sq]; module
  · simp only [↓reduceIte, Bool.false_eq_true, hHy, hHy', hy0, Bool.not_true,
      one_smul, neg_smul, smul_add, smul_neg, and_self]
    simp only [smul_smul, hsqrt_sq]; module
  · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, hHy, hHy', hy0, Bool.not_true,
      one_smul, neg_smul, smul_add, smul_neg, and_false]
    simp only [smul_smul, hsqrt_sq]; module

/-- Forward reversible computation of `flag = 𝟙[∀ j < a, anc_j = false]` on scratch wires
`s_base .. s_base + a`, restoring all `a` ancilla wires `anc_base .. anc_base + a - 1`. -/
@[expose] def checkAncZeroFwd (a s_base anc_base : ℕ) : List GateCode :=
  [(false, s_base, [])] ++
    ((List.range a).flatMap fun t =>
      [(false, anc_base + t, []),
       (false, s_base + t + 1, [s_base + t, anc_base + t]),
       (false, anc_base + t, [])])

/-- Controlled reflection `2 P_0 - I` on `a` ancilla wires `anc_base .. anc_base + a - 1`,
controlled on qubit `0`, with cleanly uncomputed scratch wires `s_base .. s_base + a`. -/
@[expose] def ctrlReflAncZeroCodes (a s_base anc_base : ℕ) : List GateCode :=
  checkAncZeroFwd a s_base anc_base ++
    ctrlZPhaseCodes (s_base + a) ++
    (checkAncZeroFwd a s_base anc_base).reverse

private theorem isClassical_checkAncZeroFwd {a s_base anc_base N : ℕ}
    (hsa : s_base + a < anc_base) (haN : anc_base + a ≤ N) :
    IsClassical N (checkAncZeroFwd a s_base anc_base) := by
  unfold checkAncZeroFwd
  refine IsClassical.append.mpr ⟨?_, IsClassical.flatMap fun t ht => ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    refine ⟨rfl, by simp, by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]; omega
  · have ht := List.mem_range.mp ht
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega

private theorem wellFormed_ctrlZPhaseCodes {N flag : ℕ} (hN0 : 0 < N) (hflag : flag < N)
    (hne : flag ≠ 0) : ∀ g ∈ ctrlZPhaseCodes flag, WellFormed N g := by
  intro g hg
  unfold ctrlZPhaseCodes at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨hN0, rfl⟩
  · exact ⟨by simp, by simp, by simp [hN0]⟩
  · exact ⟨by simp, by simp [hne.symm], by simp [hN0, hflag]⟩
  · exact ⟨hN0, rfl⟩

private theorem classicalRun_checkAncZeroFwd {a s_base anc_base N : ℕ}
    (hsa : s_base + a < anc_base) (haN : anc_base + a ≤ N)
    (y : Fin N → Bool) (hzero : ∀ t ≤ a, readBit y (s_base + t) = false) :
    readBit (classicalRun (checkAncZeroFwd a s_base anc_base) y) (s_base + a) =
      decide (∀ j < a, readBit y (anc_base + j) = false) ∧
    ∀ c, (c < s_base ∨ s_base + a < c) →
      readBit (classicalRun (checkAncZeroFwd a s_base anc_base) y) c = readBit y c := by
  let y0 := classicalRun [(false, s_base, [])] y
  have hy0_bit (c : ℕ) :
      readBit y0 c = if c = s_base then true else readBit y c := by
    dsimp only [y0]
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
      GateCode.controls_mk, List.all_nil]
    by_cases hc : c = s_base
    · subst hc
      have hlt : c < N := by omega
      have hz := hzero 0 (Nat.zero_le a)
      simp only [Nat.add_zero] at hz
      simp [hlt, hz]
    · simp [hc]
  have hloop : ∀ r ≤ a,
      readBit (classicalRun ((List.range r).flatMap fun t =>
        [(false, anc_base + t, []),
         (false, s_base + t + 1, [s_base + t, anc_base + t]),
         (false, anc_base + t, [])]) y0) (s_base + r) =
      decide (∀ j < r, readBit y (anc_base + j) = false) ∧
      ∀ c, (c ≤ s_base ∨ s_base + r < c) →
        readBit (classicalRun ((List.range r).flatMap fun t =>
          [(false, anc_base + t, []),
           (false, s_base + t + 1, [s_base + t, anc_base + t]),
           (false, anc_base + t, [])]) y0) c = readBit y0 c := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨?_, fun c _ => rfl⟩
      simp only [List.range_zero, List.flatMap_nil, classicalRun_nil, Nat.add_zero,
        Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, decide_true, hy0_bit, ↓reduceIte]
    | succ r ih =>
      obtain ⟨ih_p, ih_o⟩ := ih (by omega)
      set Z := classicalRun ((List.range r).flatMap fun t =>
        [(false, anc_base + t, []),
         (false, s_base + t + 1, [s_base + t, anc_base + t]),
         (false, anc_base + t, [])]) y0
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      have hZ_anc : readBit Z (anc_base + r) = readBit y (anc_base + r) := by
        rw [ih_o _ (Or.inr (by omega)), hy0_bit, ite_eq_right (by omega)]
      have hZ_next : readBit Z (s_base + r + 1) = false := by
        rw [ih_o _ (Or.inr (by omega)), hy0_bit, ite_eq_right (by omega)]
        simpa [Nat.add_assoc] using hzero (r + 1) (by omega)
      have hstep (c : ℕ) :
          readBit (classicalRun [(false, anc_base + r, []),
            (false, s_base + r + 1, [s_base + r, anc_base + r]),
            (false, anc_base + r, [])] Z) c =
          if c = s_base + r + 1 then
            readBit Z (s_base + r + 1) ^^ (readBit Z (s_base + r) && !(readBit Z (anc_base + r)))
          else readBit Z c := by
        simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
          GateCode.controls_mk, List.all_nil, List.all_cons, Bool.and_true]
        have hlt1 : anc_base + r < N := by omega
        have hlt2 : s_base + r + 1 < N := by omega
        have hne1 : s_base + r ≠ anc_base + r := by omega
        have hne2 : s_base + r + 1 ≠ anc_base + r := by omega
        by_cases hc : c = s_base + r + 1
        · subst hc
          simp only [hlt2, and_self, decide_true, Bool.true_and, hne2, false_and, decide_false,
            Bool.xor_false, hlt1, hne1, ↓reduceIte, Bool.xor_true]
        · by_cases hca : c = anc_base + r
          · subst hca
            simp only [hlt1, and_self, decide_true, hne2.symm, false_and,
              decide_false, Bool.false_and, Bool.xor_false, ↓reduceIte, Bool.xor_true, Bool.not_not]
          · simp [hc, hca]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [show s_base + (r + 1) = s_base + r + 1 by omega, hstep, ite_eq_left rfl,
          hZ_next, Bool.false_xor, ih_p, hZ_anc, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        constructor
        · rintro ⟨hall, hr'⟩ j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hall j hlt
          · exact hr'
        · intro hall
          exact ⟨fun j hj => hall j (by omega), hall r (by omega)⟩
      · rw [hstep, ite_eq_right (by omega), ih_o c (by omega)]
  unfold checkAncZeroFwd
  rw [classicalRun_append]
  obtain ⟨hp, ho⟩ := hloop a le_rfl
  refine ⟨hp, fun c hc => ?_⟩
  rw [ho c (by omega), hy0_bit, ite_eq_right (by omega)]

theorem eval_ctrlReflAncZeroCodes_ket {a s_base anc_base N : ℕ}
    (hs0 : 0 < s_base) (hsa : s_base + a < anc_base) (haN : anc_base + a ≤ N)
    (y : Fin N → Bool) (hzero : ∀ t ≤ a, readBit y (s_base + t) = false) :
    Circuit.eval (Circuit.ofCodes N (ctrlReflAncZeroCodes a s_base anc_base)) (ket y) =
      (if y ⟨0, by omega⟩ = true ∧ ¬(∀ j < a, readBit y (anc_base + j) = false)
        then (-1 : ℂ) else 1) • ket y := by
  have hcl := isClassical_checkAncZeroFwd hsa haN
  have hcl_rev := IsClassical.reverse hcl
  have hfwd := classicalRun_checkAncZeroFwd hsa haN y hzero
  set Z := classicalRun (checkAncZeroFwd a s_base anc_base) y
  unfold ctrlReflAncZeroCodes
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_ket hcl y,
    eval_ctrlZPhaseCodes_ket (by omega : 0 < N) (by omega : s_base + a < N) (by omega) Z,
    map_smul, Circuit.eval_ofCodes_ket hcl_rev Z,
    ← classicalUnrun_eq_classicalRun_reverse, classicalUnrun_classicalRun hcl y]
  have hZ0 : Z ⟨0, by omega⟩ = y ⟨0, by omega⟩ := by
    have := hfwd.2 0 (Or.inl hs0)
    simpa [readBit_of_lt _ (by omega : 0 < N)] using this
  have hZflag : Z ⟨s_base + a, by omega⟩ =
      decide (∀ j < a, readBit y (anc_base + j) = false) := by
    simpa [readBit_of_lt _ (by omega : s_base + a < N)] using hfwd.1
  rw [hZ0, hZflag]
  simp only [decide_eq_false_iff_not]

/-- Operator-level Chebyshev identity for two reflections `R_P = 2 P - I` and `R_Q = 2 Q - I`:
for `W = R_P R_Q` and `E : H_W →ₗ[ℂ] H` with `E† E = I` and `E E† = P`, the compressed walk power
`E† W^d E` equals `Polynomial.aeval (2 • (E† Q E) - 1) (Chebyshev.T ℤ d)`. -/
theorem adjoint_comp_walkPow_eq_chebyshev {E_W E_N : Type*}
    [NormedAddCommGroup E_W] [InnerProductSpace ℂ E_W] [FiniteDimensional ℂ E_W]
    [NormedAddCommGroup E_N] [InnerProductSpace ℂ E_N] [FiniteDimensional ℂ E_N]
    (E : E_W →ₗ[ℂ] E_N) (P Q W : E_N →ₗ[ℂ] E_N)
    (hEE : E.adjoint ∘ₗ E = LinearMap.id)
    (hP : E ∘ₗ E.adjoint = P)
    (hP_idem : P ∘ₗ P = P)
    (hQ_idem : Q ∘ₗ Q = Q)
    (hW : W = ((2 : ℂ) • P - LinearMap.id) ∘ₗ ((2 : ℂ) • Q - LinearMap.id))
    (d : ℕ) :
    E.adjoint ∘ₗ (W ^ d) ∘ₗ E =
      Polynomial.aeval ((2 : ℂ) • (E.adjoint ∘ₗ Q ∘ₗ E) - (1 : E_W →ₗ[ℂ] E_W))
        (Polynomial.Chebyshev.T ℤ (d : ℤ)) := by
  let Rp : E_N →ₗ[ℂ] E_N := (2 : ℂ) • P - 1
  let Rq : E_N →ₗ[ℂ] E_N := (2 : ℂ) • Q - 1
  let Winv : E_N →ₗ[ℂ] E_N := Rq * Rp
  have hP2 : P * P = P := hP_idem
  have hQ2 : Q * Q = Q := hQ_idem
  have hW_mul : W = Rp * Rq := hW
  have hP2v (v : E_N) : P (P v) = P v := congrFun (congrArg DFunLike.coe hP_idem) v
  have hQ2v (v : E_N) : Q (Q v) = Q v := congrFun (congrArg DFunLike.coe hQ_idem) v
  have hRp2 : Rp * Rp = 1 := by
    ext v
    simp only [Rp, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul, hP2v]
    module
  have hRq2 : Rq * Rq = 1 := by
    ext v
    simp only [Rq, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul, hQ2v]
    module
  have hWinv_W : Winv * W = 1 := by
    dsimp only [Winv]; rw [hW_mul, mul_assoc, ← mul_assoc Rp, hRp2, one_mul, hRq2]
  have hPRp : P * Rp = P := by
    ext v
    simp only [Rp, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul, hP2v]
    module
  have hP_sum : P * (W + Winv) = (2 : ℂ) • ((2 : ℂ) • (P * Q * P) - P) * P := by
    ext v
    simp only [hW_mul, Winv, Rp, Rq, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self, map_add, map_sub,
      map_smul, hP2v]
    module
  let A : E_W →ₗ[ℂ] E_W := (2 : ℂ) • (E.adjoint ∘ₗ Q ∘ₗ E) - 1
  have hEA : E ∘ₗ A ∘ₗ E.adjoint = (2 : ℂ) • (P * Q * P) - P := by
    dsimp only [A]
    ext v
    have hPv (u : E_N) : E (E.adjoint u) = P u := congrFun (congrArg DFunLike.coe hP) u
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, mul_apply_eq_comp, map_sub, map_smul, hPv]
  have hEaP : E.adjoint ∘ₗ P = E.adjoint := by
    rw [← hP, ← LinearMap.comp_assoc, hEE, LinearMap.id_comp]
  have hrec : ∀ n : ℕ,
      E.adjoint ∘ₗ (W ^ (n + 2)) ∘ₗ E =
        (2 : ℂ) • (A * (E.adjoint ∘ₗ (W ^ (n + 1)) ∘ₗ E)) - E.adjoint ∘ₗ (W ^ n) ∘ₗ E := by
    intro n
    have hpow2 : W ^ (n + 2) + W ^ n = (W + Winv) * W ^ (n + 1) := by
      conv_rhs => rw [add_mul, ← pow_succ', pow_succ' W n, ← mul_assoc, hWinv_W, one_mul]
    have hmid : E.adjoint ∘ₗ (W ^ (n + 2) + W ^ n) ∘ₗ E =
        (2 : ℂ) • (A * (E.adjoint ∘ₗ (W ^ (n + 1)) ∘ₗ E)) := by
      ext v
      have h1 : E.adjoint ((W ^ (n + 2) + W ^ n) (E v)) =
          E.adjoint ((P * (W + Winv)) ((W ^ (n + 1)) (E v))) := by
        rw [hpow2, mul_apply_eq_comp, mul_apply_eq_comp,
          ← LinearMap.comp_apply (f := E.adjoint) (g := P), hEaP]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, hP_sum]
      have h2 : (2 : ℂ) • ((2 : ℂ) • (P * Q * P) - P) * P =
          (2 : ℂ) • (E ∘ₗ A ∘ₗ E.adjoint) * P := by rw [hEA]
      rw [h2]
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
      rw [← LinearMap.comp_apply (f := E.adjoint) (g := E), hEE, LinearMap.id_apply,
        ← LinearMap.comp_apply (f := E.adjoint) (g := P), hEaP]
    have hadd : E.adjoint ∘ₗ (W ^ (n + 2) + W ^ n) ∘ₗ E =
        E.adjoint ∘ₗ (W ^ (n + 2)) ∘ₗ E + E.adjoint ∘ₗ (W ^ n) ∘ₗ E := by
      ext v; simp [LinearMap.comp_apply, map_add]
    rw [hadd] at hmid
    exact eq_sub_of_add_eq hmid
  have hbase0 : E.adjoint ∘ₗ (W ^ 0) ∘ₗ E = Polynomial.aeval A (Polynomial.Chebyshev.T ℤ 0) := by
    simp only [pow_zero, Polynomial.Chebyshev.T_zero, map_one]
    exact hEE
  have hbase1 : E.adjoint ∘ₗ (W ^ 1) ∘ₗ E = Polynomial.aeval A (Polynomial.Chebyshev.T ℤ 1) := by
    have hPW : P * W = (2 : ℂ) • (P * Q) - P := by
      rw [hW_mul, ← mul_assoc, hPRp]; dsimp only [Rq]
      rw [mul_sub, mul_smul_comm, mul_one]
    rw [pow_one, Polynomial.Chebyshev.T_one, Polynomial.aeval_X]
    ext v
    have h1 : E.adjoint (W (E v)) = E.adjoint ((P * W) (E v)) := by
      rw [mul_apply_eq_comp, ← LinearMap.comp_apply (f := E.adjoint) (g := P), hEaP]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, hPW]
    simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.comp_apply, one_apply_eq_self, map_sub, map_smul]
    simp_rw [← LinearMap.comp_apply (f := E.adjoint) (g := P), hEaP]
    rw [← LinearMap.comp_apply (f := E.adjoint) (g := E), hEE, LinearMap.id_apply]
  have hboth : ∀ n : ℕ,
      E.adjoint ∘ₗ (W ^ n) ∘ₗ E = Polynomial.aeval A (Polynomial.Chebyshev.T ℤ (n : ℤ)) ∧
      E.adjoint ∘ₗ (W ^ (n + 1)) ∘ₗ E =
        Polynomial.aeval A (Polynomial.Chebyshev.T ℤ ((n + 1 : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero => exact ⟨hbase0, hbase1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec n, ih.2, ih.1]
      have hT : Polynomial.Chebyshev.T ℤ (((n + 1 + 1 : ℕ) : ℤ)) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℤ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℤ (n : ℤ) := by
        have := Polynomial.Chebyshev.T_add_two ℤ (n : ℤ)
        push_cast at this ⊢
        rw [add_assoc]
        exact this
      rw [hT, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
      have h2 : (2 : E_W →ₗ[ℂ] E_W) * A = (2 : ℂ) • A := by
        ext v; simp [two_smul]
      rw [h2, smul_mul_assoc]
  exact (hboth d).1

/-- One controlled Szegedy/MW walk step `ctrl-(R_0 D† R_acc D)` on `N = 2 * a + 2 + w` qubits. -/
@[expose] def ctrlWalkStepCodes (a : ℕ) (gates : List GateCode) : List GateCode :=
  let shifted := gates.map (GateCode.shift (a + 2))
  shifted ++ ctrlZPhaseCodes (a + 2) ++ shifted.reverse ++ ctrlReflAncZeroCodes a 1 (a + 2)

/-- Complete Hadamard-test controlled `d`-step walk circuit over `{H, NOT, CNOT, Toffoli}`. -/
@[expose] def chebWalkGates (a : ℕ) (gates : List GateCode) (d : ℕ) : List GateCode :=
  [(true, 0, [])] ++
    ((List.range d).flatMap fun _ => ctrlWalkStepCodes a gates) ++
    [(true, 0, []), (false, 0, [])]

private theorem adjoint_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) : U.toLinearMap.adjoint = U.symm.toLinearMap := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [LinearMap.adjoint_inner_right]
  change inner ℂ (U x) y = inner ℂ x (U.symm y)
  have h := U.inner_map_map x (U.symm y)
  rwa [U.apply_symm_apply] at h

private theorem castQubitsEquiv_eval_ofCodes {N₁ N₂ : ℕ} (h : N₁ = N₂) (G : List GateCode)
    (ψ : Qubits N₁) :
    castQubitsEquiv h (Circuit.eval (Circuit.ofCodes N₁ G) ψ) =
      Circuit.eval (Circuit.ofCodes N₂ G) (castQubitsEquiv h ψ) := by
  subst h; rfl

private theorem norm_restrictOutcomes_castQubitsEquiv {N₁ N₂ : ℕ} (h : N₁ = N₂) (ψ : Qubits N₁) :
    ‖restrictOutcomes (accepting N₂) (castQubitsEquiv h ψ)‖ =
      ‖restrictOutcomes (accepting N₁) ψ‖ := by
  subst h; rfl

private theorem wellFormed_ctrlWalkStepCodes {a m : ℕ} {gates : List GateCode}
    (hm : 0 < m) (ham : a ≤ m) (hwf : ∀ g ∈ gates, WellFormed m g) :
    ∀ g ∈ ctrlWalkStepCodes a gates, WellFormed (a + 2 + m) g := by
  have hsh : ∀ g ∈ gates.map (GateCode.shift (a + 2)), WellFormed (a + 2 + m) g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    exact (hwf g0 hg0).shift le_rfl
  intro g hg
  unfold ctrlWalkStepCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hsh g hg
      · exact wellFormed_ctrlZPhaseCodes (by omega) (by omega) (by omega) g hg
    · exact hsh g (List.mem_reverse.mp hg)
  · unfold ctrlReflAncZeroCodes at hg
    have hcl := isClassical_checkAncZeroFwd (a := a) (s_base := 1) (anc_base := a + 2)
      (N := a + 2 + m) (by omega) (by omega)
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact (hcl g hg).2
      · exact wellFormed_ctrlZPhaseCodes (by omega) (by omega) (by omega) g hg
    · exact (hcl g (List.mem_reverse.mp hg)).2

private theorem wellFormed_chebWalkGates {a m d : ℕ} {gates : List GateCode}
    (hm : 0 < m) (ham : a ≤ m) (hwf : ∀ g ∈ gates, WellFormed m g) :
    ∀ g ∈ chebWalkGates a gates d, WellFormed (a + 2 + m) g := by
  intro g hg
  unfold chebWalkGates at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · simp only [List.mem_singleton] at hg; subst hg
      exact ⟨by omega, rfl⟩
    · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
      exact wellFormed_ctrlWalkStepCodes hm ham hwf g hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by omega, rfl⟩
    · exact ⟨by simp, by simp, by simp [show 0 < a + 2 + m by omega]⟩

/-- Action of one controlled walk step on `|b⟩_0 ⊗ |0^{a+1}⟩_{scratch} ⊗ |φ⟩_D`. -/
private theorem eval_ctrlWalkStepCodes_embed {a m : ℕ} {gates : List GateCode}
    (hm : 0 < m) (ham : a ≤ m) (hwf : ∀ g ∈ gates, WellFormed m g)
    (b : Bool) (φ : Qubits m) :
    let N := a + 2 + m
    let restB : Fin N → Bool := fun q => if (q : ℕ) = 0 then b else false
    let emb : Fin m ↪ Fin N := blockEmb (a + 2) le_rfl
    let U : Qubits m →ₗ[ℂ] Qubits m := (Circuit.eval (Circuit.ofCodes m gates)).toLinearMap
    let Q : Qubits m →ₗ[ℂ] Qubits m :=
      ((restrictOutcomes (accepting m)).adjoint ∘ₗ restrictOutcomes (accepting m))
    let E : Qubits (m - a) →ₗ[ℂ] Qubits m :=
      (embedState (blockEmb a (by omega)) (fun _ => false)).toLinearMap
    let P : Qubits m →ₗ[ℂ] Qubits m := E ∘ₗ E.adjoint
    let W : Qubits m →ₗ[ℂ] Qubits m :=
      ((2 : ℂ) • P - LinearMap.id) ∘ₗ (U.adjoint ∘ₗ ((2 : ℂ) • Q - LinearMap.id) ∘ₗ U)
    Circuit.eval (Circuit.ofCodes N (ctrlWalkStepCodes a gates)) (embedState emb restB φ) =
      embedState emb restB (if b then W φ else φ) := by
  dsimp only
  set N := a + 2 + m
  set restB : Fin N → Bool := fun q => if (q : ℕ) = 0 then b else false
  set emb : Fin m ↪ Fin N := blockEmb (a + 2) le_rfl
  set U := Circuit.eval (Circuit.ofCodes m gates)
  set Q : Qubits m →ₗ[ℂ] Qubits m :=
    (restrictOutcomes (accepting m)).adjoint ∘ₗ restrictOutcomes (accepting m)
  set E : Qubits (m - a) →ₗ[ℂ] Qubits m :=
    (embedState (blockEmb a (by omega)) (fun _ => false)).toLinearMap
  set P : Qubits m →ₗ[ℂ] Qubits m := E ∘ₗ E.adjoint
  set W : Qubits m →ₗ[ℂ] Qubits m :=
    ((2 : ℂ) • P - LinearMap.id) ∘ₗ (U.toLinearMap.adjoint ∘ₗ ((2 : ℂ) • Q - LinearMap.id) ∘ₗ
      U.toLinearMap)
  have hsh_eval (ψ : Qubits m) :
      Circuit.eval (Circuit.ofCodes N (gates.map (GateCode.shift (a + 2))))
        (embedState emb restB ψ) = embedState emb restB (U ψ) := by
    rw [Circuit.ofCodes_map_shift (le_rfl : a + 2 + m ≤ N) hwf, Circuit.eval_mapWires_embedState]
  have hrev_wf : ∀ g ∈ gates.reverse, WellFormed m g := fun g hg => hwf g (List.mem_reverse.mp hg)
  have hrev_eq : ∀ ψ : Qubits m,
      Circuit.eval (Circuit.ofCodes m gates.reverse) ψ = U.toLinearMap.adjoint ψ := by
    intro ψ
    have hinv : U (Circuit.eval (Circuit.ofCodes m gates.reverse) ψ) = ψ := by
      have := Circuit.eval_ofCodes_reverse hrev_wf ψ
      simpa only [List.reverse_reverse] using this
    have hadj : U.toLinearMap.adjoint (U (Circuit.eval (Circuit.ofCodes m gates.reverse) ψ)) =
        Circuit.eval (Circuit.ofCodes m gates.reverse) ψ := by
      rw [adjoint_linearIsometryEquiv U]
      exact U.symm_apply_apply _
    rw [hinv] at hadj
    exact hadj.symm
  have hrev_eval (ψ : Qubits m) :
      Circuit.eval (Circuit.ofCodes N (gates.map (GateCode.shift (a + 2))).reverse)
        (embedState emb restB ψ) = embedState emb restB (U.toLinearMap.adjoint ψ) := by
    rw [← List.map_reverse, Circuit.ofCodes_map_shift (le_rfl : a + 2 + m ≤ N) hrev_wf,
      Circuit.eval_mapWires_embedState, hrev_eq]
  have hQ_ket (z : Fin m → Bool) :
      Q (ket z) = (if z ⟨0, hm⟩ = true then (1 : ℂ) else 0) • ket z := by
    ext y
    have h1 : (Q (ket z)).ofLp y = inner ℂ (ket y) (Q (ket z)) := by
      rw [inner_ket_left]
    rw [h1]
    dsimp only [Q]
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    have hres (u : Fin m → Bool) :
        restrictOutcomes (accepting m) (ket u) =
          WithLp.toLp 2 (fun p : accepting m => if p.1 = u then (1 : ℂ) else 0) := by
      ext p
      change (ket u).ofLp p.1 = if p.1 = u then (1 : ℂ) else 0
      exact ket_apply u p.1
    rw [hres y, hres z, PiLp.inner_apply]
    by_cases hz : z ⟨0, hm⟩ = true
    · rw [ite_eq_left hz, one_smul]
      have hmem : z ∈ accepting m := (mem_accepting hm).mpr hz
      rw [Finset.sum_eq_single ⟨z, hmem⟩]
      · by_cases hyz : z = y <;> simp [hyz, ket_apply, eq_comm]
      · intro p _ hne
        have hpz : p.1 ≠ z := fun h => hne (Subtype.ext h)
        simp [hpz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hz, zero_smul]
      have hnot : z ∉ accepting m := fun h => hz ((mem_accepting hm).mp h)
      have h0 : ∑ p : accepting m,
          inner ℂ (if p.1 = y then (1 : ℂ) else 0) (if p.1 = z then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hpz : p.1 ≠ z := fun h => hnot (h ▸ p.2)
        simp [hpz]
      rw [h0]; rfl
  have hRacc_eval (ψ : Qubits m) :
      Circuit.eval (Circuit.ofCodes N (ctrlZPhaseCodes (a + 2))) (embedState emb restB ψ) =
        embedState emb restB
          (if b then ((2 : ℂ) • Q - (1 : Qubits m →ₗ[ℂ] Qubits m)) ψ else ψ) := by
    by_cases hb : b = true
    · subst hb
      rw [ite_eq_left rfl, ← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul, map_smul, map_smul, embedState_ket,
        eval_ctrlZPhaseCodes_ket (by omega : 0 < N) (by omega : a + 2 < N) (by omega),
        LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hQ_ket z]
      have hg0 : glue emb z restB ⟨0, by omega⟩ = true := by
        rw [glue_blockEmb_apply]; dsimp only
        rw [dite_eq_right (by omega)]; simp [restB]
      have hga : glue emb z restB ⟨a + 2, by omega⟩ = z ⟨0, hm⟩ := by
        rw [glue_blockEmb_apply]; dsimp only
        rw [dite_eq_left (by omega : a + 2 ≤ a + 2 ∧ a + 2 < a + 2 + m)]
        congr 1; ext; simp
      rw [hg0, hga]
      cases hz : z ⟨0, hm⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, smul_zero, zero_sub, map_neg,
          embedState_ket, and_self, neg_smul, one_smul]
      · simp only [↓reduceIte, Bool.true_eq_false, and_false, one_smul, map_sub, map_smul,
          embedState_ket]
        module
    · have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← sum_smul_ket ψ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul, embedState_ket,
        eval_ctrlZPhaseCodes_ket (by omega : 0 < N) (by omega : a + 2 < N) (by omega)]
      have hg0 : glue emb z restB ⟨0, by omega⟩ = false := by
        rw [glue_blockEmb_apply]; dsimp only
        rw [dite_eq_right (by omega)]; simp [restB]
      rw [hg0]
      simp
  have hP_ket (z : Fin m → Bool) :
      P (ket z) = (if ∀ j < a, readBit z j = false then (1 : ℂ) else 0) • ket z := by
    ext y
    have h1 : (P (ket z)).ofLp y = inner ℂ (ket y) (P (ket z)) := by
      rw [inner_ket_left]
    rw [h1]
    dsimp only [P]
    rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left]
    have hEadj_ket (u : Fin m → Bool) :
        E.adjoint (ket u) =
          if ∀ j < a, readBit u j = false then
            ket (fun k : Fin (m - a) => u ⟨a + k.1, by omega⟩)
          else 0 := by
      ext w
      rw [← inner_ket_left, LinearMap.adjoint_inner_right]
      dsimp only [E]
      rw [LinearIsometry.coe_toLinearMap, embedState_ket, inner_ket_ket]
      by_cases hall : ∀ j < a, readBit u j = false
      · rw [ite_eq_left hall]
        have heq_iff : glue (blockEmb a (by omega : a + (m - a) ≤ m)) w (fun _ => false) = u ↔
            w = fun k : Fin (m - a) => u ⟨a + k.1, by omega⟩ := by
          constructor
          · intro h; funext k
            have := congrFun h ⟨a + k.1, by omega⟩
            rw [glue_blockEmb_apply] at this; dsimp only at this
            rw [dite_eq_left (by omega : a ≤ a + k.1 ∧ a + k.1 < a + (m - a))] at this
            simpa [Nat.add_sub_cancel_left] using this
          · intro h; subst h; funext q
            rw [glue_blockEmb_apply]; dsimp only
            by_cases hq : a ≤ (q : ℕ) ∧ (q : ℕ) < a + (m - a)
            · rw [dite_eq_left hq]; congr 1; ext; dsimp only; omega
            · rw [dite_eq_right hq]
              have hqa : (q : ℕ) < a := by omega
              have := hall q.1 hqa
              simpa [readBit_of_lt u q.2] using this.symm
        rw [ket_apply, if_congr heq_iff rfl rfl]
      · rw [ite_eq_right hall]
        have hne : glue (blockEmb a (by omega : a + (m - a) ≤ m)) w (fun _ => false) ≠ u := by
          intro h
          apply hall; intro j hj
          have := congrFun h ⟨j, by omega⟩
          rw [glue_blockEmb_apply] at this; dsimp only at this
          rw [dite_eq_right (by omega)] at this
          rw [readBit_of_lt u (by omega)]; exact this.symm
        simp [hne]
    rw [hEadj_ket y, hEadj_ket z]
    by_cases hz : ∀ j < a, readBit z j = false
    · rw [ite_eq_left hz, ite_eq_left hz, one_smul]
      by_cases hy : ∀ j < a, readBit y j = false
      · rw [ite_eq_left hy, inner_ket_ket]
        have hiff : (fun k : Fin (m - a) => y ⟨a + k.1, by omega⟩) =
            (fun k : Fin (m - a) => z ⟨a + k.1, by omega⟩) ↔ y = z := by
          constructor
          · intro h; funext q
            by_cases hqa : (q : ℕ) < a
            · have hyq := hy q.1 hqa; have hzq := hz q.1 hqa
              simp only [readBit_of_lt _ q.2] at hyq hzq; rw [hyq, hzq]
            · have := congrFun h ⟨q.1 - a, by omega⟩
              simpa [show a + (q.1 - a) = q.1 by omega] using this
          · intro h; subst h; rfl
        rw [ket_apply, if_congr hiff rfl rfl]
      · rw [ite_eq_right hy, inner_zero_left]
        have hne : y ≠ z := fun h => hy (h ▸ hz)
        rw [ket_apply, ite_eq_right hne]
    · rw [ite_eq_right hz, ite_eq_right hz, zero_smul, inner_zero_right]
      simp
  have hR0_eval (ψ : Qubits m) :
      Circuit.eval (Circuit.ofCodes N (ctrlReflAncZeroCodes a 1 (a + 2)))
        (embedState emb restB ψ) =
        embedState emb restB
          (if b then ((2 : ℂ) • P - (1 : Qubits m →ₗ[ℂ] Qubits m)) ψ else ψ) := by
    by_cases hb : b = true
    · subst hb
      rw [ite_eq_left rfl, ← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzero_g : ∀ t ≤ a, readBit (glue emb z restB) (1 + t) = false := fun t ht => by
        rw [readBit_of_lt _ (by omega : 1 + t < N), glue_blockEmb_apply]; dsimp only
        rw [dite_eq_right (by omega)]; simp [restB]
      rw [map_smul, map_smul, map_smul, map_smul, embedState_ket,
        eval_ctrlReflAncZeroCodes_ket (by omega : 0 < 1) (by omega) (by omega) _ hzero_g,
        LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hP_ket z]
      have hg0 : glue emb z restB ⟨0, by omega⟩ = true := by
        rw [glue_blockEmb_apply]; dsimp only
        rw [dite_eq_right (by omega)]; simp [restB]
      have hanc_iff : (∀ j < a, readBit (glue emb z restB) (a + 2 + j) = false) ↔
          (∀ j < a, readBit z j = false) := by
        refine forall₂_congr fun j hj => ?_
        rw [readBit_of_lt _ (by omega : a + 2 + j < N), readBit_of_lt _ (by omega : j < m),
          glue_blockEmb_apply]; dsimp only
        rw [dite_eq_left (by omega : a + 2 ≤ a + 2 + j ∧ a + 2 + j < a + 2 + m)]
        simp
      rw [hg0]
      by_cases hall : ∀ j < a, readBit z j = false
      · have hall' : ∀ j < a, readBit (glue emb z restB) (a + 2 + j) = false := hanc_iff.mpr hall
        rw [ite_eq_right (fun h => h.2 hall'), ite_eq_left hall]
        simp only [one_smul, map_sub, map_smul, embedState_ket]
        module
      · have hall' : ¬ ∀ j < a, readBit (glue emb z restB) (a + 2 + j) = false :=
          fun h => hall (hanc_iff.mp h)
        rw [ite_eq_left ⟨rfl, hall'⟩, ite_eq_right hall]
        simp only [zero_smul, smul_zero, zero_sub, map_neg, embedState_ket, neg_smul, one_smul]
    · have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← sum_smul_ket ψ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzero_g : ∀ t ≤ a, readBit (glue emb z restB) (1 + t) = false := fun t ht => by
        rw [readBit_of_lt _ (by omega : 1 + t < N), glue_blockEmb_apply]; dsimp only
        rw [dite_eq_right (by omega)]; simp [restB]
      rw [map_smul, map_smul, embedState_ket,
        eval_ctrlReflAncZeroCodes_ket (by omega : 0 < 1) (by omega) (by omega) _ hzero_g]
      have hg0 : glue emb z restB ⟨0, by omega⟩ = false := by
        rw [glue_blockEmb_apply]; dsimp only
        rw [dite_eq_right (by omega)]; simp [restB]
      rw [hg0]
      simp
  unfold ctrlWalkStepCodes
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    hsh_eval, hRacc_eval, hrev_eval, hR0_eval]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hUU : U.toLinearMap.adjoint (U φ) = φ := by
      rw [adjoint_linearIsometryEquiv U]; exact U.symm_apply_apply φ
    rw [hUU]
  · simp only [↓reduceIte, W, LinearMap.comp_apply]
    rfl

/-- Controlled-Chebyshev walk `InputGeneratedCircuitFamily` for any `InputGeneratedCircuitFamily D`.
On input `z`, decodes `x = unframe z` and `d = (dropFrame z).length`, and outputs the `d`-step
Hadamard-test controlled Szegedy walk circuit of `D` on `x`. -/
def chebWalkFamily (D : InputGeneratedCircuitFamily) : InputGeneratedCircuitFamily where
  width z := D.ancillaLength (unframe z) + 2 + D.width (unframe z)
  witnessLength z := D.witnessLength (unframe z)
  gates z := chebWalkGates (D.ancillaLength (unframe z)) (D.gates (unframe z)) (dropFrame z).length
  computableInPolyTime_width := by
    have huf := ComputableInPolyTime.unframe
    have hw := D.computableInPolyTime_width.comp huf
    have hwl := D.computableInPolyTime_witnessLength.comp huf
    have hanc : ComputableInPolyTime (fun z => D.ancillaLength (unframe z)) encBits encUnary :=
      ComputableInPolyTime.unary_sub' hw hwl
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hanc (ComputableInPolyTime.const 2)) hw
  computableInPolyTime_witnessLength :=
    D.computableInPolyTime_witnessLength.comp ComputableInPolyTime.unframe
  computableInPolyTime_gates := by
    have huf := ComputableInPolyTime.unframe
    have hdf := ComputableInPolyTime.dropFrame
    have hw := D.computableInPolyTime_width.comp huf
    have hwl := D.computableInPolyTime_witnessLength.comp huf
    have hanc : ComputableInPolyTime (fun z => D.ancillaLength (unframe z)) encBits encUnary :=
      ComputableInPolyTime.unary_sub' hw hwl
    have hG := D.computableInPolyTime_gates.comp huf
    have hd : ComputableInPolyTime (fun z => (dropFrame z).length) encBits encUnary :=
      ComputableInPolyTime.length_bits.comp hdf
    have hshift : ComputableInPolyTime
        (fun z => (D.gates (unframe z)).map (GateCode.shift (D.ancillaLength (unframe z) + 2)))
        encBits (encList encGateCode) := by
      have hf : ComputableInPolyTime (fun p : List Bool × GateCode =>
          GateCode.shift (D.ancillaLength (unframe p.1) + 2) p.2)
          (encPair encBits encGateCode) encGateCode := by
        have hp1 := ComputableInPolyTime.fst encBits encGateCode
        have hp2 := ComputableInPolyTime.snd encBits encGateCode
        have hoff : ComputableInPolyTime (fun p : List Bool × GateCode =>
            D.ancillaLength (unframe p.1) + 2) (encPair encBits encGateCode) encUnary :=
          ComputableInPolyTime.unary_add' (hanc.comp hp1) (ComputableInPolyTime.const 2)
        have hctrl : ComputableInPolyTime (fun p : List Bool × GateCode =>
            p.2.2.2.map (· + (D.ancillaLength (unframe p.1) + 2)))
            (encPair encBits encGateCode) (encList encUnary) :=
          ComputableInPolyTime.mapWith
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
              (hoff.comp (ComputableInPolyTime.fst _ _)))
            ComputableInPolyTime.id'
            ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp2))
        unfold GateCode.shift
        exact ((ComputableInPolyTime.fst _ _).comp hp2).prod
          ((ComputableInPolyTime.unary_add'
            ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp2))
            hoff).prod hctrl)
      exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' hG
    have hphase (f : List Bool → ℕ) (hf : ComputableInPolyTime f encBits encUnary) :
        ComputableInPolyTime (fun z => ctrlZPhaseCodes (f z)) encBits (encList encGateCode) := by
      unfold ctrlZPhaseCodes
      have h3 : ComputableInPolyTime (fun z => (false, 0, [f z])) encBits encGateCode :=
        (ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const 0).prod
          ((ComputableInPolyTime.cons encUnary).comp (hf.prod (ComputableInPolyTime.const []))))
      have htail : ComputableInPolyTime (fun z => [(false, 0, [f z]), (true, 0, [])])
          encBits (encList encGateCode) :=
        (ComputableInPolyTime.cons encGateCode).comp
          (h3.prod (ComputableInPolyTime.const [(true, 0, [])]))
      exact (ComputableInPolyTime.listAppend encGateCode).comp
        ((ComputableInPolyTime.const [(true, 0, []), (false, 0, [])]).prod htail)
    have hancFwd : ComputableInPolyTime
        (fun z => checkAncZeroFwd (D.ancillaLength (unframe z)) 1 (D.ancillaLength (unframe z) + 2))
        encBits (encList encGateCode) := by
      have hbody : ComputableInPolyTime (fun p : List Bool × ℕ =>
          [(false, D.ancillaLength (unframe p.1) + 2 + p.2, []),
           (false, 1 + p.2 + 1, [1 + p.2, D.ancillaLength (unframe p.1) + 2 + p.2]),
           (false, D.ancillaLength (unframe p.1) + 2 + p.2, [])])
          (encPair encBits encUnary) (encList encGateCode) := by
        have hp1 := ComputableInPolyTime.fst encBits encUnary
        have hp2 := ComputableInPolyTime.snd encBits encUnary
        have ha : ComputableInPolyTime (fun p : List Bool × ℕ =>
            D.ancillaLength (unframe p.1) + 2 + p.2) (encPair encBits encUnary) encUnary :=
          ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (hanc.comp hp1) (ComputableInPolyTime.const 2)) hp2
        have hs1 : ComputableInPolyTime (fun p : List Bool × ℕ => 1 + p.2)
            (encPair encBits encUnary) encUnary :=
          ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hp2
        have hs2 : ComputableInPolyTime (fun p : List Bool × ℕ => 1 + p.2 + 1)
            (encPair encBits encUnary) encUnary :=
          ComputableInPolyTime.unary_add' hs1 (ComputableInPolyTime.const 1)
        have hg1 : ComputableInPolyTime (fun p : List Bool × ℕ =>
            (false, D.ancillaLength (unframe p.1) + 2 + p.2, ([] : List ℕ)))
            (encPair encBits encUnary) encGateCode :=
          (ComputableInPolyTime.const false).prod (ha.prod (ComputableInPolyTime.const []))
        have hcs : ComputableInPolyTime (fun p : List Bool × ℕ =>
            [1 + p.2, D.ancillaLength (unframe p.1) + 2 + p.2])
            (encPair encBits encUnary) (encList encUnary) :=
          (ComputableInPolyTime.cons encUnary).comp
            (hs1.prod ((ComputableInPolyTime.cons encUnary).comp
              (ha.prod (ComputableInPolyTime.const []))))
        have hg2 : ComputableInPolyTime (fun p : List Bool × ℕ =>
            (false, 1 + p.2 + 1, [1 + p.2, D.ancillaLength (unframe p.1) + 2 + p.2]))
            (encPair encBits encUnary) encGateCode :=
          (ComputableInPolyTime.const false).prod (hs2.prod hcs)
        exact (ComputableInPolyTime.cons encGateCode).comp (hg1.prod
          ((ComputableInPolyTime.cons encGateCode).comp (hg2.prod
            ((ComputableInPolyTime.cons encGateCode).comp
              (hg1.prod (ComputableInPolyTime.const []))))))
      unfold checkAncZeroFwd
      exact (ComputableInPolyTime.listAppend encGateCode).comp
        ((ComputableInPolyTime.const [(false, 1, [])]).prod
          (ComputableInPolyTime.flatMapWith hbody ComputableInPolyTime.id'
            (ComputableInPolyTime.range.comp hanc)))
    have hstep : ComputableInPolyTime
        (fun z => ctrlWalkStepCodes (D.ancillaLength (unframe z)) (D.gates (unframe z)))
        encBits (encList encGateCode) := by
      unfold ctrlWalkStepCodes ctrlReflAncZeroCodes
      have hp1 := hphase (fun z => D.ancillaLength (unframe z) + 2)
        (ComputableInPolyTime.unary_add' hanc (ComputableInPolyTime.const 2))
      have hp2 := hphase (fun z => 1 + D.ancillaLength (unframe z))
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hanc)
      have hshRev := (ComputableInPolyTime.listReverse encGateCode).comp hshift
      have hancRev := (ComputableInPolyTime.listReverse encGateCode).comp hancFwd
      have hpart1 := (ComputableInPolyTime.listAppend encGateCode).comp
        (((ComputableInPolyTime.listAppend encGateCode).comp (hshift.prod hp1)).prod hshRev)
      have hpart2 := (ComputableInPolyTime.listAppend encGateCode).comp
        (((ComputableInPolyTime.listAppend encGateCode).comp (hancFwd.prod hp2)).prod hancRev)
      exact (ComputableInPolyTime.listAppend encGateCode).comp (hpart1.prod hpart2)
    unfold chebWalkGates
    have hrep := ComputableInPolyTime.flatMapWith
      (hstep.comp (ComputableInPolyTime.fst encBits encUnary))
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hd)
    have hpre := (ComputableInPolyTime.listAppend encGateCode).comp
      ((ComputableInPolyTime.const [(true, 0, [])]).prod hrep)
    exact (ComputableInPolyTime.listAppend encGateCode).comp
      (hpre.prod (ComputableInPolyTime.const [(true, 0, []), (false, 0, [])]))
  width_pos z := by omega
  witnessLength_le_width z := by
    have := D.witnessLength_le_width (unframe z); omega
  wellFormed z :=
    wellFormed_chebWalkGates (D.width_pos (unframe z)) (D.ancillaLength_le_width (unframe z))
      (D.wellFormed (unframe z))

theorem chebWalkFamily_witnessLength (D : InputGeneratedCircuitFamily) (x : List Bool) (d : ℕ) :
    (chebWalkFamily D).witnessLength (encPair encBits encUnary (x, d)) = D.witnessLength x := by
  change D.witnessLength (unframe (encPair encBits encUnary (x, d))) = D.witnessLength x
  rw [unframe_encPair]; rfl

theorem chebWalkFamily_ancillaLength (D : InputGeneratedCircuitFamily) (z : List Bool) :
    (chebWalkFamily D).ancillaLength z = 2 * D.ancillaLength (unframe z) + 2 := by
  change D.ancillaLength (unframe z) + 2 + D.width (unframe z) - D.witnessLength (unframe z) = _
  have := D.witnessLength_le_width (unframe z)
  rw [D.ancillaLength_eq_sub]
  omega

/-- `chebWalkFamily D` preserves the logarithmic ancilla bound `IsLogAncilla`. -/
theorem chebWalkFamily_isLogAncilla {D : InputGeneratedCircuitFamily} (hlog : D.IsLogAncilla) :
    (chebWalkFamily D).IsLogAncilla := by
  obtain ⟨C, hC⟩ := (InputGeneratedCircuitFamily.isLogAncilla_iff D).mp hlog
  rw [InputGeneratedCircuitFamily.isLogAncilla_iff]
  refine ⟨2 * C + 2, fun z => ?_⟩
  rw [chebWalkFamily_ancillaLength]
  have hunf : (unframe z).length ≤ z.length := by
    have h1 : ∀ n : ℕ, ∀ l : List Bool, l.length ≤ n → (unframe l).length ≤ l.length := by
      intro n
      induction n with
      | zero => intro l hl; cases l with | nil => simp [unframe] | cons _ _ => simp at hl
      | succ n ih =>
        intro l hl
        match l with
        | [] => simp [unframe]
        | [_] => simp [unframe]
        | false :: _ :: _ => simp [unframe]
        | true :: b :: t =>
          simp only [unframe, List.length_cons]
          have := ih t (by simp at hl; omega)
          omega
    exact h1 z.length z le_rfl
  have hlog_le : Nat.log 2 ((unframe z).length + 1) ≤ Nat.log 2 (z.length + 1) :=
    Nat.log_mono_right (by omega)
  have hD := hC (unframe z)
  have hmul : C * (Nat.log 2 ((unframe z).length + 1) + 1) ≤
      C * (Nat.log 2 (z.length + 1) + 1) :=
    Nat.mul_le_mul_left C (by omega)
  nlinarith

/-- **Exact normalized trace of `chebWalkFamily D`**: on input `(x, d)`, the normalized trace equals
`(1 + (∑ i, (Chebyshev.T ℝ d).eval (2 * λ_i - 1)) / 2^{w(x)}) / 2`, where `λ_i` are the eigenvalues
of `D.acceptOp x`. -/
theorem normTrace_chebWalkFamily (D : InputGeneratedCircuitFamily) (x : List Bool) (d : ℕ) :
    (chebWalkFamily D).normTrace (encPair encBits encUnary (x, d)) =
      (1 + (∑ i : Fin (Module.finrank ℂ (Qubits (D.witnessLength x))),
        (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval
          (2 * (D.isPositive_acceptOp x).isSymmetric.eigenvalues rfl i - 1)) /
        (2 : ℝ) ^ (D.witnessLength x)) / 2 := by
  set z := encPair encBits encUnary (x, d)
  have huf : unframe z = x := by simp [z]
  have hdf : (dropFrame z).length = d := by simp [z]
  set a := D.ancillaLength x
  set w := D.witnessLength x
  set m := D.width x
  have hwm : w ≤ m := D.witnessLength_le_width x
  have hm0 : 0 < m := D.width_pos x
  have haw : a + w = m := D.ancillaLength_add_witnessLength x
  set N := a + 2 + m
  have hN_eq : (chebWalkFamily D).width z = N := by
    change D.ancillaLength (unframe z) + 2 + D.width (unframe z) = a + 2 + m
    rw [huf]
  have hw_eq : (chebWalkFamily D).witnessLength z = w := chebWalkFamily_witnessLength D x d
  have hgates_eq : (chebWalkFamily D).gates z = chebWalkGates a (D.gates x) d := by
    change chebWalkGates (D.ancillaLength (unframe z)) (D.gates (unframe z)) (dropFrame z).length =
      _
    rw [huf, hdf]
  -- Operators on Qubits m
  set U := Circuit.eval (Circuit.ofCodes m (D.gates x))
  set Q : Qubits m →ₗ[ℂ] Qubits m :=
    (restrictOutcomes (accepting m)).adjoint ∘ₗ restrictOutcomes (accepting m)
  set Q' : Qubits m →ₗ[ℂ] Qubits m := U.toLinearMap.adjoint ∘ₗ Q ∘ₗ U.toLinearMap
  have hma_eq : m - a = w := by omega
  set E_raw : Qubits (m - a) →ₗ[ℂ] Qubits m :=
    (embedState (blockEmb a (by omega)) (fun _ => false)).toLinearMap
  set E : Qubits w →ₗ[ℂ] Qubits m :=
    (embedState (D.witnessQubits x) (fun _ => false)).toLinearMap
  have hEE : E.adjoint ∘ₗ E = LinearMap.id := by
    refine LinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_right]
    exact (embedState (D.witnessQubits x) (fun _ => false)).inner_map_map φ ψ
  have hP_eq : E ∘ₗ E.adjoint = E_raw ∘ₗ E_raw.adjoint := by
    let eCast := castQubitsEquiv hma_eq
    have hfactor : ∀ ψ : Qubits (m - a), E_raw ψ = E (eCast ψ) := by
      intro ψ
      rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, map_smul]
      congr 1
      dsimp only [E_raw, E, eCast]
      rw [LinearIsometry.coe_toLinearMap, LinearIsometry.coe_toLinearMap,
        castQubitsEquiv_ket hma_eq, embedState_ket, embedState_ket]
      congr 1; funext q
      rw [glue_blockEmb_apply, D.glue_witnessQubits_apply]
      dsimp only
      by_cases hq : a ≤ (q : ℕ) ∧ (q : ℕ) < a + (m - a)
      · rw [dite_eq_left hq, dite_eq_left (by omega : a ≤ (q : ℕ) ∧ (q : ℕ) < a + w)]
      · rw [dite_eq_right hq, dite_eq_right (by omega : ¬(a ≤ (q : ℕ) ∧ (q : ℕ) < a + w))]
    have hEraw_eq : E_raw = E ∘ₗ eCast.toLinearMap := LinearMap.ext hfactor
    rw [hEraw_eq, LinearMap.adjoint_comp, adjoint_linearIsometryEquiv eCast]
    refine LinearMap.ext fun u => ?_
    change E (E.adjoint u) = E (eCast (eCast.symm (E.adjoint u)))
    rw [eCast.apply_symm_apply]
  set P : Qubits m →ₗ[ℂ] Qubits m := E ∘ₗ E.adjoint
  have hP_idem : P ∘ₗ P = P := by
    dsimp only [P]
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc E.adjoint E, hEE, LinearMap.id_comp]
  have hQ_idem : Q ∘ₗ Q = Q := by
    dsimp only [Q]
    have hres_adj (v : EuclideanSpace ℂ (accepting m)) :
        (restrictOutcomes (accepting m)).adjoint v =
          WithLp.toLp 2 (fun y : Fin m → Bool =>
            if hy : y ∈ accepting m then v.ofLp ⟨y, hy⟩ else 0) := by
      ext y
      rw [← inner_ket_left, LinearMap.adjoint_inner_right, PiLp.inner_apply]
      change _ = if hy : y ∈ accepting m then v.ofLp ⟨y, hy⟩ else 0
      by_cases hy : y ∈ accepting m
      · rw [dite_eq_left hy, Finset.sum_eq_single ⟨y, hy⟩]
        · change inner ℂ ((ket y).ofLp y) (v.ofLp ⟨y, hy⟩) = v.ofLp ⟨y, hy⟩
          simp [ket_apply]
        · intro b _ hne
          have : b.1 ≠ y := fun h => hne (Subtype.ext h)
          change inner ℂ ((ket y).ofLp b.1) (v.ofLp b) = 0
          simp [ket_apply, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hy]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : b.1 ≠ y := fun h => hy (h ▸ b.2)
        change inner ℂ ((ket y).ofLp b.1) (v.ofLp b) = 0
        simp [ket_apply, this]
    have hrr : restrictOutcomes (accepting m) ∘ₗ (restrictOutcomes (accepting m)).adjoint =
        LinearMap.id := by
      ext v p
      rw [LinearMap.comp_apply, LinearMap.id_apply, hres_adj]
      change (if hp : p.1 ∈ accepting m then v.ofLp ⟨p.1, hp⟩ else 0) = v.ofLp p
      rw [dite_eq_left p.2]
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (restrictOutcomes _), hrr, LinearMap.id_comp]
  have hQ'_idem : Q' ∘ₗ Q' = Q' := by
    have hUU : U.toLinearMap ∘ₗ U.toLinearMap.adjoint = LinearMap.id := by
      refine LinearMap.ext fun ψ => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, adjoint_linearIsometryEquiv U]
      change U (U.symm ψ) = ψ; exact U.apply_symm_apply ψ
    dsimp only [Q']
    calc (U.toLinearMap.adjoint ∘ₗ Q ∘ₗ U.toLinearMap) ∘ₗ
          (U.toLinearMap.adjoint ∘ₗ Q ∘ₗ U.toLinearMap)
        = U.toLinearMap.adjoint ∘ₗ Q ∘ₗ (U.toLinearMap ∘ₗ U.toLinearMap.adjoint) ∘ₗ Q ∘ₗ
            U.toLinearMap := by simp only [LinearMap.comp_assoc]
      _ = U.toLinearMap.adjoint ∘ₗ (Q ∘ₗ Q) ∘ₗ U.toLinearMap := by
          rw [hUU, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
      _ = Q' := by rw [hQ_idem]
  set W : Qubits m →ₗ[ℂ] Qubits m :=
    ((2 : ℂ) • P - LinearMap.id) ∘ₗ ((2 : ℂ) • Q' - LinearMap.id)
  have hW_eq_step :
      ((2 : ℂ) • (E_raw ∘ₗ E_raw.adjoint) - LinearMap.id) ∘ₗ
        (U.toLinearMap.adjoint ∘ₗ ((2 : ℂ) • Q - LinearMap.id) ∘ₗ U.toLinearMap) = W := by
    rw [← hP_eq]
    dsimp only [W, Q']
    congr 1
    have hUadjU : U.toLinearMap.adjoint ∘ₗ U.toLinearMap = LinearMap.id := by
      refine LinearMap.ext fun ψ => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, adjoint_linearIsometryEquiv U]
      change U.symm (U ψ) = ψ; exact U.symm_apply_apply ψ
    refine LinearMap.ext fun ψ => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul]
    rw [← LinearMap.comp_apply (f := U.toLinearMap.adjoint) (g := U.toLinearMap), hUadjU,
      LinearMap.id_apply]
  have hQ'_accept : E.adjoint ∘ₗ Q' ∘ₗ E = D.acceptOp x := by
    have hmap_eq : ∀ ψ : Qubits w,
        D.acceptMap x ψ = restrictOutcomes (accepting m) (U (E ψ)) := by
      intro ψ
      rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, map_smul, map_smul, InputGeneratedCircuitFamily.acceptMap_ket]
      dsimp only [E, U]
      rw [LinearIsometry.coe_toLinearMap, embedState_ket]; rfl
    have hre : ∀ ψ : Qubits w,
        RCLike.re (inner ℂ ψ ((E.adjoint ∘ₗ Q' ∘ₗ E) ψ)) =
          RCLike.re (inner ℂ ψ (D.acceptOp x ψ)) := by
      intro ψ
      rw [D.re_inner_acceptOp x ψ, hmap_eq ψ]
      dsimp only [Q', Q]
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      change RCLike.re (inner ℂ (restrictOutcomes (accepting m) (U (E ψ)))
        (restrictOutcomes (accepting m) (U (E ψ)))) = _
      rw [inner_self_eq_norm_sq]
    have hS1 : (E.adjoint ∘ₗ Q' ∘ₗ E).IsSymmetric := by
      intro u v
      dsimp only [Q', Q]
      simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
    have hS2 : (D.acceptOp x).IsSymmetric := (D.isPositive_acceptOp x).isSymmetric
    set T := E.adjoint ∘ₗ Q' ∘ₗ E - D.acceptOp x
    have hST : T.IsSymmetric := fun u v => by
      simp only [T, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hS1 u v, hS2 u v]
    have hTre : ∀ ψ, RCLike.re (inner ℂ ψ (T ψ)) = 0 := fun ψ => by
      simp only [T, LinearMap.sub_apply, inner_sub_right, map_sub, hre ψ, sub_self]
    have hT0 : ∀ u v, inner ℂ u (T v) = 0 := by
      have hre2 (u v : Qubits w) : RCLike.re (inner ℂ u (T v)) = 0 := by
        have h := hTre (u + v)
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add,
          hTre u, hTre v, zero_add, add_zero, ← hST v u, ← inner_conj_symm (T v) u] at h
        have hconj : RCLike.re ((starRingEnd ℂ) (inner ℂ u (T v))) =
            RCLike.re (inner ℂ u (T v)) := by simp only [RCLike.re_to_complex, Complex.conj_re]
        rw [hconj] at h
        linarith
      intro u v
      apply Complex.ext
      · simpa using hre2 u v
      · have hI := hre2 (Complex.I • u) v
        rw [inner_smul_left] at hI
        simpa [Complex.mul_re] using hI
    exact sub_eq_zero.mp (LinearMap.ext fun v => ext_inner_left ℂ fun u => by
      simpa [T] using hT0 u v)
  have hCheb := adjoint_comp_walkPow_eq_chebyshev E P Q' W hEE rfl hP_idem hQ'_idem rfl d
  rw [hQ'_accept] at hCheb
  -- Evaluate the Hadamard-test circuit on embedState (witnessQubits) 0 ψ for any ψ : Qubits w
  set emb : Fin m ↪ Fin N := blockEmb (a + 2) le_rfl
  let restB (b : Bool) : Fin N → Bool := fun q => if (q : ℕ) = 0 then b else false
  have hwalk_n : ∀ (n : ℕ) (b : Bool) (φ : Qubits m),
      Circuit.eval (Circuit.ofCodes N ((List.range n).flatMap fun _ =>
          ctrlWalkStepCodes a (D.gates x)))
        (embedState emb (restB b) φ) =
      embedState emb (restB b) (if b then (W ^ n) φ else φ) := by
    intro n
    induction n with
    | zero =>
      intro b φ
      simp only [List.range_zero, List.flatMap_nil, Circuit.ofCodes, List.filterMap_nil,
        Circuit.eval_nil, pow_zero, one_apply_eq_self, ite_self]
    | succ k ih =>
      intro b φ
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Circuit.ofCodes_append,
        Circuit.eval_append, ih b φ]
      have h1 := eval_ctrlWalkStepCodes_embed (a := a) (m := m) (gates := D.gates x) hm0
        (D.ancillaLength_le_width x)
        (D.wellFormed x) b (if b then (W ^ k) φ else φ)
      change Circuit.eval (Circuit.ofCodes N (ctrlWalkStepCodes a (D.gates x)))
          (embedState emb (restB b) (if b then (W ^ k) φ else φ)) =
        embedState emb (restB b)
          (if b then
            (((2 : ℂ) • (E_raw ∘ₗ E_raw.adjoint) - LinearMap.id) ∘ₗ
              (U.toLinearMap.adjoint ∘ₗ ((2 : ℂ) • Q - LinearMap.id) ∘ₗ U.toLinearMap))
              (if b then (W ^ k) φ else φ)
          else if b then (W ^ k) φ else φ) at h1
      rw [hW_eq_step] at h1
      rw [h1]
      cases b <;> simp [pow_succ']
  have hwalk_d (b : Bool) (φ : Qubits m) := hwalk_n d b φ
  have hW_iso : ∀ φ : Qubits m, ‖W φ‖ = ‖φ‖ := by
    intro φ
    have h1 := hwalk_n 1 true φ
    simp only [List.range_one, List.flatMap_singleton, ↓reduceIte, pow_one] at h1
    have hnorm := congrArg norm h1
    rw [(Circuit.eval _).norm_map, (embedState emb _).norm_map,
      (embedState emb _).norm_map] at hnorm
    exact hnorm.symm
  have hWd_iso : ∀ n (φ : Qubits m), ‖(W ^ n) φ‖ = ‖φ‖ := by
    intro n
    induction n with
    | zero => intro φ; simp
    | succ n ih => intro φ; rw [pow_succ', mul_apply_eq_comp, hW_iso, ih]
  -- Compute ‖acceptMap (chebWalkFamily D) z ψ‖^2 for any unit vector ψ : Qubits w
  have hquad (ψ : Qubits (D.witnessLength x)) :
      RCLike.re (inner ℂ (castQubitsEquiv hw_eq.symm ψ)
        ((chebWalkFamily D).acceptOp z (castQubitsEquiv hw_eq.symm ψ))) =
      (‖ψ‖ ^ 2 + RCLike.re (inner ℂ ψ
        ((Polynomial.aeval ((2 : ℂ) • D.acceptOp x - 1)
          (Polynomial.Chebyshev.T ℤ (d : ℤ))) ψ))) / 2 := by
    rw [(chebWalkFamily D).re_inner_acceptOp z]
    -- Transport to fixed width N via acceptMap_ket
    have hinner_eq : ‖(chebWalkFamily D).acceptMap z (castQubitsEquiv hw_eq.symm ψ)‖ ^ 2 =
        ‖restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N (chebWalkGates a (D.gates x) d))
            (embedState emb (restB false) (E ψ)))‖ ^ 2 := by
      have hmap_eq : (chebWalkFamily D).acceptMap z (castQubitsEquiv hw_eq.symm ψ) =
          restrictOutcomes (accepting ((chebWalkFamily D).width z))
            (Circuit.eval
              (Circuit.ofCodes ((chebWalkFamily D).width z) ((chebWalkFamily D).gates z))
              (embedState ((chebWalkFamily D).witnessQubits z) (fun _ => false)
                (castQubitsEquiv hw_eq.symm ψ))) := by
        rw [← sum_smul_ket (castQubitsEquiv hw_eq.symm ψ), map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, map_smul, map_smul, InputGeneratedCircuitFamily.acceptMap_ket,
          embedState_ket]
        rfl
      have hstate_eq :
          castQubitsEquiv hN_eq
            (Circuit.eval
              (Circuit.ofCodes ((chebWalkFamily D).width z) ((chebWalkFamily D).gates z))
              (embedState ((chebWalkFamily D).witnessQubits z) (fun _ => false)
                (castQubitsEquiv hw_eq.symm ψ))) =
          Circuit.eval (Circuit.ofCodes N (chebWalkGates a (D.gates x) d))
            (embedState emb (restB false) (E ψ)) := by
        rw [hgates_eq, castQubitsEquiv_eval_ofCodes hN_eq]
        congr 1
        rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, map_smul, map_smul, map_smul]
        congr 1
        dsimp only [E]
        rw [LinearIsometry.coe_toLinearMap, castQubitsEquiv_ket hw_eq.symm, embedState_ket,
          castQubitsEquiv_ket hN_eq, embedState_ket, embedState_ket]
        congr 1; funext q
        rw [(chebWalkFamily D).glue_witnessQubits_apply, glue_blockEmb_apply]
        dsimp only
        have hanc_z : (chebWalkFamily D).ancillaLength z = a + 2 + a := by
          rw [chebWalkFamily_ancillaLength, huf]; omega
        by_cases hq : a + 2 ≤ (q : ℕ) ∧ (q : ℕ) < a + 2 + m
        · rw [dite_eq_left hq, D.glue_witnessQubits_apply]; dsimp only
          by_cases hqw : a ≤ (q : ℕ) - (a + 2) ∧ (q : ℕ) - (a + 2) < a + w
          · rw [dite_eq_left hqw, dite_eq_left (by omega :
              (chebWalkFamily D).ancillaLength z ≤ (q : ℕ) ∧
              (q : ℕ) < (chebWalkFamily D).ancillaLength z + (chebWalkFamily D).witnessLength z)]
            congr 1; ext; dsimp only; omega
          · rw [dite_eq_right hqw, dite_eq_right (by omega :
              ¬((chebWalkFamily D).ancillaLength z ≤ (q : ℕ) ∧
                (q : ℕ) < (chebWalkFamily D).ancillaLength z + (chebWalkFamily D).witnessLength z))]
        · rw [dite_eq_right hq, dite_eq_right (by omega :
            ¬((chebWalkFamily D).ancillaLength z ≤ (q : ℕ) ∧
              (q : ℕ) < (chebWalkFamily D).ancillaLength z + (chebWalkFamily D).witnessLength z))]
          simp [restB]
      rw [hmap_eq, ← norm_restrictOutcomes_castQubitsEquiv hN_eq]
      exact congrArg (fun v => ‖restrictOutcomes (accepting N) v‖ ^ 2) hstate_eq
    rw [hinner_eq]
    -- Explicitly trace H(0), walk^d, H(0), NOT(0)
    have hH0 (b : Bool) (φ : Qubits m) :
        Circuit.eval (Circuit.ofCodes N [(true, 0, [])]) (embedState emb (restB b) φ) =
          (1 / Real.sqrt 2 : ℂ) • ((if b then (-1 : ℂ) else 1) • embedState emb (restB b) φ +
            embedState emb (restB (!b)) φ) := by
      rw [← sum_smul_ket φ, map_sum, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, map_smul, embedState_ket, embedState_ket,
        eval_hadamard_zero_ket (by omega : 0 < N)]
      have hg0 : glue emb k (restB b) ⟨0, by omega⟩ = b := by
        rw [glue_blockEmb_apply]; dsimp only; rw [dite_eq_right (by omega)]; simp [restB]
      have hupd : Function.update (glue emb k (restB b)) ⟨0, by omega⟩ (!b) =
          glue emb k (restB (!b)) := by
        funext q
        by_cases hq : q = ⟨0, by omega⟩
        · subst hq; rw [Function.update_self, glue_blockEmb_apply]
          rw [dite_eq_right (by dsimp only; omega)]; simp [restB]
        · rw [Function.update_of_ne hq, glue_blockEmb_apply, glue_blockEmb_apply]
          by_cases hqm : a + 2 ≤ (q : ℕ) ∧ (q : ℕ) < a + 2 + m
          · rw [dite_eq_left hqm, dite_eq_left hqm]
          · rw [dite_eq_right hqm, dite_eq_right hqm]
            have hq0 : (q : ℕ) ≠ 0 := fun h => hq (Fin.ext h)
            simp only [restB, ite_eq_right hq0]
      rw [hg0, hupd]
      module
    have hNOT0 (b : Bool) (φ : Qubits m) :
        Circuit.eval (Circuit.ofCodes N [(false, 0, [])]) (embedState emb (restB b) φ) =
          embedState emb (restB (!b)) φ := by
      have hcl : IsClassical N [(false, 0, [])] := by
        intro g hg; simp only [List.mem_singleton] at hg; subst hg
        refine ⟨rfl, by simp, by simp, ?_⟩; simp [show 0 < N by omega]
      rw [← sum_smul_ket φ, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, map_smul, embedState_ket, embedState_ket,
        Circuit.eval_ofCodes_ket hcl]
      congr 2; funext q
      have h1 := readBit_classicalStep (false, 0, []) (glue emb k (restB b)) q.1
      rw [classicalRun_cons, classicalRun_nil]
      have hread : classicalStep (false, 0, []) (glue emb k (restB b)) q =
          readBit (classicalStep (false, 0, []) (glue emb k (restB b))) q.1 :=
        (readBit_of_lt _ q.2).symm
      rw [hread, h1]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil]
      by_cases hq : (q : ℕ) = 0
      · have hq0 : q = ⟨0, by omega⟩ := Fin.ext hq
        rw [hq0, readBit_of_lt _ (by omega : 0 < N), glue_blockEmb_apply, glue_blockEmb_apply]
        dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        simp [restB, show 0 < N by omega]
      · simp only [hq, false_and, decide_false, Bool.false_and, Bool.xor_false, readBit_of_lt _ q.2]
        rw [glue_blockEmb_apply, glue_blockEmb_apply]; dsimp only
        by_cases hqm : a + 2 ≤ (q : ℕ) ∧ (q : ℕ) < a + 2 + m
        · rw [dite_eq_left hqm, dite_eq_left hqm]
        · rw [dite_eq_right hqm, dite_eq_right hqm]; simp only [restB, ite_eq_right hq]
    have hres_false (φ : Qubits m) :
        restrictOutcomes (accepting N) (embedState emb (restB false) φ) = 0 := by
      rw [← sum_smul_ket φ, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, map_smul, embedState_ket]
      have hnot : glue emb k (restB false) ∉ accepting N := by
        rw [mem_accepting (by omega : 0 < N), glue_blockEmb_apply]
        dsimp only; rw [dite_eq_right (by omega)]; simp [restB]
      refine smul_eq_zero_of_right _ (by
        ext p
        have hne : p.1 ≠ glue emb k (restB false) := fun h => hnot (h ▸ p.2)
        change (ket (glue emb k (restB false))).ofLp p.1 = 0
        rw [ket_apply, ite_eq_right hne])
    have hres_true_norm (φ : Qubits m) :
        ‖restrictOutcomes (accepting N) (embedState emb (restB true) φ)‖ ^ 2 = ‖φ‖ ^ 2 := by
      have hsupp : ∀ y : Fin N → Bool, (embedState emb (restB true) φ).ofLp y ≠ 0 →
          y ∈ accepting N := by
        intro y hy
        by_contra hnot
        apply hy
        rw [← sum_smul_ket φ, map_sum, ← inner_ket_left, inner_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_smul, inner_smul_right, embedState_ket, inner_ket_ket]
        have hne : y ≠ glue emb k (restB true) := by
          intro h; apply hnot; rw [h, mem_accepting (by omega : 0 < N), glue_blockEmb_apply]
          dsimp only; rw [dite_eq_right (by omega)]; simp [restB]
        simp [hne]
      have hnorm_sq : ‖restrictOutcomes (accepting N) (embedState emb (restB true) φ)‖ ^ 2 =
          ‖embedState emb (restB true) φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ accepting N)]
        have hzero : ∑ y ∈ Finset.univ.filter (fun y => y ∉ accepting N),
            ‖(embedState emb (restB true) φ).ofLp y‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have h0 : (embedState emb (restB true) φ).ofLp y = 0 :=
            by_contra fun h => (Finset.mem_filter.mp hy).2 (hsupp y h)
          simp [h0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun p _ => p.1)
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hnorm_sq, (embedState emb (restB true)).norm_map]
    have hsqrt_sq : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hcircuit :
        Circuit.eval (Circuit.ofCodes N (chebWalkGates a (D.gates x) d))
          (embedState emb (restB false) (E ψ)) =
        embedState emb (restB true) ((1 / 2 : ℂ) • (E ψ + (W ^ d) (E ψ))) +
        embedState emb (restB false) ((1 / 2 : ℂ) • (E ψ - (W ^ d) (E ψ))) := by
      have hsplit : chebWalkGates a (D.gates x) d =
          [(true, 0, [])] ++ ((List.range d).flatMap fun _ => ctrlWalkStepCodes a (D.gates x)) ++
            [(true, 0, [])] ++ [(false, 0, [])] := by
        unfold chebWalkGates; simp [List.append_assoc]
      rw [hsplit, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
        Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, hH0 false (E ψ)]
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul, Bool.not_false, map_smul, map_add]
      rw [hwalk_d false, hwalk_d true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hH0 false, hH0 true]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_smul,
        map_smul, map_add, hNOT0]
      simp only [map_sub, neg_smul, one_smul, smul_add, smul_neg, smul_smul, hsqrt_sq]
      module
    have hEnorm : ‖E ψ‖ = ‖ψ‖ := (embedState (D.witnessQubits x) (fun _ => false)).norm_map ψ
    rw [hcircuit, map_add, hres_false, add_zero, hres_true_norm, norm_smul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, mul_pow, norm_add_sq (𝕜 := ℂ),
      hWd_iso d (E ψ), hEnorm]
    have hinner_cheb :
        inner ℂ (E ψ) ((W ^ d) (E ψ)) =
          inner ℂ ψ ((Polynomial.aeval ((2 : ℂ) • D.acceptOp x - 1)
            (Polynomial.Chebyshev.T ℤ (d : ℤ))) ψ) := by
      rw [← hCheb, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rw [hinner_cheb]
    ring
  -- Sum over the orthonormal eigenbasis of D.acceptOp x
  set hS := (D.isPositive_acceptOp x).isSymmetric
  set bW := hS.eigenvectorBasis rfl
  set bZ := bW.map (castQubitsEquiv hw_eq.symm)
  rw [InputGeneratedCircuitFamily.normTrace_eq, LinearMap.trace_eq_sum_inner _ bZ, map_sum]
  conv_lhs => arg 2; rw [hw_eq]
  have hterm (i : Fin (Module.finrank ℂ (Qubits w))) :
      RCLike.re (inner ℂ (bZ i) ((chebWalkFamily D).acceptOp z (bZ i))) =
        (1 + (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (2 * hS.eigenvalues rfl i - 1)) / 2 := by
    have h1 := hquad (bW i)
    have hnorm : ‖bW i‖ = 1 := bW.norm_eq_one i
    change RCLike.re (inner ℂ (castQubitsEquiv hw_eq.symm (bW i))
      ((chebWalkFamily D).acceptOp z (castQubitsEquiv hw_eq.symm (bW i)))) = _
    rw [h1, hnorm, one_pow]
    have heig : ∀ p : Polynomial ℤ,
        Polynomial.aeval ((2 : ℂ) • D.acceptOp x - 1) p (bW i) =
          (((Polynomial.aeval (2 * hS.eigenvalues rfl i - 1) p : ℝ) : ℂ)) • bW i := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [map_add, LinearMap.add_apply, ihp, ihq, Complex.ofReal_add, add_smul]
      | monomial n c =>
        simp only [Polynomial.aeval_monomial, eq_intCast]
        have hpow : ∀ k : ℕ, (((2 : ℂ) • D.acceptOp x - 1) ^ k) (bW i) =
            (((2 * hS.eigenvalues rfl i - 1) ^ k : ℝ) : ℂ) • bW i := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', mul_apply_eq_comp, ihk, map_smul, LinearMap.sub_apply,
              LinearMap.smul_apply, one_apply_eq_self, hS.apply_eigenvectorBasis rfl i,
              show hS.eigenvectorBasis rfl i = bW i from rfl, smul_smul]
            nth_rw 2 [← one_smul ℂ (bW i)]
            rw [← sub_smul, smul_smul]
            congr 1; push_cast; ring_nf; rfl
        have hmul_c : ((c : Qubits w →ₗ[ℂ] Qubits w) *
            ((2 : ℂ) • D.acceptOp x - 1) ^ n) (bW i) =
            (c : ℂ) • ((((2 : ℂ) • D.acceptOp x - 1) ^ n) (bW i)) := by
          rw [mul_apply_eq_comp, ← zsmul_one c, LinearMap.smul_apply, one_apply_eq_self,
            ← Int.cast_smul_eq_zsmul ℂ c]
        rw [hmul_c, hpow n, smul_smul]
        congr 1; push_cast; ring
    have haeval_T :
        (Polynomial.aeval (2 * hS.eigenvalues rfl i - 1)
          (Polynomial.Chebyshev.T ℤ (d : ℤ)) : ℝ) =
        (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (2 * hS.eigenvalues rfl i - 1) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      congr 1
      simp [Polynomial.Chebyshev.map_T]
    rw [heig (Polynomial.Chebyshev.T ℤ (d : ℤ)), haeval_T, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow, mul_one,
      RCLike.re_to_complex, Complex.ofReal_re]
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdim : (Module.finrank ℂ (Qubits w) : ℝ) = (2 : ℝ) ^ w := by
    simp [Qubits]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  rw [hdim]
  dsimp only [w]
  field_simp [h2pos.ne']

end ControlledWalkCircuit

end Papers.arxiv_2411_02602
