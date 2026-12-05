module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Paolo Zuliani, Sadegh
   Soudjani, "Automated Verification of Silq Quantum Programs using SMT Solvers",
   arXiv:2406.03119, https://arxiv.org/abs/2406.03119, DOI:
   https://doi.org/10.1109/QSW62656.2024.00027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
public import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Papers.arxiv_2406_03119.SMTEncoding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case Studies 2 & 3: Deutsch–Jozsa, Bernstein–Vazirani, and Oracle Combinatorics

This module formalizes Example 1 (`main.tex:470-480`) and Sections 6.2–6.4 (`main.tex:714-829`,
Figures 2, 7, and 8) of Marco Lewis, Paolo Zuliani, and Sadegh Soudjani,
*Automated Verification of Silq Quantum Programs using SMT Solvers* (`arXiv:2406.03119`):
- The ancilla-free `n`-qubit Hadamard + phase-oracle `if f(x) { phase(pi); }` + Hadamard
  QRAM program model matching Example 1 (`main.tex:470-480`) and Figure 2 (`main.tex:294-317`).
- Exact amplitude bridge relating this ancilla-free QRAM evolution to `Cslib.Quantum.run` of
  `Cslib.Quantum.bernsteinVazirani` in `CslibFrontier`.
- **Section 6.2 (Deutsch–Jozsa, `main.tex:714-742`, Figure 7):** equivalence with the
  `SUM[x](f)` specification, full verification of `djQRAMProgram n` against `fixed_dj[rand]`
  for all `n ≥ 1`, and the 2-qubit Figure 7 / Equation (2) specialization.
- **Section 6.3 (Bernstein–Vazirani, `main.tex:744-769`, Figure 8):** exact state recovery
  `djFinalState n (fun x => s ⬝ᵥ x) = ket s`, full verification of the same QRAM program
  against `fixed_bernvaz[cert]` for all `n`, and concrete `QF_NRA` verification for `n = 2`.
- **Section 6.4 (Oracle state-space combinatorics, `main.tex:820-822`):** exact cardinalities
  `2ⁿ` for Bernstein–Vazirani oracles vs `C(2ⁿ, 2^{n-1}) + 2` for Deutsch–Jozsa oracles, and
  strict dominance `2ⁿ < C(2ⁿ, 2^{n-1}) + 2` for all `n ≥ 1`.

## Main definitions

* `Papers.arxiv_2406_03119.hadamardLayer`: `n`-qubit unitary Hadamard matrix `H^{⊗n}`.
* `Papers.arxiv_2406_03119.djFinalState`: exact post-circuit state of Example 1 / Figure 2.
* `Papers.arxiv_2406_03119.djQRAMProgram`: executable QRAM program model of Example 1.
* `Papers.arxiv_2406_03119.IsConstant`: constant Boolean function predicate.
* `Papers.arxiv_2406_03119.djSpec`, `Papers.arxiv_2406_03119.bvSpec`: `SilSpeq`
  specifications for Figures 7 and 8.
* `Papers.arxiv_2406_03119.bv2ProgFormula`, `Papers.arxiv_2406_03119.bv2PostFormula`:
  concrete `Cslib.Logic.RealArithmetic.Formula` (`QF_NRA`) obligations for 2-qubit
  Bernstein–Vazirani.

## Main results

* `Papers.arxiv_2406_03119.djFinalState_eq_cslib_bernsteinVazirani`: amplitude-by-amplitude
  equivalence with `Cslib.Quantum.bernsteinVazirani`.
* `Papers.arxiv_2406_03119.djQRAMProgram_verified`,
  `Papers.arxiv_2406_03119.dj2QRAMProgram_verified`: full QRAM/SilSpeq verification of
  Deutsch–Jozsa (`main.tex:714-742`).
* `Papers.arxiv_2406_03119.bvQRAMProgram_verified`,
  `Papers.arxiv_2406_03119.bv2QRAMProgram_verified`,
  `Papers.arxiv_2406_03119.bv2_qfnra_verified`: full QRAM/SilSpeq and `QF_NRA` verification
  of Bernstein–Vazirani (`main.tex:744-769`).
* `Papers.arxiv_2406_03119.card_bvOracles`, `Papers.arxiv_2406_03119.card_djOracles`,
  `Papers.arxiv_2406_03119.card_bvOracles_lt_card_djOracles`: Section 6.4 oracle counts
  (`main.tex:822`).
-/

public section

namespace Papers.arxiv_2406_03119

open Cslib.Quantum Cslib.BitString Cslib.Logic.RealArithmetic Matrix Finset

/-! ### `n`-Qubit Hadamard Layer and Phase-Kickback Circuit (Example 1, `main.tex:470-480`) -/

/-- The `n`-qubit Hadamard matrix `H^{⊗n}` with entries `2^{-n/2} (-1)^{x ⬝ᵥ y}`. -/
noncomputable def hadamardLayerMatrix (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x =>
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (x ⬝ᵥ y) : ℝ) : ℂ)

/-- `H^{⊗n}` is unitary on `Fin n → Bool` by row orthogonality of `(-1)^{x ⬝ᵥ y}`. -/
theorem hadamardLayerMatrix_mem_unitaryGroup (n : ℕ) :
    hadamardLayerMatrix n ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hadamardLayerMatrix, Matrix.of_apply, Matrix.star_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hsum : (∑ z : Fin n → Bool,
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (z ⬝ᵥ y) : ℝ) : ℂ) *
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((signVal (z ⬝ᵥ x) : ℝ) : ℂ))) =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) *
        ((∑ z : Fin n → Bool, signVal (y ⬝ᵥ z) * signVal (x ⬝ᵥ z) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.ofReal_mul, ← hsq, dotProduct_comm z y, dotProduct_comm z x]
    ring
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct, Fintype.card_fin]
  split_ifs
  · rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  · simp

/-- Unitary operator `H^{⊗n}` in `unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def hadamardLayer (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨hadamardLayerMatrix n, hadamardLayerMatrix_mem_unitaryGroup n⟩

theorem hadamardLayer_eval_apply (n : ℕ) (ψ : Qubits n) (y : Fin n → Bool) :
    (unitaryEquiv (hadamardLayer n) ψ).ofLp y =
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ∑ x : Fin n → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) * ψ.ofLp x := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (hadamardLayerMatrix n y x) * ψ.ofLp x = _
  simp only [hadamardLayerMatrix, Matrix.of_apply, mul_assoc]

/-- `hadamardLayer n` coincides with `Cslib.Quantum.hadamardTransform` on `Qubits n`. -/
theorem unitaryEquiv_hadamardLayer_eq_hadamardTransform (n : ℕ) (ψ : Qubits n) :
    unitaryEquiv (hadamardLayer n) ψ =
      hadamardTransform (Equiv.prodPUnit (Fin n → Bool)).symm ψ := by
  ext y
  rw [hadamardLayer_eval_apply, hadamardTransform_apply]
  simp [Fintype.card_fin]

/-- Exact post-circuit quantum state of Figure 2 / Example 1 (`H^{⊗n}`, controlled `phase(π)`
on `f(x)`, `H^{⊗n}`) starting from `|0ⁿ⟩`. -/
noncomputable def djFinalState (n : ℕ) (f : (Fin n → Bool) → Bool) : Qubits n :=
  unitaryEquiv (hadamardLayer n)
    (unitaryEquiv (controlledPhase Real.pi f)
      (unitaryEquiv (hadamardLayer n) (ket (0 : Fin n → Bool))))

/-- The final state of the Deutsch–Jozsa / Bernstein–Vazirani circuit is a unit vector. -/
theorem norm_djFinalState (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ‖djFinalState n f‖ = 1 := by
  simp [djFinalState]

/-- **Walsh–Hadamard amplitude formula (`main.tex:297-312, 470-480`):**
After `H^{⊗n}`, controlled `phase(π)` on `f`, and `H^{⊗n}`, the amplitude of `|y⟩` is
`2⁻ⁿ ∑_x (-1)^{f(x)} (-1)^{x ⬝ᵥ y}`. -/
theorem djFinalState_apply (n : ℕ) (f : (Fin n → Bool) → Bool) (y : Fin n → Bool) :
    (djFinalState n f).ofLp y =
      ((((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, signVal (f x) * signVal (x ⬝ᵥ y) : ℝ) : ℂ) := by
  have h2 : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [djFinalState, hadamardLayer_eval_apply]
  have hinner : ∀ x : Fin n → Bool,
      (unitaryEquiv (controlledPhase Real.pi f)
        (unitaryEquiv (hadamardLayer n) (ket (0 : Fin n → Bool)))).ofLp x =
      ((signVal (f x) : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    intro x
    rw [controlledPhase_pi_eval_apply, hadamardLayer_eval_apply]
    have hsum0 : (∑ a : Fin n → Bool,
        ((signVal (a ⬝ᵥ x) : ℝ) : ℂ) * (ket (0 : Fin n → Bool)).ofLp a) = 1 := by
      have hterm : ∀ a : Fin n → Bool,
          ((signVal (a ⬝ᵥ x) : ℝ) : ℂ) * (ket (0 : Fin n → Bool)).ofLp a =
            if a = 0 then 1 else 0 := by
        intro a
        rw [ket_apply]
        by_cases ha : a = 0
        · subst ha; simp [Bool.zero_eq_false]
        · simp [ha]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum0, mul_one]
  simp only [hinner, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  rw [← h2]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- **Bridge to `CslibFrontier`'s canonical `bernsteinVazirani` / `DeutschJozsa` circuit:**
The ancilla-free Silq `phase(pi)` circuit produces the exact same amplitude at every `|y⟩` as
`Cslib.Quantum.run (Cslib.Quantum.bernsteinVazirani e) (Cslib.Quantum.bernsteinVaziraniInit e)`
on its `b = true` slice. -/
theorem djFinalState_eq_cslib_bernsteinVazirani (n : ℕ) (f : (Fin n → Bool) → Bool)
    (y : Fin n → Bool) :
    (djFinalState n f).ofLp y =
      (Cslib.Quantum.run
        (Cslib.Quantum.bernsteinVazirani (Cslib.BitString.equivFin n).symm)
        (Cslib.Quantum.bernsteinVaziraniInit (Cslib.BitString.equivFin n).symm)
        (fun i => f ((Cslib.BitString.equivFin n).symm i)) 1).ofLp
        (Cslib.BitString.equivFin n y, true, ()) := by
  rw [djFinalState_apply, Cslib.Quantum.run_bernsteinVazirani_apply]
  simp [Fintype.card_fin]

/-! ### Example 1 (`main.tex:470-480`): Executable QRAM Program Model -/

/-- **Example 1 (`main.tex:470-480`) & Figure 2 (`main.tex:294-317`):**
Executable `n`-qubit QRAM program model for both the Deutsch–Jozsa and Bernstein–Vazirani
algorithms (`main.tex:747-748`). For `n = 2`, the first five tuples match Example 1's exact
SSA register sequence `(x, 2, 0), …, (x, 2, 4)` and control stacks `Γ_e = []`, `Γ_1 = [f(x)]`,
with the sixth tuple modeling `return x` from Figure 2. -/
noncomputable def djQRAMProgram (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ExecQRAMProgram n String :=
  let m0 : Memory String := Memory.empty.update "x" ⟨"x", n, 0⟩
  let m1 : Memory String := Memory.empty.update "x" ⟨"x", n, 1⟩
  let m2 : Memory String := Memory.empty.update "x" ⟨"x", n, 2⟩
  let m3 : Memory String := Memory.empty.update "x" ⟨"x", n, 3⟩
  let mc4 : Memory String := Memory.empty.update "x" ⟨"x", n, 4⟩
  [ ⟨.qinit "x" n (0 : Fin n → Bool), m0, .skip, Memory.empty, []⟩,
    ⟨.qop (hadamardLayer n) "x", m1, .skip, Memory.empty, []⟩,
    ⟨.qop (globalPhase Real.pi) "x", m2, .skip, Memory.empty, [.quantum f]⟩,
    ⟨.qop (hadamardLayer n) "x", m3, .skip, Memory.empty, []⟩,
    ⟨.qmeas "x", Memory.empty, .cmeas "x", mc4, []⟩,
    ⟨.skip, Memory.empty, .ret "x", mc4, []⟩ ]

/-- The Deutsch–Jozsa / Bernstein–Vazirani QRAM program model is well-formed for every `n`
and oracle `f`. -/
theorem djQRAMProgram_wellFormed (n : ℕ) (f : (Fin n → Bool) → Bool) :
    QRAMProgram.IsWellFormed (djQRAMProgram n f) := by
  rw [QRAMProgram.isWellFormed_iff]
  intro t ht
  have hreg (v : ℕ) : (Memory.empty.update "x" ⟨"x", n, v⟩).IsConsistent :=
    Memory.isConsistent_update Memory.isConsistent_empty rfl
  simp only [djQRAMProgram, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact QRAMTuple.isWellFormed_of_cskip rfl (hreg 0) Memory.isConsistent_empty
  · exact QRAMTuple.isWellFormed_of_cskip rfl (hreg 1) Memory.isConsistent_empty
  · exact QRAMTuple.isWellFormed_of_cskip rfl (hreg 2) Memory.isConsistent_empty
  · exact QRAMTuple.isWellFormed_of_cskip rfl (hreg 3) Memory.isConsistent_empty
  · exact QRAMTuple.isWellFormed_of_meas rfl rfl Memory.isConsistent_empty (hreg 4)
  · exact QRAMTuple.isWellFormed_of_qskip rfl Memory.isConsistent_empty (hreg 4)

/-- Initial QRAM state for `djQRAMProgram n`. -/
noncomputable def djInitState (n : ℕ) : QRAMState n String where
  qstate := ket (0 : Fin n → Bool)
  cstore := fun _ => 0
  retVal := none

private theorem allQuantum_nil_dj (n : ℕ) :
    ExecControl.allQuantum ([] : List (ExecControl n String)) = fun _ => true :=
  funext ExecControl.allQuantum_nil

private theorem allQuantum_single_oracle (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ExecControl.allQuantum ([ExecControl.quantum f] : List (ExecControl n String)) = f := by
  funext b
  simp [ExecControl.allQuantum_cons_quantum, ExecControl.allQuantum_nil]

/-- Exact execution characterization of `djQRAMProgram n f` under any measurement-outcome
admissibility predicate `allowMeas`: a final state is reachable iff its measured bit string
`b` satisfies `allowMeas (djFinalState n f) b` and its return value is `equivFin n b`. -/
theorem djQRAMProgram_exec_iff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (allowMeas : Qubits n → (Fin n → Bool) → Prop) (s : QRAMState n String) :
    QRAMExec allowMeas (djQRAMProgram n f) (djInitState n) s ↔
      ∃ b : Fin n → Bool, allowMeas (djFinalState n f) b ∧
        s = { qstate := ket b
              cstore := Function.update (fun _ => 0) "x" (Cslib.BitString.equivFin n b : ℕ)
              retVal := some (Cslib.BitString.equivFin n b : ℕ) } := by
  have hPh : PreservesPred (ExecControl.allQuantum ([] : List (ExecControl n String)))
      (hadamardLayer n : Matrix _ _ ℂ) := by
    rw [allQuantum_nil_dj]; exact preservesPred_const_true _
  have hPp : PreservesPred (ExecControl.allQuantum ([ExecControl.quantum f] :
      List (ExecControl n String)))
      ((globalPhase Real.pi : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) := by
    rw [allQuantum_single_oracle]; exact preservesPred_globalPhase f Real.pi
  have hctrlf : ∀ σ : String → ℤ,
      ExecControl.allClassical ([ExecControl.quantum f] : List (ExecControl n String)) σ :=
    fun σ => (ExecControl.allClassical_cons_quantum _ _ σ).mpr (ExecControl.allClassical_nil σ)
  have hstate :
      unitaryEquiv (controlledUnitary _ (hadamardLayer n) hPh)
        (unitaryEquiv (controlledUnitary _ (globalPhase Real.pi) hPp)
          (unitaryEquiv (controlledUnitary _ (hadamardLayer n) hPh)
            (ket (0 : Fin n → Bool)))) = djFinalState n f := by
    have hH : controlledUnitary _ (hadamardLayer n) hPh = hadamardLayer n :=
      (controlledUnitary_congr (allQuantum_nil_dj n) _ hPh (preservesPred_const_true _)).trans
        (controlledUnitary_true _ _)
    have hP : controlledUnitary _ (globalPhase Real.pi) hPp = controlledPhase Real.pi f :=
      (controlledUnitary_congr (allQuantum_single_oracle n f) _ hPp
        (preservesPred_globalPhase f Real.pi)).trans
        (controlledPhase_eq_controlledUnitary Real.pi f).symm
    rw [hH, hP, djFinalState]
  constructor
  · intro hexec
    obtain ⟨s1, h1, hexec⟩ := QRAMExec.inv_cons hexec
    have hs1 := QRAMStep.inv_qinit h1 (ExecControl.allClassical_nil _) rfl
    subst hs1
    obtain ⟨s2, h2, hexec⟩ := QRAMExec.inv_cons hexec
    have hs2 := QRAMStep.inv_qop h2 (ExecControl.allClassical_nil _) rfl hPh
    subst hs2
    obtain ⟨s3, h3, hexec⟩ := QRAMExec.inv_cons hexec
    have hs3 := QRAMStep.inv_qop h3 (hctrlf _) rfl hPp
    subst hs3
    obtain ⟨s4, h4, hexec⟩ := QRAMExec.inv_cons hexec
    have hs4 := QRAMStep.inv_qop h4 (ExecControl.allClassical_nil _) rfl hPh
    subst hs4
    obtain ⟨s5, h5, hexec⟩ := QRAMExec.inv_cons hexec
    obtain ⟨b, hallow, hs5⟩ := QRAMStep.inv_meas h5 (ExecControl.allClassical_nil _) rfl rfl
    subst hs5
    obtain ⟨s6, h6, hexec⟩ := QRAMExec.inv_cons hexec
    have hs6 := QRAMStep.inv_ret h6 (ExecControl.allClassical_nil _) rfl
    subst hs6
    have hsEnd := QRAMExec.inv_nil hexec
    subst hsEnd
    refine ⟨b, ?_, ?_⟩
    · simpa only [hstate] using hallow
    · simp [djInitState]
  · rintro ⟨b, hallow, rfl⟩
    refine .cons (.qinit (ExecControl.allClassical_nil _) rfl rfl) ?_
    refine .cons (.qop (ExecControl.allClassical_nil _) rfl rfl hPh) ?_
    refine .cons (.qop (hctrlf _) rfl rfl hPp) ?_
    refine .cons (.qop (ExecControl.allClassical_nil _) rfl rfl hPh) ?_
    refine .cons (.meas (ExecControl.allClassical_nil _) rfl rfl (b := b) ?_) ?_
    · simpa only [hstate] using hallow
    · have hret := QRAMStep.ret (allowMeas := allowMeas)
        (t := ⟨.skip, Memory.empty, .ret "x", Memory.empty.update "x" ⟨"x", n, 4⟩, []⟩)
        (s := { qstate := ket b
                cstore := Function.update (fun _ => 0) "x" (Cslib.BitString.equivFin n b : ℕ)
                retVal := none })
        (ExecControl.allClassical_nil _) rfl rfl
      simp only [Function.update_self] at hret
      exact .cons hret (.nil _)

/-! ### Section 6.2: Deutsch–Jozsa Algorithm (`main.tex:714-742`, Figure 7) -/

/-- A function `f : α → β` is **constant** if all inputs return the same value
(`main.tex:715`). -/
def IsConstant {α β : Type*} (f : α → β) : Prop :=
  ∃ c, ∀ x, f x = c

instance instDecidableIsConstant {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) : Decidable (IsConstant f) :=
  inferInstanceAs (Decidable (∃ c : β, ∀ x : α, f x = c))

/-- Characterization of `IsConstant` via `SUM[x](f) = ∑_x f(x)` (Figure 7, `main.tex:729-730`):
a Boolean function on `{0,1}ⁿ` is constant iff its sum of outputs is `0` or `2ⁿ`. -/
theorem isConstant_iff_sum_toNat (n : ℕ) (f : (Fin n → Bool) → Bool) :
    IsConstant f ↔
      (∑ x : Fin n → Bool, (f x).toNat) = 0 ∨ (∑ x : Fin n → Bool, (f x).toNat) = 2 ^ n := by
  have hle : ∀ x : Fin n → Bool, (f x).toNat ≤ 1 := fun x => by cases f x <;> decide
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  constructor
  · rintro ⟨c, hc⟩
    cases c
    · left
      exact Finset.sum_eq_zero fun x _ => by simp [hc x]
    · right
      calc
        ∑ x : Fin n → Bool, (f x).toNat = ∑ _x : Fin n → Bool, 1 :=
          Finset.sum_congr rfl fun x _ => by simp [hc x]
        _ = 2 ^ n := by simp [hcard]
  · intro h
    rcases h with h0 | hfull
    · refine ⟨false, fun x => ?_⟩
      have hx : (f x).toNat = 0 :=
        (Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ x)
      cases hfx : f x
      · rfl
      · simp [hfx] at hx
    · refine ⟨true, fun x => ?_⟩
      by_contra hne
      have hfx : f x = false := Bool.eq_false_iff.mpr hne
      have hlt : ∑ a : Fin n → Bool, (f a).toNat < ∑ _a : Fin n → Bool, 1 := by
        refine Finset.sum_lt_sum (fun a _ => hle a) ⟨x, Finset.mem_univ x, ?_⟩
        simp [hfx]
      have hones : ∑ _a : Fin n → Bool, (1 : ℕ) = 2 ^ n := by simp [hcard]
      omega

/-- Characterization of `Cslib.BitString.IsBalanced` via `SUM[x](f) = 2^{n-1}`
(Figure 7, `main.tex:729-731`, for `n ≥ 1`). -/
theorem isBalanced_iff_sum_toNat {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    IsBalanced f ↔ (∑ x : Fin n → Bool, (f x).toNat) = 2 ^ (n - 1) := by
  rw [isBalanced_iff, weight_eq_sum_toNat]
  have hcard : Fintype.card (Fin n → Bool) = 2 * 2 ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hcard]
  omega

/-- On a constant oracle `f`, `djFinalState n f` measures `|0ⁿ⟩` with probability `1`. -/
theorem djFinalState_prob_zero_of_const (n : ℕ) {f : (Fin n → Bool) → Bool}
    (hf : IsConstant f) :
    ‖(djFinalState n f).ofLp 0‖ ^ 2 = 1 := by
  rcases hf with ⟨c, hc⟩
  rw [djFinalState_apply]
  have hsum : (∑ x : Fin n → Bool, signVal (f x) * signVal (x ⬝ᵥ 0)) =
      (2 : ℝ) ^ n * signVal c := by
    calc
      ∑ x : Fin n → Bool, signVal (f x) * signVal (x ⬝ᵥ 0) =
          ∑ _x : Fin n → Bool, signVal c :=
        Finset.sum_congr rfl fun x _ => by simp [hc x, Bool.zero_eq_false]
      _ = (2 : ℝ) ^ n * signVal c := by simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  cases c <;> simp

/-- On a balanced oracle `f`, `djFinalState n f` has amplitude `0` (hence probability `0`)
at `|0ⁿ⟩`. -/
theorem djFinalState_prob_zero_of_balanced (n : ℕ) {f : (Fin n → Bool) → Bool}
    (hf : IsBalanced f) :
    ‖(djFinalState n f).ofLp 0‖ ^ 2 = 0 := by
  rw [djFinalState_apply]
  have hsum : (∑ x : Fin n → Bool, signVal (f x) * signVal (x ⬝ᵥ 0)) = 0 := by
    calc
      ∑ x : Fin n → Bool, signVal (f x) * signVal (x ⬝ᵥ 0) =
          ∑ x : Fin n → Bool, signVal (f x) :=
        Finset.sum_congr rfl fun x _ => by simp [Bool.zero_eq_false]
      _ = 0 := hf.sum_signVal_eq_zero
  rw [hsum]
  simp

/-- **Figure 7 (`fig:dj:silspeq`, `main.tex:723-736`):**
`SilSpeq` specification `fixed_dj[rand]` generalized to `n` qubits:
`bal = false` denotes a constant oracle (`SUM[x](f) ∈ {0, 2ⁿ}`), `bal = true` denotes a
balanced oracle (`SUM[x](f) = 2^{n-1}`), and `post` requires `bal = false → ret = 0` and
`bal = true → ret ≠ 0`. -/
def djSpec (n : ℕ) : SilSpeqSpec (((Fin n → Bool) → Bool) × Bool) ℤ where
  flag := .rand
  pre := fun inp => (inp.2 = false ∧ IsConstant inp.1) ∨ (inp.2 = true ∧ IsBalanced inp.1)
  post := fun inp r => (inp.2 = false → r = 0) ∧ (inp.2 = true → r ≠ 0)

/-- **Section 6.2 verification theorem (`main.tex:714-742`):**
For every `n : ℕ`, the Deutsch–Jozsa QRAM program `djQRAMProgram n` is non-vacuously verified
against `djSpec n` (`fixed_dj[rand]`). -/
theorem djQRAMProgram_verified (n : ℕ) :
    QRAMVerified (fun inp : ((Fin n → Bool) → Bool) × Bool => djQRAMProgram n inp.1)
      (fun _ => djInitState n) (djSpec n) := by
  rw [qramVerified_iff]
  constructor
  · let f₀ : (Fin n → Bool) → Bool := fun _ => false
    have hconst : IsConstant f₀ := ⟨false, fun _ => rfl⟩
    have hpre : (djSpec n).pre (f₀, false) := Or.inl ⟨rfl, hconst⟩
    have hrand : (djSpec n).flag.Satisfies (djFinalState n f₀) 0 := by
      change MeasFlag.rand.Satisfies (djFinalState n f₀) 0
      rw [MeasFlag.satisfies_rand_iff, djFinalState_prob_zero_of_const n hconst]
      norm_num
    refine ⟨(f₀, false), _, hpre, (djQRAMProgram_exec_iff f₀ _ _).mpr ⟨0, hrand, rfl⟩⟩
  · intro ⟨f, bal⟩ s hpre hexec
    obtain ⟨b, hallow, rfl⟩ := (djQRAMProgram_exec_iff f _ _).mp hexec
    refine ⟨(Cslib.BitString.equivFin n b : ℕ), rfl, ?_⟩
    change MeasFlag.rand.Satisfies (djFinalState n f) b at hallow
    rw [MeasFlag.satisfies_rand_iff] at hallow
    have h0eq : (Cslib.BitString.equivFin n (0 : Fin n → Bool) : ℕ) = 0 :=
      Cslib.BitString.val_equivFin_false n
    rcases hpre with ⟨rfl, hconst⟩ | ⟨rfl, hbal⟩
    · refine ⟨fun _ => ?_, fun h => absurd h Bool.false_ne_true⟩
      have hprob0 : ‖(djFinalState n f).ofLp 0‖ ^ 2 = 1 :=
        djFinalState_prob_zero_of_const n hconst
      have hmp0 : measureProb (djFinalState n f) {0} = 1 := by
        rw [measureProb, Finset.sum_singleton]
        exact hprob0
      have hb0 : b = 0 := by
        by_contra hne
        have hzero : (djFinalState n f).ofLp b = 0 :=
          ofLp_eq_zero_of_measureProb_eq_one (norm_djFinalState n f) hmp0 (by simp [hne])
        rw [hzero] at hallow
        norm_num at hallow
      subst hb0
      simp [h0eq]
    · refine ⟨fun h => absurd h.symm Bool.false_ne_true, fun _ => ?_⟩
      have hprob0 : ‖(djFinalState n f).ofLp 0‖ ^ 2 = 0 :=
        djFinalState_prob_zero_of_balanced n hbal
      have hne : b ≠ 0 := by
        intro hb0
        subst hb0
        linarith
      intro hval
      have hvalNat : (Cslib.BitString.equivFin n b : ℕ) = 0 := by exact_mod_cast hval
      have heqFin : Cslib.BitString.equivFin n b = Cslib.BitString.equivFin n 0 :=
        Fin.ext (by rw [hvalNat, h0eq])
      exact hne ((Cslib.BitString.equivFin n).injective heqFin)

/-- **Example 1 (`main.tex:470-480`) register-evolution witness:**
For `n = 2`, the five QRAM tuples of Example 1 track register `"x"` across SSA versions
`0 → 1 → 2 → 3` in quantum memory and transfer `"x"` to `(x, 2, 4)` in classical memory upon
measurement while clearing quantum memory. -/
theorem dj2QRAMProgram_example1_registers (f : (Fin 2 → Bool) → Bool) :
    ((djQRAMProgram 2 f).map fun t => (t.memQ "x", t.memC "x")) =
      [ (some ⟨"x", 2, 0⟩, none),
        (some ⟨"x", 2, 1⟩, none),
        (some ⟨"x", 2, 2⟩, none),
        (some ⟨"x", 2, 3⟩, none),
        (none, some ⟨"x", 2, 4⟩),
        (none, some ⟨"x", 2, 4⟩) ] := by
  simp [djQRAMProgram]

/-- **Figure 7 (`fig:dj:silspeq`, `main.tex:723-736`) syntactic `SilSpeqLogic` encoding:**
The `SilSpeq` precondition `SUM[x](f) = y ∧ ((bal = 0 ∧ (y = 0 ∨ y = 4)) ∨ (bal = 1 ∧ y = 2))`
evaluates to `(djSpec 2).pre`. -/
def dj2SilSpeqPreLogic : SilSpeqLogic String String :=
  let sumF : SilSpeqArith String String := SilSpeqArith.sumRange "f" 4
  let c0 := SilSpeqLogic.and (.eq (.var "bal") (.intLit 0))
    (SilSpeqLogic.or (.eq (.var "y") (.intLit 0)) (.eq (.var "y") (.intLit 4)))
  let c1 := SilSpeqLogic.and (.eq (.var "bal") (.intLit 1)) (.eq (.var "y") (.intLit 2))
  .and (.eq sumF (.var "y")) (SilSpeqLogic.or c0 c1)

/-- Semantic agreement between the syntactic `SilSpeqLogic` precondition of Figure 7
(`main.tex:729-731`) and `(djSpec 2).pre`. -/
theorem dj2SilSpeqPreLogic_eval_iff (f : (Fin 2 → Bool) → Bool) (bal : Bool) :
    (∃ y : ℤ, dj2SilSpeqPreLogic.eval
      (fun v => if v = "y" then y else if v = "bal" then (bal.toNat : ℤ) else 0)
      (fun _ k => if h : 0 ≤ k ∧ k.toNat < 4 then
        ((f ((Cslib.BitString.equivFin 2).symm ⟨k.toNat, h.2⟩)).toNat : ℤ) else 0)) ↔
      (djSpec 2).pre (f, bal) := by
  have hsum_y (vEnv : String → ℤ) :
      (SilSpeqArith.sumRange (Var := String) "f" 4).eval vEnv
        (fun _ k => if h : 0 ≤ k ∧ k.toNat < 4 then
          ((f ((Cslib.BitString.equivFin 2).symm ⟨k.toNat, h.2⟩)).toNat : ℤ) else 0) =
      ((∑ x : Fin 2 → Bool, (f x).toNat : ℕ) : ℤ) := by
    rw [SilSpeqArith.eval_sumRange]
    have heq : (∑ k : Fin 4,
        (if h : 0 ≤ (k : ℤ) ∧ (k : ℤ).toNat < 4 then
          ((f ((Cslib.BitString.equivFin 2).symm ⟨(k : ℤ).toNat, h.2⟩)).toNat : ℤ) else 0)) =
        ∑ k : Fin 4, ((f ((Cslib.BitString.equivFin 2).symm k)).toNat : ℤ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    rw [heq, Nat.cast_sum]
    exact Fintype.sum_equiv (Cslib.BitString.equivFin 2).symm _ _ fun _ => rfl
  have hconst_iff : IsConstant f ↔
      (∑ x : Fin 2 → Bool, (f x).toNat) = 0 ∨ (∑ x : Fin 2 → Bool, (f x).toNat) = 4 := by
    simpa using isConstant_iff_sum_toNat 2 f
  have hbal_iff : IsBalanced f ↔ (∑ x : Fin 2 → Bool, (f x).toNat) = 2 := by
    simpa using isBalanced_iff_sum_toNat (n := 2) (by omega) f
  simp only [dj2SilSpeqPreLogic, SilSpeqLogic.eval_and, SilSpeqLogic.eval_eq,
    SilSpeqLogic.eval_or, SilSpeqArith.eval_var, SilSpeqArith.eval_intLit, hsum_y, ↓reduceIte,
    show ("bal" : String) ≠ "y" by decide, djSpec, hconst_iff, hbal_iff]
  constructor
  · rintro ⟨y, hy, ⟨hbal0, hy04⟩ | ⟨hbal1, hy2⟩⟩
    · left
      have hbf : bal = false := by cases bal <;> simp at hbal0 ⊢
      refine ⟨hbf, ?_⟩
      rcases hy04 with rfl | rfl
      · left; exact_mod_cast hy
      · right; exact_mod_cast hy
    · right
      have hbt : bal = true := by cases bal <;> simp at hbal1 ⊢
      refine ⟨hbt, ?_⟩
      rw [hy2] at hy
      exact_mod_cast hy
  · rintro (⟨rfl, h0 | h4⟩ | ⟨rfl, h2⟩)
    · exact ⟨0, by exact_mod_cast h0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨4, by exact_mod_cast h4, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨2, by exact_mod_cast h2, Or.inr ⟨rfl, rfl⟩⟩

/-- **Figure 7 2-qubit corollary (`main.tex:720-742`):**
The 2-qubit Deutsch–Jozsa QRAM program (Example 1) satisfies `fixed_dj[rand]` and its
Equation (2) SMT refutation obligation is UNSAT while `prog ∧ pre` is SAT. -/
theorem dj2QRAMProgram_verified :
    IsUnsat (fun p : (((Fin 2 → Bool) → Bool) × Bool) × QRAMState 2 String =>
        QRAMExec MeasFlag.rand.Satisfies (djQRAMProgram 2 p.1.1) (djInitState 2) p.2 ∧
          (djSpec 2).pre p.1 ∧ ¬ (∃ r, p.2.retVal = some r ∧ (djSpec 2).post p.1 r)) ∧
      IsSat (fun p : (((Fin 2 → Bool) → Bool) × Bool) × QRAMState 2 String =>
        QRAMExec MeasFlag.rand.Satisfies (djQRAMProgram 2 p.1.1) (djInitState 2) p.2 ∧
          (djSpec 2).pre p.1) :=
  (qramVerified_iff_smt (fun inp : ((Fin 2 → Bool) → Bool) × Bool => djQRAMProgram 2 inp.1)
    (fun _ => djInitState 2) (djSpec 2)).mp (djQRAMProgram_verified 2)

/-! ### Section 6.3: Bernstein–Vazirani Algorithm (`main.tex:744-769`, Figure 8) -/

/-- **Section 6.3 exact state recovery (`main.tex:745-749`):**
On any linear oracle `f(x) = s ⬝ᵥ x`, the circuit `djFinalState n f` produces the exact
computational basis state `|s⟩`. -/
theorem bvFinalState_eq_ket (n : ℕ) (s : Fin n → Bool) :
    djFinalState n (fun x => s ⬝ᵥ x) = ket s := by
  ext y
  rw [djFinalState_apply, ket_apply]
  have hsum : (∑ x : Fin n → Bool, signVal (s ⬝ᵥ x) * signVal (x ⬝ᵥ y)) =
      ∑ x : Fin n → Bool, signVal (y ⬝ᵥ x) * signVal (s ⬝ᵥ x) :=
    Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm x y, mul_comm]
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct, Fintype.card_fin]
  split_ifs
  · rw [inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  · simp

/-- Non-vacuity witness for the balanced branch of `djSpec n` (`n ≥ 1`): the linear coordinate
projection `x ↦ e₀ ⬝ᵥ x = x 0` is balanced, satisfies the balanced precondition, and admits a
valid `djQRAMProgram` execution returning a non-zero classical output. -/
theorem djSpec_balanced_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : (Fin n → Bool) → Bool) (s : QRAMState n String),
      IsBalanced f ∧ (djSpec n).pre (f, true) ∧
        QRAMExec (djSpec n).flag.Satisfies (djQRAMProgram n f) (djInitState n) s ∧
        ∃ r, s.retVal = some r ∧ r ≠ 0 := by
  let idx0 : Fin n := ⟨0, hn⟩
  let e0 : Fin n → Bool := fun i => decide (i = idx0)
  let f : (Fin n → Bool) → Bool := fun x => e0 ⬝ᵥ x
  have hbal : IsBalanced f := by
    rw [← sum_signVal_eq_zero_iff]
    have hsum : (∑ x : Fin n → Bool, signVal (f x)) =
        ∑ x : Fin n → Bool, signVal (e0 ⬝ᵥ x) * signVal ((0 : Fin n → Bool) ⬝ᵥ x) := by
      refine Finset.sum_congr rfl fun x _ => by simp [f, Bool.zero_eq_false]
    rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct]
    have hne : e0 ≠ 0 := by
      intro h
      have h0 := congrFun h idx0
      simp [e0] at h0
    simp [hne]
  have hfinal : djFinalState n f = ket e0 := bvFinalState_eq_ket n e0
  have hrand : (djSpec n).flag.Satisfies (djFinalState n f) e0 := by
    change MeasFlag.rand.Satisfies (djFinalState n f) e0
    rw [hfinal, MeasFlag.satisfies_rand_iff, ket_apply]
    simp
  have hpre : (djSpec n).pre (f, true) := Or.inr ⟨rfl, hbal⟩
  refine ⟨f, _, hbal, hpre, (djQRAMProgram_exec_iff f _ _).mpr ⟨e0, hrand, rfl⟩,
    (Cslib.BitString.equivFin n e0 : ℕ), rfl, ?_⟩
  intro hval
  have hvalNat : (Cslib.BitString.equivFin n e0 : ℕ) = 0 := by exact_mod_cast hval
  have h0eq : (Cslib.BitString.equivFin n (0 : Fin n → Bool) : ℕ) = 0 :=
    Cslib.BitString.val_equivFin_false n
  have heq : e0 = 0 := (Cslib.BitString.equivFin n).injective (Fin.ext (by rw [hvalNat, h0eq]))
  have h0 := congrFun heq idx0
  simp [e0] at h0

/-- **Figure 8 (`fig:bv`, `main.tex:754-764`):**
`SilSpeq` specification `fixed_bernvaz[cert]` generalized to `n` qubits:
given `∀ x, f x = s ⬝ᵥ x`, return `s` with certainty (`cert`). -/
def bvSpec (n : ℕ) : SilSpeqSpec (((Fin n → Bool) → Bool) × (Fin n → Bool)) ℤ where
  flag := .cert
  pre := fun inp => ∀ x, inp.1 x = inp.2 ⬝ᵥ x
  post := fun inp r => r = (Cslib.BitString.equivFin n inp.2 : ℕ)

/-- **Section 6.3 verification theorem (`main.tex:744-769`):**
For every `n : ℕ`, the same QRAM program `djQRAMProgram n` used for Deutsch–Jozsa is
non-vacuously verified against `bvSpec n` (`fixed_bernvaz[cert]`). -/
theorem bvQRAMProgram_verified (n : ℕ) :
    QRAMVerified
      (fun inp : ((Fin n → Bool) → Bool) × (Fin n → Bool) => djQRAMProgram n inp.1)
      (fun _ => djInitState n) (bvSpec n) := by
  rw [qramVerified_iff]
  constructor
  · let s₀ : Fin n → Bool := 0
    let f₀ : (Fin n → Bool) → Bool := fun x => s₀ ⬝ᵥ x
    have hcert : (bvSpec n).flag.Satisfies (djFinalState n f₀) s₀ := by
      change MeasFlag.cert.Satisfies (djFinalState n f₀) s₀
      rw [bvFinalState_eq_ket, MeasFlag.satisfies_cert_iff, ket_apply]
      simp
    refine ⟨(f₀, s₀), _, fun _ => rfl, (djQRAMProgram_exec_iff f₀ _ _).mpr ⟨s₀, hcert, rfl⟩⟩
  · intro ⟨f, s⟩ st hpre hexec
    have hf : f = fun x => s ⬝ᵥ x := funext hpre
    subst hf
    obtain ⟨b, hallow, rfl⟩ := (djQRAMProgram_exec_iff (fun x => s ⬝ᵥ x) _ _).mp hexec
    change MeasFlag.cert.Satisfies (djFinalState n (fun x => s ⬝ᵥ x)) b at hallow
    rw [bvFinalState_eq_ket] at hallow
    have hs : MeasFlag.cert.Satisfies (ket s) s := by
      rw [MeasFlag.satisfies_cert_iff, ket_apply]; simp
    have hbs : b = s := MeasFlag.unique_of_satisfies_cert (norm_ket s) hallow hs
    subst hbs
    exact ⟨(Cslib.BitString.equivFin n b : ℕ), rfl, rfl⟩

/-- **Figure 8 2-qubit corollary (`main.tex:751-769`):**
The 2-qubit Bernstein–Vazirani QRAM program satisfies `fixed_bernvaz[cert]` and its
Equation (2) SMT refutation obligation is UNSAT while `prog ∧ pre` is SAT. -/
theorem bv2QRAMProgram_verified :
    IsUnsat (fun p : (((Fin 2 → Bool) → Bool) × (Fin 2 → Bool)) × QRAMState 2 String =>
        QRAMExec MeasFlag.cert.Satisfies (djQRAMProgram 2 p.1.1) (djInitState 2) p.2 ∧
          (bvSpec 2).pre p.1 ∧ ¬ (∃ r, p.2.retVal = some r ∧ (bvSpec 2).post p.1 r)) ∧
      IsSat (fun p : (((Fin 2 → Bool) → Bool) × (Fin 2 → Bool)) × QRAMState 2 String =>
        QRAMExec MeasFlag.cert.Satisfies (djQRAMProgram 2 p.1.1) (djInitState 2) p.2 ∧
          (bvSpec 2).pre p.1) :=
  (qramVerified_iff_smt
    (fun inp : ((Fin 2 → Bool) → Bool) × (Fin 2 → Bool) => djQRAMProgram 2 inp.1)
    (fun _ => djInitState 2) (bvSpec 2)).mp (bvQRAMProgram_verified 2)

/-! ### Concrete `QF_NRA` Encoding of 2-Qubit Bernstein–Vazirani (`main.tex:638, 751-769`) -/

/-- Real-only `QF_NRA` encoding (`main.tex:638` half-variable optimization) of the 2-qubit
Bernstein–Vazirani final amplitudes and `cert` measurement for secret string `s : Fin 2 → Bool`:
variables `0..3` are the 4 real amplitudes `r₀..r₃`, variable `4` is `0` (shared imaginary part),
and variable `5` is `fixed_bernvaz_ret ∈ {0, 1, 2, 3}`. -/
def bv2ProgFormula (s : Fin 2 → Bool) : Formula 6 :=
  let k : ℕ := (Cslib.BitString.equivFin 2 s : ℕ)
  formulaAndList
    [ formulaEq (.var 0) (.const (if k = 0 then 1 else 0)),
      formulaEq (.var 1) (.const (if k = 1 then 1 else 0)),
      formulaEq (.var 2) (.const (if k = 2 then 1 else 0)),
      formulaEq (.var 3) (.const (if k = 3 then 1 else 0)),
      formulaEq (.var 4) (.const 0),
      formulaOrList
        [ .and (formulaEq (.var 5) (.const 0)) (certFormula 0 4),
          .and (formulaEq (.var 5) (.const 1)) (certFormula 1 4),
          .and (formulaEq (.var 5) (.const 2)) (certFormula 2 4),
          .and (formulaEq (.var 5) (.const 3)) (certFormula 3 4) ] ]

/-- `QF_NRA` postcondition `fixed_bernvaz_ret = s` (Figure 8, `main.tex:761-763`). -/
def bv2PostFormula (s : Fin 2 → Bool) : Formula 6 :=
  formulaEq (.var 5) (.const (Cslib.BitString.equivFin 2 s : ℕ))

/-- **End-to-end `QF_NRA` SMT verification of 2-qubit Bernstein–Vazirani
(`main.tex:644, 754-764`):**
For every 2-bit secret `s : Fin 2 → Bool`, `bv2Prog(s) ∧ ⊤ ∧ ¬bv2Post(s)` is UNSAT in `ℝ⁶`
while `bv2Prog(s) ∧ ⊤` is SAT. -/
theorem bv2_qfnra_verified (s : Fin 2 → Bool) :
    ((bv2ProgFormula s).and ((Formula.not .false).and (bv2PostFormula s).not)).solutionSet = ∅ ∧
      ((bv2ProgFormula s).and (.not .false)).solutionSet.Nonempty := by
  rw [formula_verified_nonvacuous_iff]
  set k : ℕ := (Cslib.BitString.equivFin 2 s : ℕ) with hk_def
  have hk_lt : k < 4 := (Cslib.BitString.equivFin 2 s).isLt
  constructor
  · intro x hx
    have hprog : x ∈ (bv2ProgFormula s).solutionSet := hx.1
    simp only [bv2ProgFormula, ← hk_def, mem_solutionSet_formulaAndList, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hprog
    obtain ⟨hr0, hr1, hr2, hr3, hi, hmeas⟩ := hprog
    rw [mem_solutionSet_formulaEq] at hr0 hr1 hr2 hr3 hi
    simp only [Term.eval, Int.cast_zero] at hr0 hr1 hr2 hr3 hi
    simp only [mem_solutionSet_formulaOrList, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, Formula.solutionSet, Set.mem_inter_iff,
      mem_solutionSet_formulaEq, mem_solutionSet_certFormula, Term.eval, Int.cast_zero,
      Int.cast_one, Int.cast_ofNat] at hmeas
    simp only [bv2PostFormula, ← hk_def, mem_solutionSet_formulaEq, Term.eval, Int.cast_natCast]
    rcases hmeas with ⟨hret, hcert⟩ | ⟨hret, hcert⟩ | ⟨hret, hcert⟩ | ⟨hret, hcert⟩
    · rw [hr0, hi] at hcert
      have hk0 : k = 0 := by by_contra hne; simp [hne] at hcert
      rw [hk0]; simpa using hret
    · rw [hr1, hi] at hcert
      have hk1 : k = 1 := by by_contra hne; simp [hne] at hcert
      rw [hk1]; simpa using hret
    · rw [hr2, hi] at hcert
      have hk2 : k = 2 := by by_contra hne; simp [hne] at hcert
      rw [hk2]; simpa using hret
    · rw [hr3, hi] at hcert
      have hk3 : k = 3 := by by_contra hne; simp [hne] at hcert
      rw [hk3]; simpa using hret
  · let w : Fin 6 → ℝ := fun i =>
      if i = 5 then (k : ℝ)
      else if k = i.val then 1 else 0
    refine ⟨w, ?_, by simp [Formula.solutionSet]⟩
    simp only [bv2ProgFormula, ← hk_def, mem_solutionSet_formulaAndList, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_solutionSet_formulaEq]
      simp only [Term.eval, w, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero]
      split_ifs <;> simp
    · rw [mem_solutionSet_formulaEq]
      simp only [Term.eval, w, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_one]
      split_ifs <;> simp
    · rw [mem_solutionSet_formulaEq]
      simp only [Term.eval, w, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_two]
      split_ifs <;> simp
    · rw [mem_solutionSet_formulaEq]
      simp only [Term.eval, w, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      change (if k = 3 then (1 : ℝ) else 0) = ↑(if k = 3 then (1 : ℤ) else 0)
      split_ifs <;> simp
    · rw [mem_solutionSet_formulaEq]
      simp only [Term.eval, w, Fin.isValue, Fin.reduceEq, ↓reduceIte, Int.cast_zero]
      have hk4 : k ≠ 4 := by omega
      change (if k = 4 then (1 : ℝ) else 0) = 0
      simp [hk4]
    · simp only [mem_solutionSet_formulaOrList, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, Formula.solutionSet, Set.mem_inter_iff,
        mem_solutionSet_formulaEq, mem_solutionSet_certFormula, Term.eval, Int.cast_zero,
        Int.cast_one, Int.cast_ofNat]
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with hk | hk | hk | hk
      · left; simp [w, hk]
      · right; left; simp [w, hk]
      · right; right; left; simp [w, hk]
      · right; right; right; simp [w, hk]

/-! ### Section 6.4: Oracle Space Combinatorics (`main.tex:820-822`) -/

/-- **Section 6.4 (`main.tex:822`):**
For `n`-qubit Bernstein–Vazirani, there are exactly `2ⁿ` possible linear oracle functions
`f(x) = s ⬝ᵥ x` (`s ∈ {0,1}ⁿ`). -/
theorem card_bvOracles (n : ℕ) :
    Fintype.card {f : (Fin n → Bool) → Bool // ∃ s : Fin n → Bool, ∀ x, f x = s ⬝ᵥ x} =
      2 ^ n := by
  let φ : (Fin n → Bool) →
      {f : (Fin n → Bool) → Bool // ∃ s : Fin n → Bool, ∀ x, f x = s ⬝ᵥ x} :=
    fun s => ⟨fun x => s ⬝ᵥ x, s, fun _ => rfl⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro s₁ s₂ h
      have hfun : (fun x => s₁ ⬝ᵥ x) = (fun x => s₂ ⬝ᵥ x) := congrArg Subtype.val h
      funext i
      let eᵢ : Fin n → Bool := fun j => decide (j = i)
      have hi := congrFun hfun eᵢ
      have heval (s : Fin n → Bool) : s ⬝ᵥ eᵢ = s i := by
        simp only [dotProduct, eᵢ]
        rw [Finset.sum_eq_single i]
        · simp only [decide_true]; cases s i <;> rfl
        · intro j _ hji
          simp only [decide_eq_false hji]; cases s j <;> rfl
        · intro h
          exact absurd (Finset.mem_univ i) h
      simpa only [heval] using hi
    · rintro ⟨f, s, hs⟩
      exact ⟨s, Subtype.ext (funext fun x => (hs x).symm)⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Section 6.4 (`main.tex:822`):**
For `n`-qubit Deutsch–Jozsa (`n ≥ 1`), there are exactly `C(2ⁿ, 2^{n-1}) + 2` valid oracle
functions (the `C(2ⁿ, 2^{n-1})` balanced functions plus the `2` constant functions). -/
theorem card_djOracles {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {f : (Fin n → Bool) → Bool // IsConstant f ∨ IsBalanced f} =
      Nat.choose (2 ^ n) (2 ^ (n - 1)) + 2 := by
  have hhalf_pos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
  have hhalf_lt : 2 ^ (n - 1) < 2 ^ n := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsConstant f)
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsBalanced f) := by
    rw [Finset.disjoint_filter]
    intro f _ hc hb
    rw [isConstant_iff_sum_toNat] at hc
    rw [isBalanced_iff_sum_toNat hn] at hb
    omega
  have hcard_sub :
      Fintype.card {f : (Fin n → Bool) → Bool // IsConstant f ∨ IsBalanced f} =
        (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsConstant f).card +
          (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsBalanced f).card := by
    rw [Fintype.card_subtype, Finset.filter_or, Finset.card_union_of_disjoint hdisj]
  have hconst_card :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsConstant f).card = 2 := by
    have heq : (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsConstant f) =
        ({fun _ => false, fun _ => true} : Finset ((Fin n → Bool) → Bool)) := by
      refine Finset.ext fun f => ?_
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, IsConstant]
      constructor
      · rintro ⟨c, hc⟩
        cases c
        · exact Or.inl (funext hc)
        · exact Or.inr (funext hc)
      · rintro (rfl | rfl)
        · exact ⟨false, fun _ => rfl⟩
        · exact ⟨true, fun _ => rfl⟩
    rw [heq, Finset.card_pair]
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hbal_card :
      (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsBalanced f).card =
        Nat.choose (2 ^ n) (2 ^ (n - 1)) := by
    let toSet : ((Fin n → Bool) → Bool) → Finset (Fin n → Bool) :=
      fun f => Finset.univ.filter fun x => f x = true
    have hbij : Finset.card (Finset.univ.filter fun f : (Fin n → Bool) → Bool => IsBalanced f) =
        Finset.card (Finset.powersetCard (2 ^ (n - 1)) (Finset.univ : Finset (Fin n → Bool))) := by
      refine Finset.card_bij (fun f _ => toSet f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hbal := (isBalanced_iff_sum_toNat hn f).mp hf.2
        have hsum_card : (toSet f).card = ∑ x : Fin n → Bool, (f x).toNat := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun x _ => by cases f x <;> rfl
        rw [hsum_card, hbal]
      · intro f₁ _ f₂ _ hEq
        funext x
        have hx : x ∈ toSet f₁ ↔ x ∈ toSet f₂ := by rw [hEq]
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        refine ⟨fun x => decide (x ∈ S), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (isBalanced_iff_sum_toNat hn _).mpr ?_⟩
          have hsum_card : (∑ x : Fin n → Bool, (decide (x ∈ S)).toNat) = S.card := by
            have hstep : (∑ x : Fin n → Bool, (decide (x ∈ S)).toNat) =
                ∑ x : Fin n → Bool, if x ∈ S then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
            rw [hstep, ← Finset.card_filter]
            simp
          rw [hsum_card, hS.2]
        · ext x
          simp [toSet]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [hcard_sub, hconst_card, hbal_card, add_comm]

/-- **Section 6.4 comparison (`main.tex:820-822`):**
For every `n ≥ 1`, the Deutsch–Jozsa oracle space strictly outnumbers the Bernstein–Vazirani
oracle space (`2ⁿ < C(2ⁿ, 2^{n-1}) + 2`). -/
theorem card_bvOracles_lt_card_djOracles {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n < Nat.choose (2 ^ n) (2 ^ (n - 1)) + 2 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hmid : Nat.choose (2 ^ n) 1 ≤ Nat.choose (2 ^ n) (2 ^ (n - 1)) := by
    have hdiv : 2 ^ n / 2 = 2 ^ (n - 1) := by
      rw [hpow]
      omega
    rw [← hdiv]
    exact Nat.choose_le_middle 1 (2 ^ n)
  rw [Nat.choose_one_right] at hmid
  omega

end Papers.arxiv_2406_03119
