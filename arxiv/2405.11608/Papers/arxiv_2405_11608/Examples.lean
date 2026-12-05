module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Adriano Mauricio Lusso,
   Edgar Mencia, "Private Delegated Quantum Computing for User-Level and Industry-Level
   Settings", arXiv:2405.11608, https://arxiv.org/abs/2405.11608. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11608.Protocols
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Quantum Algorithm Examples and Non-Vacuity Witnesses (`arXiv:2405.11608`, Section 6)

This module formalizes all three worked quantum algorithm delegations of Section 6 of Alejandro
Mata Ali, Adriano Mauricio Lusso, and Edgar Mencia, *Private Delegated Quantum Computing for
User-Level and Industry-Level Settings* (`arXiv:2405.11608`, `main.tex:361-512`), together with
unconditional non-degenerate joint-hypothesis witnesses for Protocols 2, 3, and 4:

* **Section 6.1 — Grover's algorithm (Figs. 3–4, `main.tex:364-425`)**: `groverOracleCircuit`,
  `groverDiffusionCircuit`, `groverTargetCircuit`, `groverAppliedOracleCircuit`,
  `groverAppliedCircuit`, exact cyclic wire-permutation equivalence
  `groverAppliedOracle_eq_cycPerm_mul_oracle`, permutation symmetry of Grover diffusion
  `groverDiffusion_comm_wirePerm`, and exact single-iteration search probability `1` on
  `{|101⟩, |110⟩}` (`groverTarget_one_iter_prob`, `groverApplied_one_iter_prob`).
* **Section 6.2 — QAOA (Figs. 5–7, `main.tex:427-486`)**: `qaoaTargetCircuit`,
  `qaoaAppliedCircuit`, `qaoaOptimizedCircuit`, exact unitary equivalences
  `qaoaApplied_matrix_eq_target` and `qaoaOptimized_matrix_eq_target`, and an explicit valid
  `M = 2` Protocol 2 schedule (`qaoa_protocol2_witness`).
* **Section 6.3 — QNN (Fig. 8, `main.tex:488-512`)**: `qnnTargetCircuit`, `qnnAppliedCircuit`,
  exact unitary equivalence `qnnApplied_matrix_eq_target`, and an explicit valid `M = 2`
  Protocol 2 schedule (`qnn_protocol2_witness`).
* **Non-degenerate Protocol 3 & 4 witnesses**: `protocol3_nonvacuity_witness` and
  `protocol4_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2405_11608

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.Quantum

/-! ### Auxiliary gate-commutation helpers for Section 6 circuits -/

private theorem placed2_symm_cz {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (placed2 cz huv).matrix = (placed2 cz huv.symm).matrix := by
  apply Subtype.ext
  ext y x
  rw [placedCZ_matrix_apply, placedCZ_matrix_apply, Bool.and_comm]

private theorem placedCZ_mul_self {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (placed2 cz huv).matrix * (placed2 cz huv).matrix = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by
    rw [placedCZ_matrix_apply huv z x, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
    (by simp)]
  rw [placedCZ_matrix_apply, placedCZ_matrix_apply]
  by_cases h : y = x
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    cases y u <;> cases y v <;> simp [signVal]
  · simp [h]

private noncomputable def ccz3 : PlacedGate 3 :=
  placed3 ccz (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)

private theorem placed3_ccz_comm_wirePerm (σ : Equiv.Perm (Fin 3)) :
    wirePerm σ * ccz3.matrix = ccz3.matrix * wirePerm σ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by
    rw [ccz3, placedCCZ_matrix_apply _ _ _ z x, ite_eq_right_of_eq_false _ _ (eq_false hz),
      mul_zero]) (by simp)]
  rw [Finset.sum_eq_single y (fun z _ hz => by
    rw [ccz3, placedCCZ_matrix_apply _ _ _ y z, ite_eq_right_of_eq_false _ _ (eq_false hz.symm),
      zero_mul]) (by simp)]
  rw [wirePerm_apply, ccz3, placedCCZ_matrix_apply, placedCCZ_matrix_apply]
  by_cases h : y = x ∘ σ.symm
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, mul_one]
    have hall : ((x ∘ σ.symm) 0 && (x ∘ σ.symm) 1 && (x ∘ σ.symm) 2) = (x 0 && x 1 && x 2) := by
      have hiff : ∀ f : Fin 3 → Bool, (f 0 && f 1 && f 2) = true ↔ ∀ i : Fin 3, f i = true := by
        intro f
        constructor
        · intro hf i
          simp only [Bool.and_eq_true] at hf
          fin_cases i
          · exact hf.1.1
          · exact hf.1.2
          · exact hf.2
        · intro hf
          simp [hf 0, hf 1, hf 2]
      apply Bool.eq_iff_iff.mpr
      rw [hiff, hiff]
      constructor
      · intro hf i
        have := hf (σ i)
        simpa using this
      · intro hf i
        exact hf (σ.symm i)
    rw [hall]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul, mul_zero]

private theorem placedCNOT_comm_same_ctrl {n : ℕ} {c t₁ t₂ : Fin n}
    (hc1 : c ≠ t₁) (hc2 : c ≠ t₂) (h12 : t₁ ≠ t₂) :
    (placed2 Gate.cnot hc1).matrix * (placed2 Gate.cnot hc2).matrix =
      (placed2 Gate.cnot hc2).matrix * (placed2 Gate.cnot hc1).matrix := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  let z₁ := Function.update x t₂ (xor (x t₂) (x c))
  let z₂ := Function.update x t₁ (xor (x t₁) (x c))
  rw [Finset.sum_eq_single z₁ (fun z _ hz => by
    rw [placedCNOT_matrix_apply hc2 z x, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
    (by simp)]
  rw [Finset.sum_eq_single z₂ (fun z _ hz => by
    rw [placedCNOT_matrix_apply hc1 z x, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
    (by simp)]
  rw [placedCNOT_matrix_apply, placedCNOT_matrix_apply, placedCNOT_matrix_apply,
    placedCNOT_matrix_apply]
  have heq : Function.update z₁ t₁ (xor (z₁ t₁) (z₁ c)) =
      Function.update z₂ t₂ (xor (z₂ t₂) (z₂ c)) := by
    ext j
    by_cases hj1 : j = t₁
    · subst hj1
      simp [z₁, z₂, h12, hc2]
    · by_cases hj2 : j = t₂
      · subst hj2
        simp [z₁, z₂, h12.symm, hc1]
      · simp [z₁, z₂, hj1, hj2]
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
    mul_one, mul_one, heq]

/-! ### Section 6.1: Grover's Algorithm (Figs. 3 & 4, `main.tex:364-425`) -/

/-- Initial 3-qubit uniform superposition layer `H^{⊗ 3}` (`main.tex:372-374`). -/
noncomputable def groverInitCircuit : Circuit 3 :=
  [placed1 Gate.hadamard 0, placed1 Gate.hadamard 1, placed1 Gate.hadamard 2]

/-- Target Grover search oracle `U_ω` marking `|101⟩` and `|110⟩` (Fig. 3, `main.tex:372-374`):
`(X₁ · CCZ · X₁)` followed by `(X₂ · CCZ · X₂)`. -/
noncomputable def groverOracleCircuit : Circuit 3 :=
  [placed1 Gate.not 1, ccz3, placed1 Gate.not 1,
   placed1 Gate.not 2, ccz3, placed1 Gate.not 2]

/-- Grover diffusion operator `U_s = H^{⊗ 3} · X^{⊗ 3} · CCZ · X^{⊗ 3} · H^{⊗ 3}`
(Fig. 3, `main.tex:372-374`). -/
noncomputable def groverDiffusionCircuit : Circuit 3 :=
  [placed1 Gate.hadamard 0, placed1 Gate.hadamard 1, placed1 Gate.hadamard 2,
   placed1 Gate.not 0, placed1 Gate.not 1, placed1 Gate.not 2,
   ccz3,
   placed1 Gate.not 0, placed1 Gate.not 1, placed1 Gate.not 2,
   placed1 Gate.hadamard 0, placed1 Gate.hadamard 1, placed1 Gate.hadamard 2]

/-- One-iteration target Grover circuit `H^{⊗ 3} ; U_ω ; U_s` (Fig. 3, `main.tex:372-374`). -/
noncomputable def groverTargetCircuit : Circuit 3 :=
  groverInitCircuit ++ groverOracleCircuit ++ groverDiffusionCircuit

/-- Applied delegated Grover oracle sequence of Steps 1–12 after `H^{⊗ 3}`
(Fig. 4, `main.tex:387-389, 410-421`):
`X₁ ; CCZ ; X₁ ; X₂ ; SWAP(1, 2) ; CZ(0, 1) ; CZ(1, 2) ; SWAP(0, 1) ; CZ(0, 2) ; CZ(0, 1) ;
CCZ ; X₀`. -/
noncomputable def groverAppliedOracleCircuit : Circuit 3 :=
  [placed1 Gate.not 1,
   ccz3,
   placed1 Gate.not 1,
   placed1 Gate.not 2,
   placed2 swap (by decide : (1 : Fin 3) ≠ 2),
   placed2 cz (by decide : (0 : Fin 3) ≠ 1),
   placed2 cz (by decide : (1 : Fin 3) ≠ 2),
   placed2 swap (by decide : (0 : Fin 3) ≠ 1),
   placed2 cz (by decide : (0 : Fin 3) ≠ 2),
   placed2 cz (by decide : (0 : Fin 3) ≠ 1),
   ccz3,
   placed1 Gate.not 0]

/-- One-iteration applied delegated Grover circuit (Fig. 4, `main.tex:387-400, 410-422`). -/
noncomputable def groverAppliedCircuit : Circuit 3 :=
  groverInitCircuit ++ groverAppliedOracleCircuit ++ groverDiffusionCircuit

/-- The cyclic 3-wire permutation `0 ↦ 1, 1 ↦ 2, 2 ↦ 0` induced by the two client `SWAP`s
`SWAP(1, 2)` then `SWAP(0, 1)` in Fig. 4 (`main.tex:415, 419`). -/
def groverCycPerm : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2

/-- **Grover Fig. 4 applied oracle equivalence (`main.tex:387-389, 410-421`)**:
the delegated oracle of Fig. 4 implements
`wirePerm groverCycPerm * Circuit.matrix groverOracleCircuit` identically (the two trap `CZ` pairs
cancel exactly, and the client tracks `groverCycPerm`). -/
theorem groverAppliedOracle_eq_cycPerm_mul_oracle :
    Circuit.matrix groverAppliedOracleCircuit =
      wirePerm groverCycPerm * Circuit.matrix groverOracleCircuit := by
  have htrap :
      (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
        (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix *
        (placed2 swap (by decide : (0 : Fin 3) ≠ 1)).matrix *
        (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix *
        (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix =
      wirePerm (Equiv.swap (0 : Fin 3) 1) := by
    rw [placedSwap_eq_wirePerm (by decide : (0 : Fin 3) ≠ 1)]
    have hconj12 : wirePerm (Equiv.swap (0 : Fin 3) 1) *
        (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix =
        (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix *
        wirePerm (Equiv.swap (0 : Fin 3) 1) := by
      have hc := wirePerm_conj_placedGate (Equiv.swap (0 : Fin 3) 1)
        (placed2 cz (by decide : (1 : Fin 3) ≠ 2))
      rw [placed2_mapWires_perm] at hc
      have heq : (placed2 cz ((Equiv.swap (0 : Fin 3) 1).injective.ne
          (by decide : (1 : Fin 3) ≠ 2))).matrix =
          (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix := rfl
      rw [heq] at hc
      calc
        wirePerm (Equiv.swap (0 : Fin 3) 1) * (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix
          = (wirePerm (Equiv.swap (0 : Fin 3) 1) *
              (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix *
              (wirePerm (Equiv.swap (0 : Fin 3) 1))⁻¹) * wirePerm (Equiv.swap (0 : Fin 3) 1) := by
            rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix *
            wirePerm (Equiv.swap (0 : Fin 3) 1) := by rw [hc]
    have hconj01 : wirePerm (Equiv.swap (0 : Fin 3) 1) *
        (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix =
        (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
        wirePerm (Equiv.swap (0 : Fin 3) 1) := by
      have hc := wirePerm_conj_placedGate (Equiv.swap (0 : Fin 3) 1)
        (placed2 cz (by decide : (0 : Fin 3) ≠ 1))
      rw [placed2_mapWires_perm] at hc
      have heq : (placed2 cz ((Equiv.swap (0 : Fin 3) 1).injective.ne
          (by decide : (0 : Fin 3) ≠ 1))).matrix =
          (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix :=
        placed2_symm_cz (by decide : (1 : Fin 3) ≠ 0)
      rw [heq] at hc
      calc
        wirePerm (Equiv.swap (0 : Fin 3) 1) * (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix
          = (wirePerm (Equiv.swap (0 : Fin 3) 1) *
              (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
              (wirePerm (Equiv.swap (0 : Fin 3) 1))⁻¹) * wirePerm (Equiv.swap (0 : Fin 3) 1) := by
            rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
            wirePerm (Equiv.swap (0 : Fin 3) 1) := by rw [hc]
    calc
      (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
          (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix *
          wirePerm (Equiv.swap (0 : Fin 3) 1) *
          (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix *
          (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix
        = (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
            ((placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix *
              (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix) *
            (wirePerm (Equiv.swap (0 : Fin 3) 1) *
              (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix) := by
            simp only [mul_assoc]
            rw [← mul_assoc (wirePerm (Equiv.swap (0 : Fin 3) 1))
                (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix, hconj12]
            simp only [mul_assoc]
      _ = ((placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
            (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix) *
            wirePerm (Equiv.swap (0 : Fin 3) 1) := by
            rw [placedCZ_mul_self, mul_one, hconj01, mul_assoc]
      _ = wirePerm (Equiv.swap (0 : Fin 3) 1) := by
            rw [placedCZ_mul_self, one_mul]
  have hX0 : (placed1 Gate.not 0).matrix * wirePerm groverCycPerm =
      wirePerm groverCycPerm * (placed1 Gate.not 2).matrix := by
    have hc := wirePerm_conj_placedGate groverCycPerm (placed1 Gate.not 2)
    rw [placed1_mapWires_perm] at hc
    have h2 : groverCycPerm (2 : Fin 3) = 0 := by decide
    rw [h2] at hc
    calc
      (placed1 Gate.not 0).matrix * wirePerm groverCycPerm
        = (wirePerm groverCycPerm * (placed1 Gate.not 2).matrix * (wirePerm groverCycPerm)⁻¹) *
            wirePerm groverCycPerm := by rw [hc]
      _ = wirePerm groverCycPerm * (placed1 Gate.not 2).matrix := by
          rw [mul_assoc, inv_mul_cancel, mul_one]
  have hccz := (placed3_ccz_comm_wirePerm groverCycPerm).symm
  have hcyc : wirePerm (Equiv.swap (0 : Fin 3) 1) *
      (placed2 swap (by decide : (1 : Fin 3) ≠ 2)).matrix = wirePerm groverCycPerm := by
    rw [placedSwap_eq_wirePerm (by decide : (1 : Fin 3) ≠ 2), ← wirePerm_mul]
    rfl
  simp only [groverAppliedOracleCircuit, groverOracleCircuit, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul]
  calc
    (placed1 Gate.not 0).matrix * ccz3.matrix *
        (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
        (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix *
        (placed2 swap (by decide : (0 : Fin 3) ≠ 1)).matrix *
        (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix *
        (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
        (placed2 swap (by decide : (1 : Fin 3) ≠ 2)).matrix *
        (placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix *
        ccz3.matrix * (placed1 Gate.not 1).matrix
      = (placed1 Gate.not 0).matrix * ccz3.matrix *
          ((placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix *
            (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix *
            (placed2 swap (by decide : (0 : Fin 3) ≠ 1)).matrix *
            (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix *
            (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix) *
          (placed2 swap (by decide : (1 : Fin 3) ≠ 2)).matrix *
          (placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix *
          ccz3.matrix * (placed1 Gate.not 1).matrix := by simp only [mul_assoc]
    _ = (placed1 Gate.not 0).matrix * (ccz3.matrix * wirePerm groverCycPerm) *
          (placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix *
          ccz3.matrix * (placed1 Gate.not 1).matrix := by
          rw [htrap]
          simp only [mul_assoc]
          rw [← mul_assoc (wirePerm (Equiv.swap (0 : Fin 3) 1)), hcyc]
    _ = ((placed1 Gate.not 0).matrix * wirePerm groverCycPerm) * ccz3.matrix *
          (placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix *
          ccz3.matrix * (placed1 Gate.not 1).matrix := by rw [hccz]; simp only [mul_assoc]
    _ = wirePerm groverCycPerm *
          ((placed1 Gate.not 2).matrix * ccz3.matrix *
            (placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix *
            ccz3.matrix * (placed1 Gate.not 1).matrix) := by rw [hX0]; simp only [mul_assoc]

/-- Exact entry formula for `groverOracleCircuit`: diagonal `-1` on `|101⟩` and `|110⟩`, `+1`
elsewhere (`main.tex:365, 372-374`). -/
theorem groverOracle_matrix_apply (y x : Fin 3 → Bool) :
    (Circuit.matrix groverOracleCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then
        (if (x 0 && !x 1 && x 2) || (x 0 && x 1 && !x 2) then -1 else 1)
      else 0 := by
  have hXCCZX : ∀ (k : Fin 3) (u v : Fin 3 → Bool),
      (((placed1 Gate.not k).matrix * ccz3.matrix * (placed1 Gate.not k).matrix :
        unitaryGroup (Fin 3 → Bool) ℂ) :
        Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) u v =
        if u = v then
          (if (Function.update v k (!v k)) 0 && (Function.update v k (!v k)) 1 &&
              (Function.update v k (!v k)) 2 then -1 else 1)
        else 0 := by
    intro k u v
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
    let v' := Function.update v k (!v k)
    rw [Finset.sum_eq_single v' (fun z _ hz => by
      rw [placedNot_matrix_apply k z v, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
      (by simp)]
    rw [Matrix.mul_apply, Finset.sum_eq_single v' (fun z _ hz => by
      rw [ccz3, placedCCZ_matrix_apply _ _ _ z v', ite_eq_right_of_eq_false _ _ (eq_false hz),
        mul_zero]) (by simp)]
    rw [placedNot_matrix_apply, ccz3, placedCCZ_matrix_apply, placedNot_matrix_apply]
    have hinv : Function.update v' k (!v' k) = v := by
      ext i
      by_cases hi : i = k
      · subst hi; simp [v']
      · simp [v', hi]
    rw [hinv, ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      mul_one]
    by_cases huv : u = v
    · subst huv
      simp [v']
    · simp [huv]
  have hsplit : Circuit.matrix groverOracleCircuit =
      ((placed1 Gate.not 2).matrix * ccz3.matrix * (placed1 Gate.not 2).matrix) *
      ((placed1 Gate.not 1).matrix * ccz3.matrix * (placed1 Gate.not 1).matrix) := by
    simp only [groverOracleCircuit, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc]
  rw [hsplit, Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by
    rw [hXCCZX 1 z x, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]) (by simp)]
  rw [hXCCZX 2 y x, hXCCZX 1 x x, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> simp [h0, h1, h2]
  · simp [hyx]

private theorem hadamard3_matrix_apply (y x : Fin 3 → Bool) :
    (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      (signVal (y 0 && x 0) : ℂ) * (signVal (y 1 && x 1) : ℂ) * (signVal (y 2 && x 2) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) := by
  simp only [groverInitCircuit, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc,
    Submonoid.coe_mul, Matrix.mul_apply]
  let z₀ : Fin 3 → Bool := ![y 0, y 1, x 2]
  have hinner : ∀ z : Fin 3 → Bool,
      ∑ w : Fin 3 → Bool,
          ((placed1 Gate.hadamard (1 : Fin 3)).matrix :
            Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z w *
            ((placed1 Gate.hadamard (0 : Fin 3)).matrix :
              Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) w x =
        if z 2 = x 2 then
          (signVal (z 1 && x 1) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((signVal (z 0 && x 0) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        else 0 := by
    intro z
    by_cases hz2 : z 2 = x 2
    · let wz : Fin 3 → Bool := ![z 0, x 1, x 2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hz2), Finset.sum_eq_single wz]
      · rw [placedHadamard_matrix_apply, placedHadamard_matrix_apply]
        have h1 : ∀ j, j ≠ (1 : Fin 3) → z j = wz j := by
          intro j hj; fin_cases j <;> first | exact absurd rfl hj | simp [wz, hz2]
        have h0 : ∀ j, j ≠ (0 : Fin 3) → wz j = x j := by
          intro j hj; fin_cases j <;> first | exact absurd rfl hj | simp [wz]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h0)]
        simp [wz]
      · intro w _ hw
        rw [placedHadamard_matrix_apply, placedHadamard_matrix_apply]
        split_ifs with h1 h0
        · exfalso; apply hw; ext i; fin_cases i
          · exact (h1 0 (by decide)).symm
          · exact h0 1 (by decide)
          · exact h0 2 (by decide)
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      · simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz2)]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [placedHadamard_matrix_apply, placedHadamard_matrix_apply]
      split_ifs with h1 h0
      · exact absurd ((h1 2 (by decide)).trans (h0 2 (by decide))) hz2
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  simp_rw [hinner]
  rw [Finset.sum_eq_single z₀]
  · rw [placedHadamard_matrix_apply]
    have h2 : ∀ j, j ≠ (2 : Fin 3) → y j = z₀ j := by
      intro j hj; fin_cases j <;> first | exact absurd rfl hj | simp [z₀]
    have hz2 : z₀ 2 = x 2 := rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true hz2)]
    simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_pow]
    ring
  · intro z _ hz
    rw [placedHadamard_matrix_apply]
    split_ifs with h2 hz2
    · exfalso; apply hz; ext i; fin_cases i
      · exact (h2 0 (by decide)).symm
      · exact (h2 1 (by decide)).symm
      · exact hz2
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · simp

private theorem hadamard3_mul_self :
    Circuit.matrix groverInitCircuit * Circuit.matrix groverInitCircuit = 1 := by
  have h1 : ∀ i : Fin 3,
      (placed1 Gate.hadamard i).matrix * (placed1 Gate.hadamard i).matrix = 1 := fun i => by
    rw [placed1_mul, Gate.hadamard_mul_self, placed1_one]
  have h01 := placed1_comm_of_ne (by decide : (0 : Fin 3) ≠ 1) Gate.hadamard Gate.hadamard
  have h02 := placed1_comm_of_ne (by decide : (0 : Fin 3) ≠ 2) Gate.hadamard Gate.hadamard
  have h12 := placed1_comm_of_ne (by decide : (1 : Fin 3) ≠ 2) Gate.hadamard Gate.hadamard
  simp only [groverInitCircuit, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  calc
    (placed1 Gate.hadamard 2).matrix * (placed1 Gate.hadamard 1).matrix *
        (placed1 Gate.hadamard 0).matrix *
      ((placed1 Gate.hadamard 2).matrix * (placed1 Gate.hadamard 1).matrix *
        (placed1 Gate.hadamard 0).matrix)
      = (placed1 Gate.hadamard 2).matrix * (placed1 Gate.hadamard 2).matrix *
          ((placed1 Gate.hadamard 1).matrix * (placed1 Gate.hadamard 1).matrix) *
          ((placed1 Gate.hadamard 0).matrix * (placed1 Gate.hadamard 0).matrix) := by
          simp only [mul_assoc]
          rw [← mul_assoc (placed1 Gate.hadamard 0).matrix (placed1 Gate.hadamard 2).matrix, h02]
          simp only [mul_assoc]
          rw [← mul_assoc (placed1 Gate.hadamard 1).matrix (placed1 Gate.hadamard 2).matrix, h12]
          simp only [mul_assoc]
          rw [← mul_assoc (placed1 Gate.hadamard 0).matrix (placed1 Gate.hadamard 1).matrix, h01]
          simp only [mul_assoc]
    _ = 1 := by rw [h1 2, h1 1, h1 0, one_mul, one_mul]

private theorem x3_ccz_x3_apply (y x : Fin 3 → Bool) :
    (((placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix * (placed1 Gate.not 0).matrix *
        ccz3.matrix *
        ((placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix * (placed1 Gate.not 0).matrix) :
      unitaryGroup (Fin 3 → Bool) ℂ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x = 0 then -1 else 1) else 0 := by
  have hX3 : ∀ (u v : Fin 3 → Bool),
      (((placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix * (placed1 Gate.not 0).matrix :
        unitaryGroup (Fin 3 → Bool) ℂ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) u v =
        if u = (fun i => !v i) then 1 else 0 := by
    intro u v
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
    let v0 := Function.update v 0 (!v 0)
    let v1 := Function.update v0 1 (!v0 1)
    rw [Finset.sum_eq_single v0 (fun z _ hz => by
      rw [placedNot_matrix_apply 0 z v, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
      (by simp)]
    rw [Matrix.mul_apply, Finset.sum_eq_single v1 (fun z _ hz => by
      rw [placedNot_matrix_apply 1 z v0, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
      (by simp)]
    rw [placedNot_matrix_apply, placedNot_matrix_apply, placedNot_matrix_apply,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      mul_one, mul_one]
    have heq : Function.update v1 2 (!v1 2) = fun i => !v i := by
      ext i; fin_cases i <;> simp [v1, v0]
    rw [heq]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  let nx : Fin 3 → Bool := fun i => !x i
  rw [Finset.sum_eq_single nx (fun z _ hz => by
    rw [hX3 z x, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]) (by simp)]
  rw [Matrix.mul_apply, Finset.sum_eq_single nx (fun z _ hz => by
    rw [ccz3, placedCCZ_matrix_apply _ _ _ z nx, ite_eq_right_of_eq_false _ _ (eq_false hz),
      mul_zero]) (by simp)]
  rw [hX3 y nx, ccz3, placedCCZ_matrix_apply, hX3 nx x,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have hnn : (fun i => !nx i) = x := by ext i; simp [nx]
  rw [hnn]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
    have hiff : (nx 0 && nx 1 && nx 2) = true ↔ y = 0 := by
      constructor
      · intro h
        simp only [nx, Bool.and_eq_true, Bool.not_eq_true'] at h
        ext i; fin_cases i
        · exact h.1.1
        · exact h.1.2
        · exact h.2
      · rintro rfl; rfl
    by_cases h0 : y = 0
    · subst h0; simp [nx]
    · have hfalse : (nx 0 && nx 1 && nx 2) = false :=
        Bool.eq_false_iff.mpr fun h => h0 (hiff.mp h)
      simp [h0, hfalse]
  · simp [hyx]

/-- Exact entry formula for Grover's 3-qubit diffusion operator `U_s = I - 2 |s⟩⟨s|`:
`(U_s)_{y, x} = δ_{y, x} - 1 / 4` (`main.tex:365, 372-374`). -/
theorem groverDiffusion_matrix_apply (y x : Fin 3 → Bool) :
    (Circuit.matrix groverDiffusionCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      (if y = x then (1 : ℂ) else 0) - (1 / 4 : ℂ) := by
  have hdecomp : Circuit.matrix groverDiffusionCircuit =
      Circuit.matrix groverInitCircuit *
        ((placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix * (placed1 Gate.not 0).matrix *
          ccz3.matrix *
          ((placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix *
            (placed1 Gate.not 0).matrix)) *
      Circuit.matrix groverInitCircuit := by
    simp only [groverDiffusionCircuit, groverInitCircuit, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, mul_assoc]
  rw [hdecomp, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hinner : ∀ z : Fin 3 → Bool,
      ((Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
        (((placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix * (placed1 Gate.not 0).matrix *
          ccz3.matrix *
          ((placed1 Gate.not 2).matrix * (placed1 Gate.not 1).matrix *
            (placed1 Gate.not 0).matrix) : unitaryGroup (Fin 3 → Bool) ℂ) :
          Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) y z =
        (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
          (if z = 0 then -1 else 1) := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single z (fun w _ hw => by
      rw [x3_ccz_x3_apply w z, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero]) (by simp),
      x3_ccz_x3_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  simp_rw [hinner]
  have hsplit : ∀ z : Fin 3 → Bool,
      (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
          (if z = 0 then -1 else 1) *
          (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x =
        (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
            (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x -
          (if z = 0 then
            2 * ((Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y 0 *
              (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) 0 x)
           else 0) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp; ring
    · simp [hz]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hH2 : ∑ z : Fin 3 → Bool,
      (Circuit.matrix groverInitCircuit : Matrix _ _ ℂ) y z *
        (Circuit.matrix groverInitCircuit : Matrix _ _ ℂ) z x =
      if y = x then 1 else 0 := by
    have h := congrFun (congrFun (congrArg Subtype.val hadamard3_mul_self) y) x
    simpa [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply] using h
  have hzero : ∑ z : Fin 3 → Bool,
      (if z = 0 then
        2 * ((Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y 0 *
          (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) 0 x)
       else 0) = (1 / 4 : ℂ) := by
    rw [Finset.sum_eq_single 0 (fun z _ hz => ite_eq_right_of_eq_false _ _ (eq_false hz))
      (by simp), ite_eq_left_of_eq_true _ _ (eq_true rfl), hadamard3_matrix_apply,
      hadamard3_matrix_apply]
    have hz0 : ∀ i : Fin 3, (0 : Fin 3 → Bool) i = false := fun _ => rfl
    simp only [hz0, Bool.and_false, Bool.false_and, signVal, Bool.false_eq_true,
      ↓reduceIte, Complex.ofReal_one, one_mul, ← Complex.ofReal_mul]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) ^ 3 * ((Real.sqrt 2)⁻¹ : ℝ) ^ 3) = (1 / 8 : ℝ) := by
      have h2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc
        ((Real.sqrt 2)⁻¹ : ℝ) ^ 3 * ((Real.sqrt 2)⁻¹ : ℝ) ^ 3
          = (((Real.sqrt 2)⁻¹ : ℝ) ^ 2) ^ 3 := by ring
        _ = (1 / 2 : ℝ) ^ 3 := by rw [h2]
        _ = 1 / 8 := by norm_num
    rw [hsq]
    push_cast
    norm_num
  rw [hH2, hzero]

/-- **Permutation symmetry of Grover's diffusion operator (`main.tex:372-374, 422`)**:
`U_s` commutes with every wire permutation `wirePerm σ`, so the server can apply `U_s` directly
on the client-permuted register in Fig. 4 without unpermuting between iterations. -/
theorem groverDiffusion_comm_wirePerm (σ : Equiv.Perm (Fin 3)) :
    wirePerm σ * Circuit.matrix groverDiffusionCircuit =
      Circuit.matrix groverDiffusionCircuit * wirePerm σ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (y ∘ σ) (fun z _ hz => by
    rw [wirePerm_apply σ y z]
    have hne : y ≠ z ∘ σ.symm := fun h => hz (by ext i; simp [h])
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]) (by simp)]
  rw [Finset.sum_eq_single (x ∘ σ.symm) (fun z _ hz => by
    rw [wirePerm_apply σ z x, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]) (by simp)]
  have hy : y = (y ∘ σ) ∘ σ.symm := by ext i; simp
  rw [wirePerm_apply, wirePerm_apply, ite_eq_left_of_eq_true _ _ (eq_true hy),
    ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, mul_one, groverDiffusion_matrix_apply,
    groverDiffusion_matrix_apply]
  have hiff : (y ∘ σ = x) ↔ (y = x ∘ σ.symm) := by
    constructor
    · intro h; ext i; rw [← h]; simp
    · intro h; ext i; rw [h]; simp
  by_cases h : y = x ∘ σ.symm
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => h (hiff.mp hc))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **Grover Fig. 4 full one-iteration unitary equivalence (`main.tex:387-422`)**:
the applied delegated Grover circuit equals
`wirePerm groverCycPerm * Circuit.matrix groverTargetCircuit`. -/
theorem groverApplied_matrix_eq :
    Circuit.matrix groverAppliedCircuit =
      wirePerm groverCycPerm * Circuit.matrix groverTargetCircuit := by
  simp only [groverAppliedCircuit, groverTargetCircuit, Circuit.matrix_append,
    groverAppliedOracle_eq_cycPerm_mul_oracle, ← mul_assoc]
  rw [← groverDiffusion_comm_wirePerm groverCycPerm]

private theorem groverTarget_run_apply (y : Fin 3 → Bool) :
    (Circuit.run groverTargetCircuit 0).ofLp y =
      if (y 0 && !y 1 && y 2) || (y 0 && y 1 && !y 2) then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [Circuit.run, Circuit.eval_ket_apply, groverTargetCircuit, Circuit.matrix_append,
    Circuit.matrix_append, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hmid : ∀ z : Fin 3 → Bool,
      ((Circuit.matrix groverOracleCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
          (Circuit.matrix groverInitCircuit : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) z 0 =
        (if (z 0 && !z 1 && z 2) || (z 0 && z 1 && !z 2) then (-1 : ℂ) else 1) *
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single z (fun w _ hw => by
      rw [groverOracle_matrix_apply z w, ite_eq_right_of_eq_false _ _ (eq_false hw.symm), zero_mul])
      (by simp), groverOracle_matrix_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      hadamard3_matrix_apply]
    simp [signVal]
  simp_rw [hmid, groverDiffusion_matrix_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ z : Fin 3 → Bool,
      (if y = z then (1 : ℂ) else 0) *
        ((if (z 0 && !z 1 && z 2) || (z 0 && z 1 && !z 2) then (-1 : ℂ) else 1) *
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ)) =
      (if (y 0 && !y 1 && y 2) || (y 0 && y 1 && !y 2) then (-1 : ℂ) else 1) *
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz.symm), zero_mul]) (by simp),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  have hsum4 : ∑ z : Fin 3 → Bool,
      (if (z 0 && !z 1 && z 2) || (z 0 && z 1 && !z 2) then (-1 : ℂ) else 1) = 4 := by
    let eqv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
        invFun := fun z => (z 0, z 1, z 2)
        left_inv := fun ⟨a, b, c⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eqv, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have h2 : ∑ z : Fin 3 → Bool,
      (1 / 4 : ℂ) *
        ((if (z 0 && !z 1 && z 2) || (z 0 && z 1 && !z 2) then (-1 : ℂ) else 1) *
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ)) =
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum4]
    ring
  rw [h1, h2]
  have h2sq : (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hr : (2 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ 3 = (Real.sqrt 2)⁻¹ := by
      have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc
        (2 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ 3
          = 2 * (((Real.sqrt 2)⁻¹ : ℝ) ^ 2) * (Real.sqrt 2)⁻¹ := by ring
        _ = (Real.sqrt 2)⁻¹ := by rw [hsq]; ring
    exact_mod_cast hr
  by_cases hm : ((y 0 && !y 1 && y 2) || (y 0 && y 1 && !y 2)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true hm)]
    calc
      (-1 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ) - ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ)
        = -((2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 : ℝ) : ℂ)) := by ring
      _ = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rw [h2sq]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false hm)]
    ring

/-- **Target Grover single-iteration exact success probability (`main.tex:365, 372-378`)**:
after one iteration of Fig. 3, measuring `groverTargetCircuit` on `|000⟩` yields `|101⟩` with
probability `1/2` and `|110⟩` with probability `1/2` (total success probability `1`). -/
theorem groverTarget_one_iter_prob :
    Circuit.measure groverTargetCircuit 0 ![true, false, true] +
      Circuit.measure groverTargetCircuit 0 ![true, true, false] = 1 := by
  have hhalf : ENNReal.ofReal (‖-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2) = ENNReal.ofReal (1 / 2) := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Circuit.measure_apply, Circuit.measure_apply, groverTarget_run_apply, groverTarget_run_apply]
  let b₁ : Fin 3 → Bool := ![true, false, true]
  let b₂ : Fin 3 → Bool := ![true, true, false]
  have hm1 : ((b₁ 0 && !b₁ 1 && b₁ 2) || (b₁ 0 && b₁ 1 && !b₁ 2)) = true := by decide
  have hm2 : ((b₂ 0 && !b₂ 1 && b₂ 2) || (b₂ 0 && b₂ 1 && !b₂ 2)) = true := by decide
  change ENNReal.ofReal (‖if ((b₁ 0 && !b₁ 1 && b₁ 2) || (b₁ 0 && b₁ 1 && !b₁ 2)) = true then
      -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2) +
    ENNReal.ofReal (‖if ((b₂ 0 && !b₂ 1 && b₂ 2) || (b₂ 0 && b₂ 1 && !b₂ 2)) = true then
      -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2) = 1
  rw [ite_eq_left_of_eq_true _ _ (eq_true hm1), ite_eq_left_of_eq_true _ _ (eq_true hm2), hhalf,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Applied delegated Grover single-iteration exact success probability (`main.tex:382-424`)**:
after one iteration of Fig. 4, the client unpermutes physical outcomes via `groverCycPerm` and
recovers the marked states `|101⟩` and `|110⟩` with exact total probability `1`. -/
theorem groverApplied_one_iter_prob :
    Circuit.measure groverAppliedCircuit 0 (![true, false, true] ∘ groverCycPerm.symm) +
      Circuit.measure groverAppliedCircuit 0 (![true, true, false] ∘ groverCycPerm.symm) = 1 := by
  have hmeas : ∀ y : Fin 3 → Bool,
      Circuit.measure groverAppliedCircuit 0 (y ∘ groverCycPerm.symm) =
        Circuit.measure groverTargetCircuit 0 y := by
    intro y
    rw [Circuit.measure_apply, Circuit.measure_apply, Circuit.run, Circuit.run,
      Circuit.eval_ket_apply, Circuit.eval_ket_apply, groverApplied_matrix_eq, Submonoid.coe_mul,
      Matrix.mul_apply]
    rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [wirePerm_apply]
      have hne : y ∘ groverCycPerm.symm ≠ z ∘ groverCycPerm.symm := fun h => hz (by
        ext i
        have := congrFun h (groverCycPerm i)
        simpa using this.symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]) (by simp)]
    rw [wirePerm_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  rw [hmeas, hmeas]
  exact groverTarget_one_iter_prob

/-! ### Section 6.2: QAOA (Figs. 5, 6, 7, `main.tex:427-486`) -/

/-- Target 3-qubit QAOA layer (Fig. 5, `main.tex:434-436`). -/
noncomputable def qaoaTargetCircuit (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ : ℝ) : Circuit 3 :=
  [placed1 Gate.hadamard 0, placed1 Gate.hadamard 1, placed1 Gate.hadamard 2,
   placed1 (rz θ₁) 0, placed1 (rz θ₂) 1, placed1 (rz θ₃) 2,
   placed2 (rzz θ₄) (by decide : (0 : Fin 3) ≠ 1),
   placed2 (rzz θ₅) (by decide : (0 : Fin 3) ≠ 2),
   placed2 (rzz θ₆) (by decide : (1 : Fin 3) ≠ 2),
   placed1 (rx φ₁) 0, placed1 (rx φ₂) 1, placed1 (rx φ₃) 2]

/-- Delegated QAOA circuit with `RZZ` decompositions (Fig. 6, `main.tex:463-465`). -/
noncomputable def qaoaAppliedCircuit (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ : ℝ) : Circuit 3 :=
  [placed1 Gate.hadamard 0, placed1 Gate.hadamard 1, placed1 Gate.hadamard 2,
   placed1 (rz θ₁) 0, placed1 (rz θ₂) 1, placed1 (rz θ₃) 2,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed1 (rz θ₄) 1,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2),
   placed1 (rz θ₅) 2,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2),
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2),
   placed1 (rz θ₆) 2,
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2),
   placed1 (rx φ₁) 0, placed1 (rx φ₂) 1, placed1 (rx φ₃) 2]

/-- Parallelized/optimized delegated QAOA circuit for a 2-qubit client
(Fig. 7, `main.tex:478-480`). -/
noncomputable def qaoaOptimizedCircuit (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ : ℝ) : Circuit 3 :=
  [placed1 Gate.hadamard 0, placed1 (rz θ₁) 0,
   placed1 Gate.hadamard 1, placed1 (rz θ₂) 1,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed1 Gate.hadamard 2, placed1 (rz θ₃) 2,
   placed1 (rz θ₄) 1,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2),
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed1 (rz θ₅) 2,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2),
   placed1 (rx φ₁) 0,
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2),
   placed1 (rz θ₆) 2,
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2),
   placed1 (rx φ₂) 1, placed1 (rx φ₃) 2]

/-- **QAOA Fig. 6 exact unitary equivalence (`main.tex:458-471`)**:
the decomposed delegated QAOA circuit equals the target QAOA circuit for all real angles. -/
theorem qaoaApplied_matrix_eq_target (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ : ℝ) :
    Circuit.matrix (qaoaAppliedCircuit θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃) =
      Circuit.matrix (qaoaTargetCircuit θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃) := by
  have h4 := placedRZZ_eq_cnot_rz_cnot (by decide : (0 : Fin 3) ≠ 1) θ₄
  have h5 := placedRZZ_eq_cnot_rz_cnot (by decide : (0 : Fin 3) ≠ 2) θ₅
  have h6 := placedRZZ_eq_cnot_rz_cnot (by decide : (1 : Fin 3) ≠ 2) θ₆
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] at h4 h5 h6
  simp only [qaoaAppliedCircuit, qaoaTargetCircuit, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, mul_assoc]
  rw [← mul_assoc (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix
      (placed1 (rz θ₆) 2).matrix,
    ← mul_assoc ((placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
      (placed1 (rz θ₆) 2).matrix) (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix, h6]
  rw [← mul_assoc (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix
      (placed1 (rz θ₅) 2).matrix,
    ← mul_assoc ((placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix *
      (placed1 (rz θ₅) 2).matrix) (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix, h5]
  rw [← mul_assoc (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix
      (placed1 (rz θ₄) 1).matrix,
    ← mul_assoc ((placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
      (placed1 (rz θ₄) 1).matrix) (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix, h4]

/-- **QAOA Fig. 7 parallelized exact unitary equivalence (`main.tex:473-486`)**:
the parallelized 2-qubit-client QAOA circuit equals the target QAOA circuit for all real angles. -/
theorem qaoaOptimized_matrix_eq_target (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ : ℝ) :
    Circuit.matrix (qaoaOptimizedCircuit θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃) =
      Circuit.matrix (qaoaTargetCircuit θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃) := by
  rw [← qaoaApplied_matrix_eq_target]
  have hc_cnot := placedCNOT_comm_same_ctrl (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  have hc_rz4_cnot02 := placed1_comm_placed2 (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (rz θ₄) Gate.cnot
  have hc_h2_cnot01 := placed1_comm_placed2 (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) Gate.hadamard Gate.cnot
  have hc_rz3_cnot01 := placed1_comm_placed2 (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (rz θ₃) Gate.cnot
  have hc_rx1_cnot12 := placed1_comm_placed2 (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (rx φ₁) Gate.cnot
  have hc_rx1_rz6 := placed1_comm_of_ne (by decide : (0 : Fin 3) ≠ 2) (rx φ₁) (rz θ₆)
  have hc_h1_rz1 := placed1_comm_of_ne (by decide : (1 : Fin 3) ≠ 0) Gate.hadamard (rz θ₁)
  have hc_h2_rz1 := placed1_comm_of_ne (by decide : (2 : Fin 3) ≠ 0) Gate.hadamard (rz θ₁)
  have hc_h2_rz2 := placed1_comm_of_ne (by decide : (2 : Fin 3) ≠ 1) Gate.hadamard (rz θ₂)
  simp only [qaoaOptimizedCircuit, qaoaAppliedCircuit, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul]
  -- Move `RX(φ₁) 0` past `CNOT(1,2) · RZ(θ₆) 2 · CNOT(1,2)`
  have htail :
      (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
          (placed1 (rz θ₆) 2).matrix *
          (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
          (placed1 (rx φ₁) 0).matrix =
        (placed1 (rx φ₁) 0).matrix *
          ((placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
            (placed1 (rz θ₆) 2).matrix *
            (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix) := by
    calc
      (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
          (placed1 (rz θ₆) 2).matrix *
          (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
          (placed1 (rx φ₁) 0).matrix
        = (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
            (placed1 (rz θ₆) 2).matrix *
            ((placed1 (rx φ₁) 0).matrix *
              (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix) := by
            rw [mul_assoc, mul_assoc, ← hc_rx1_cnot12]; simp only [mul_assoc]
      _ = (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
            ((placed1 (rx φ₁) 0).matrix * (placed1 (rz θ₆) 2).matrix) *
            (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix := by
            simp only [mul_assoc]; rw [← mul_assoc (placed1 (rz θ₆) 2).matrix, ← hc_rx1_rz6]
            simp only [mul_assoc]
      _ = (placed1 (rx φ₁) 0).matrix *
            ((placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
              (placed1 (rz θ₆) 2).matrix *
              (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix) := by
            simp only [mul_assoc]; rw [← mul_assoc (placed2 Gate.cnot _).matrix, ← hc_rx1_cnot12]
            simp only [mul_assoc]
  -- Reorder middle: `CNOT(0,1) · CNOT(0,2) · RZ(θ₄) 1 = CNOT(0,2) · CNOT(0,1) · RZ(θ₄) 1`
  -- Wait: in optimized order (right-to-left): `CNOT(0,1) * CNOT(0,2) * RZ(θ₄) 1`
  have hmid :
      (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
          (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix *
          (placed1 (rz θ₄) 1).matrix =
        (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix *
          ((placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
            (placed1 (rz θ₄) 1).matrix) := by
    rw [hc_cnot, mul_assoc]
  -- Move `RZ(θ₃) 2 · H 2` right of `CNOT(0,1)` and reorder initial layer
  have hhead :
      (placed1 (rz θ₃) 2).matrix * (placed1 Gate.hadamard 2).matrix *
          (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
          (placed1 (rz θ₂) 1).matrix * (placed1 Gate.hadamard 1).matrix *
          (placed1 (rz θ₁) 0).matrix * (placed1 Gate.hadamard 0).matrix =
        (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
          ((placed1 (rz θ₃) 2).matrix * (placed1 (rz θ₂) 1).matrix * (placed1 (rz θ₁) 0).matrix *
            (placed1 Gate.hadamard 2).matrix * (placed1 Gate.hadamard 1).matrix *
            (placed1 Gate.hadamard 0).matrix) := by
    calc
      (placed1 (rz θ₃) 2).matrix * (placed1 Gate.hadamard 2).matrix *
          (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
          (placed1 (rz θ₂) 1).matrix * (placed1 Gate.hadamard 1).matrix *
          (placed1 (rz θ₁) 0).matrix * (placed1 Gate.hadamard 0).matrix
        = (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
            ((placed1 (rz θ₃) 2).matrix * (placed1 Gate.hadamard 2).matrix *
              (placed1 (rz θ₂) 1).matrix * (placed1 Gate.hadamard 1).matrix *
              (placed1 (rz θ₁) 0).matrix * (placed1 Gate.hadamard 0).matrix) := by
            simp only [mul_assoc]
            rw [← mul_assoc (placed1 Gate.hadamard 2).matrix, hc_h2_cnot01]
            simp only [mul_assoc]
            rw [← mul_assoc (placed1 (rz θ₃) 2).matrix, hc_rz3_cnot01]
            simp only [mul_assoc]
      _ = (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
            ((placed1 (rz θ₃) 2).matrix * (placed1 (rz θ₂) 1).matrix * (placed1 (rz θ₁) 0).matrix *
              (placed1 Gate.hadamard 2).matrix * (placed1 Gate.hadamard 1).matrix *
              (placed1 Gate.hadamard 0).matrix) := by
            congr 1
            simp only [mul_assoc]
            rw [← mul_assoc (placed1 Gate.hadamard 2).matrix (placed1 (rz θ₂) 1).matrix, hc_h2_rz2]
            simp only [mul_assoc]
            rw [← mul_assoc (placed1 Gate.hadamard 1).matrix (placed1 (rz θ₁) 0).matrix, hc_h1_rz1]
            simp only [mul_assoc]
            rw [← mul_assoc (placed1 Gate.hadamard 2).matrix (placed1 (rz θ₁) 0).matrix, hc_h2_rz1]
            simp only [mul_assoc]
  have _ := hc_rz4_cnot02
  calc
    (placed1 (rx φ₃) 2).matrix * (placed1 (rx φ₂) 1).matrix *
        (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
        (placed1 (rz θ₆) 2).matrix *
        (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
        (placed1 (rx φ₁) 0).matrix *
        (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix *
        (placed1 (rz θ₅) 2).matrix *
        (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
        (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix *
        (placed1 (rz θ₄) 1).matrix *
        (placed1 (rz θ₃) 2).matrix * (placed1 Gate.hadamard 2).matrix *
        (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
        (placed1 (rz θ₂) 1).matrix * (placed1 Gate.hadamard 1).matrix *
        (placed1 (rz θ₁) 0).matrix * (placed1 Gate.hadamard 0).matrix
      = (placed1 (rx φ₃) 2).matrix * (placed1 (rx φ₂) 1).matrix *
          ((placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
            (placed1 (rz θ₆) 2).matrix *
            (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix *
            (placed1 (rx φ₁) 0).matrix) *
          (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix *
          (placed1 (rz θ₅) 2).matrix *
          ((placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
            (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 2)).matrix *
            (placed1 (rz θ₄) 1).matrix) *
          ((placed1 (rz θ₃) 2).matrix * (placed1 Gate.hadamard 2).matrix *
            (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix *
            (placed1 (rz θ₂) 1).matrix * (placed1 Gate.hadamard 1).matrix *
            (placed1 (rz θ₁) 0).matrix * (placed1 Gate.hadamard 0).matrix) := by
          simp only [mul_assoc]
    _ = _ := by
          rw [htail, hmid, hhead]
          simp only [mul_assoc]

/-- Explicit valid `M = 2` Protocol 2 schedule implementing `qaoaOptimizedCircuit` with arbitrary
OTP keys (`main.tex:446-455, 473-486`). Every secret angle `θ₁,…,θ₆, φ₁,…,φ₃` is applied locally
on the 2-qubit client and every server gate is a public `CNOT`. -/
noncomputable def qaoaProtocol2Schedule (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ : ℝ)
    (k₁ k₂ k₃ k₄ k₅ k₆ : OTPKey 3) : List (DelegatedStep 3) :=
  [.clientGate (placed1 Gate.hadamard 0),
   .clientGate (placed1 (rz θ₁) 0),
   .clientGate (placed1 Gate.hadamard 1),
   .clientGate (placed1 (rz θ₂) 1),
   .sendToServer ({0, 1} : Finset (Fin 3)) (restrictKey ({0, 1} : Finset (Fin 3)) k₁),
   .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 1)),
   .requestFromServer ({2} : Finset (Fin 3)),
   .clientGate (placed1 Gate.hadamard 2),
   .clientGate (placed1 (rz θ₃) 2),
   .sendToServer ({2} : Finset (Fin 3)) (restrictKey ({2} : Finset (Fin 3)) k₂),
   .requestFromServer ({1} : Finset (Fin 3)),
   .clientGate (placed1 (rz θ₄) 1),
   .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 2)),
   .sendToServer ({1} : Finset (Fin 3)) (restrictKey ({1} : Finset (Fin 3)) k₃),
   .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 1)),
   .requestFromServer ({2} : Finset (Fin 3)),
   .clientGate (placed1 (rz θ₅) 2),
   .sendToServer ({2} : Finset (Fin 3)) (restrictKey ({2} : Finset (Fin 3)) k₄),
   .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 2)),
   .requestFromServer ({0} : Finset (Fin 3)),
   .clientGate (placed1 (rx φ₁) 0),
   .serverGate (.cnot (by decide : (1 : Fin 3) ≠ 2)),
   .sendToServer ({0} : Finset (Fin 3)) (restrictKey ({0} : Finset (Fin 3)) k₅),
   .requestFromServer ({2} : Finset (Fin 3)),
   .clientGate (placed1 (rz θ₆) 2),
   .sendToServer ({2} : Finset (Fin 3)) (restrictKey ({2} : Finset (Fin 3)) k₆),
   .serverGate (.cnot (by decide : (1 : Fin 3) ≠ 2)),
   .requestFromServer ({1, 2} : Finset (Fin 3)),
   .clientGate (placed1 (rx φ₂) 1),
   .clientGate (placed1 (rx φ₃) 2)]

/-- **Non-degenerate Protocol 2 witness via QAOA (`main.tex:444-486`)**:
for arbitrary real angles `θ₁,…,θ₆, φ₁,…,φ₃`, arbitrary OTP keys `k₁,…,k₆`, and any initial
3-qubit state `ρ₀`, `qaoaProtocol2Schedule` satisfies `IsValidSchedule 2` and `IsProtocol2Step`,
its ideal circuit equals `qaoaTargetCircuit`, and decrypting its final state recovers the exact
target QAOA density matrix `U_qaoa * ρ₀ * U_qaoaᴴ`. -/
theorem qaoa_protocol2_witness (θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ : ℝ)
    (k₁ k₂ k₃ k₄ k₅ k₆ : OTPKey 3) (ρ₀ : OneTimePad.Op (Fin 3)) :
    let st₀ := DelegatedState.init ({0, 1} : Finset (Fin 3)) ρ₀
    let sched := qaoaProtocol2Schedule θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃ k₁ k₂ k₃ k₄ k₅ k₆
    let final := runDelegated st₀ sched
    let U_qaoa : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
      (Circuit.matrix (qaoaTargetCircuit θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃) : Matrix _ _ ℂ)
    IsValidSchedule 2 st₀ sched ∧
      (∀ s ∈ sched, IsProtocol2Step s) ∧
      OneTimePad.decrypt final.key final.physRho = U_qaoa * ρ₀ * U_qaoaᴴ := by
  intro st₀ sched final U_qaoa
  have hvalid : IsValidSchedule 2 st₀ sched := by
    simp only [st₀, sched, qaoaProtocol2Schedule, isValidSchedule_cons, isValidSchedule_nil,
      isValidStep_clientGate, isValidStep_sendToServer, isValidStep_requestFromServer,
      isValidStep_serverGate, stepDelegated_clientQubits_clientGate,
      stepDelegated_clientQubits_sendToServer, stepDelegated_clientQubits_requestFromServer,
      stepDelegated_clientQubits_serverGate, DelegatedState.init_clientQubits,
      ServerClifford.wires_cnot, placed1_wires_mem]
    repeat (first | refine ⟨?_, ?_⟩ | exact restrictKey_off _ _ | decide | (intro _; decide))
  have hnoPerm : ∀ s ∈ sched, IsProtocol2Step s := by
    intro s hs
    simp only [sched, qaoaProtocol2Schedule, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp
  have hcorr := protocol2_exec_correct ({0, 1} : Finset (Fin 3)) ρ₀ sched hvalid hnoPerm
  have hideal : Circuit.matrix (idealCircuit sched) =
      Circuit.matrix (qaoaTargetCircuit θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ φ₁ φ₂ φ₃) := by
    rw [← qaoaOptimized_matrix_eq_target]
    have hmap_id : ∀ g : PlacedGate 3, g.mapWires (1 : Equiv.Perm (Fin 3)).toEmbedding = g := by
      intro g; cases g; rfl
    simp [sched, qaoaProtocol2Schedule, qaoaOptimizedCircuit, hmap_id]
  refine ⟨hvalid, hnoPerm, ?_⟩
  dsimp only [final, st₀, U_qaoa]
  dsimp only at hcorr
  rw [hideal] at hcorr
  exact hcorr

/-! ### Section 6.3: Quantum Neural Network (Fig. 8, `main.tex:488-512`) -/

/-- Standard 2-layer 3-qubit QNN circuit (`main.tex:489-512`). -/
noncomputable def qnnTargetCircuit (x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ : ℝ) : Circuit 3 :=
  [placed1 (rx x₁) 0, placed1 (ry ω₁) 0,
   placed1 (rx x₂) 1, placed1 (ry ω₂) 1,
   placed1 (rx x₃) 2, placed1 (ry ω₃) 2,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2),
   placed1 (ry ω₄) 0, placed1 (ry ω₅) 1, placed1 (ry ω₆) 2,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)]

/-- Parallelized delegated 3-qubit QNN circuit for a 2-qubit client
(Fig. 8, Steps 1–5, `main.tex:491-512`). -/
noncomputable def qnnAppliedCircuit (x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ : ℝ) : Circuit 3 :=
  [placed1 (rx x₁) 0, placed1 (ry ω₁) 0,
   placed1 (rx x₂) 1, placed1 (ry ω₂) 1,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed1 (rx x₃) 2, placed1 (ry ω₃) 2,
   placed1 (ry ω₄) 0,
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2),
   placed1 (ry ω₅) 1, placed1 (ry ω₆) 2,
   placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1),
   placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)]

/-- **QNN Fig. 8 exact unitary equivalence (`main.tex:488-512`)**:
the parallelized 2-qubit-client QNN schedule equals the standard 2-layer QNN for all real inputs
`x₁, x₂, x₃` and weights `ω₁,…,ω₆`. -/
theorem qnnApplied_matrix_eq_target (x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ : ℝ) :
    Circuit.matrix (qnnAppliedCircuit x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆) =
      Circuit.matrix (qnnTargetCircuit x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆) := by
  have hc_rx3 := placed1_comm_placed2 (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (rx x₃) Gate.cnot
  have hc_ry3 := placed1_comm_placed2 (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (ry ω₃) Gate.cnot
  have hc_ry4 := placed1_comm_placed2 (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (ry ω₄) Gate.cnot
  simp only [qnnAppliedCircuit, qnnTargetCircuit, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    mul_assoc]
  rw [← mul_assoc (placed2 Gate.cnot (by decide : (1 : Fin 3) ≠ 2)).matrix
      (placed1 (ry ω₄) 0).matrix, ← hc_ry4]
  simp only [mul_assoc]
  rw [← mul_assoc (placed1 (rx x₃) 2).matrix
      (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix, hc_rx3]
  simp only [mul_assoc]
  rw [← mul_assoc (placed1 (ry ω₃) 2).matrix
      (placed2 Gate.cnot (by decide : (0 : Fin 3) ≠ 1)).matrix, hc_ry3]
  simp only [mul_assoc]

/-- Explicit valid `M = 2` Protocol 2 schedule implementing `qnnAppliedCircuit` with arbitrary OTP
keys (`main.tex:491-496`). -/
noncomputable def qnnProtocol2Schedule (x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ : ℝ)
    (k₁ k₂ k₃ k₄ : OTPKey 3) : List (DelegatedStep 3) :=
  [.clientGate (placed1 (rx x₁) 0),
   .clientGate (placed1 (ry ω₁) 0),
   .clientGate (placed1 (rx x₂) 1),
   .clientGate (placed1 (ry ω₂) 1),
   .sendToServer ({0, 1} : Finset (Fin 3)) (restrictKey ({0, 1} : Finset (Fin 3)) k₁),
   .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 1)),
   .requestFromServer ({2} : Finset (Fin 3)),
   .clientGate (placed1 (rx x₃) 2),
   .clientGate (placed1 (ry ω₃) 2),
   .sendToServer ({2} : Finset (Fin 3)) (restrictKey ({2} : Finset (Fin 3)) k₂),
   .requestFromServer ({0} : Finset (Fin 3)),
   .clientGate (placed1 (ry ω₄) 0),
   .serverGate (.cnot (by decide : (1 : Fin 3) ≠ 2)),
   .sendToServer ({0} : Finset (Fin 3)) (restrictKey ({0} : Finset (Fin 3)) k₃),
   .requestFromServer ({1, 2} : Finset (Fin 3)),
   .clientGate (placed1 (ry ω₅) 1),
   .clientGate (placed1 (ry ω₆) 2),
   .sendToServer ({1, 2} : Finset (Fin 3)) (restrictKey ({1, 2} : Finset (Fin 3)) k₄),
   .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 1)),
   .serverGate (.cnot (by decide : (1 : Fin 3) ≠ 2))]

/-- **Non-degenerate Protocol 2 witness via QNN (`main.tex:488-512`)**:
for arbitrary real data `x₁, x₂, x₃`, weights `ω₁,…,ω₆`, OTP keys `k₁,…,k₄`, and initial state `ρ₀`,
`qnnProtocol2Schedule` is a valid `M = 2` Protocol 2 schedule whose decrypted final state equals
the exact 2-layer QNN output `U_qnn * ρ₀ * U_qnnᴴ`. -/
theorem qnn_protocol2_witness (x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ : ℝ)
    (k₁ k₂ k₃ k₄ : OTPKey 3) (ρ₀ : OneTimePad.Op (Fin 3)) :
    let st₀ := DelegatedState.init ({0, 1} : Finset (Fin 3)) ρ₀
    let sched := qnnProtocol2Schedule x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ k₁ k₂ k₃ k₄
    let final := runDelegated st₀ sched
    let U_qnn : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
      (Circuit.matrix (qnnTargetCircuit x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆) : Matrix _ _ ℂ)
    IsValidSchedule 2 st₀ sched ∧
      (∀ s ∈ sched, IsProtocol2Step s) ∧
      OneTimePad.decrypt final.key final.physRho = U_qnn * ρ₀ * U_qnnᴴ := by
  intro st₀ sched final U_qnn
  have hvalid : IsValidSchedule 2 st₀ sched := by
    simp only [st₀, sched, qnnProtocol2Schedule, isValidSchedule_cons, isValidSchedule_nil,
      isValidStep_clientGate, isValidStep_sendToServer, isValidStep_requestFromServer,
      isValidStep_serverGate, stepDelegated_clientQubits_clientGate,
      stepDelegated_clientQubits_sendToServer, stepDelegated_clientQubits_requestFromServer,
      stepDelegated_clientQubits_serverGate, DelegatedState.init_clientQubits,
      ServerClifford.wires_cnot, placed1_wires_mem]
    repeat (first | refine ⟨?_, ?_⟩ | exact restrictKey_off _ _ | decide | (intro _; decide))
  have hnoPerm : ∀ s ∈ sched, IsProtocol2Step s := by
    intro s hs
    simp only [sched, qnnProtocol2Schedule, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hcorr := protocol2_exec_correct ({0, 1} : Finset (Fin 3)) ρ₀ sched hvalid hnoPerm
  have hideal : Circuit.matrix (idealCircuit sched) =
      Circuit.matrix (qnnTargetCircuit x₁ x₂ x₃ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆) := by
    rw [← qnnApplied_matrix_eq_target]
    have hmap_id : ∀ g : PlacedGate 3, g.mapWires (1 : Equiv.Perm (Fin 3)).toEmbedding = g := by
      intro g; cases g; rfl
    simp [sched, qnnProtocol2Schedule, qnnAppliedCircuit, hmap_id]
  refine ⟨hvalid, hnoPerm, ?_⟩
  dsimp only [final, st₀, U_qnn]
  dsimp only at hcorr
  rw [hideal] at hcorr
  exact hcorr

/-! ### Unconditional Non-Degenerate Witnesses for Protocols 3 and 4 -/

/-- **Non-degenerate Protocol 3 witness (`main.tex:249-295`)**:
on `N = 3` qubits with `M = 2` one-qubit client devices, an explicit `IsProtocol3Schedule 2`
combining 1-qubit client rotations, a nontrivial client port `SWAP(0, 1)`, fresh OTP send/receive,
and a server `CNOT` satisfies all Protocol 3 hypotheses, finishes with nontrivial permutation
`Equiv.swap 0 1 ≠ 1`, and decrypting + unpermuting recovers the exact ideal density matrix. -/
theorem protocol3_nonvacuity_witness (θ : ℝ) (k₁ k₂ : OTPKey 3) (ρ₀ : OneTimePad.Op (Fin 3)) :
    let st₀ := DelegatedState.init ({0, 1} : Finset (Fin 3)) ρ₀
    let sched : List (DelegatedStep 3) :=
      [.clientGate (placed1 (rz θ) 0),
       .clientPerm (Equiv.swap (0 : Fin 3) 1),
       .sendToServer ({0, 1} : Finset (Fin 3)) (restrictKey ({0, 1} : Finset (Fin 3)) k₁),
       .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 1)),
       .requestFromServer ({1} : Finset (Fin 3)),
       .clientGate (placed1 (rz θ) 1),
       .sendToServer ({1} : Finset (Fin 3)) (restrictKey ({1} : Finset (Fin 3)) k₂),
       .serverGate (.cnot (by decide : (0 : Fin 3) ≠ 1))]
    let final := runDelegated st₀ sched
    let U_ideal : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
      (Circuit.matrix (idealCircuit sched) : Matrix _ _ ℂ)
    let P_inv : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
      (((wirePerm final.perm)⁻¹ : unitaryGroup (Fin 3 → Bool) ℂ) : Matrix _ _ ℂ)
    IsProtocol3Schedule 2 st₀ sched ∧
      final.perm ≠ 1 ∧
      P_inv * OneTimePad.decrypt final.key final.physRho * P_invᴴ = U_ideal * ρ₀ * U_idealᴴ := by
  intro st₀ sched final U_ideal P_inv
  have hvalid : IsValidSchedule 2 st₀ sched := by
    simp only [st₀, sched, isValidSchedule_cons, isValidSchedule_nil, isValidStep_clientGate,
      isValidStep_clientPerm, isValidStep_sendToServer, isValidStep_requestFromServer,
      isValidStep_serverGate, stepDelegated_clientQubits_clientGate,
      stepDelegated_clientQubits_clientPerm, stepDelegated_clientQubits_sendToServer,
      stepDelegated_clientQubits_requestFromServer, stepDelegated_clientQubits_serverGate,
      DelegatedState.init_clientQubits, ServerClifford.wires_cnot, placed1_wires_mem]
    repeat (first | refine ⟨?_, ?_⟩ | exact restrictKey_off _ _ | decide | (intro _; decide))
  have hp3 : ∀ s ∈ sched, IsProtocol3Step s := by
    intro s hs
    simp only [sched, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hperm : final.perm ≠ 1 := by
    have hval : final.perm = Equiv.swap (0 : Fin 3) 1 := by
      simp [final, st₀, sched]
    rw [hval]
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) (0 : Fin 3)
    simp at h0
  exact ⟨isProtocol3Schedule_mk hvalid hp3, hperm,
    protocol3_exec_correct ({0, 1} : Finset (Fin 3)) ρ₀ sched hvalid⟩

/-- **Non-degenerate Protocol 4 witness (`main.tex:318-336`)**:
on `N = 2` qubits with nontrivial permutation `Equiv.swap 0 1` and angle shares `θ₁, θ₂ : ℝ`,
a 2-server schedule executing `splitRZ` implements `wirePerm (Equiv.swap 0 1) * RZ_0(θ₁ + θ₂)`
while flipping the active server from `false` to `true`, and modular shares over `ZMod 4` satisfy
exact reconstruction and uniform marginals for both servers. -/
theorem protocol4_nonvacuity_witness (θ₁ θ₂ : ℝ) (θ_mod : ZMod 4) :
    let sched : List (TwoServerStep 2) :=
      [.splitRZ (0 : Fin 2) θ₁ θ₂ (Equiv.swap (0 : Fin 2) 1)]
    let final := runTwoServer ⟨false, 1, 1⟩ sched
    final.activeServer = true ∧
      final.perm = Equiv.swap (0 : Fin 2) 1 ∧
      final.physU = wirePerm (Equiv.swap (0 : Fin 2) 1) * (placed1 (rz (θ₁ + θ₂)) 0).matrix ∧
      (protocol4AngleShares 4 θ_mod).map Prod.fst = PMF.uniformOfFintype (ZMod 4) ∧
      (protocol4AngleShares 4 θ_mod).map Prod.snd = PMF.uniformOfFintype (ZMod 4) := by
  intro sched final
  have hcorr := protocol4_exec_correct sched
  have hperm : final.perm = Equiv.swap (0 : Fin 2) 1 := by
    simp [final, sched]
  have hact : final.activeServer = true := by
    simp [final, sched]
  have hideal : Circuit.matrix (twoServerIdealCircuit 1 sched) =
      (placed1 (rz (θ₁ + θ₂)) 0).matrix := by
    simp [sched]
  refine ⟨hact, hperm, ?_, protocol4_angle_privacy_server1 4 θ_mod,
    protocol4_angle_privacy_server2 4 θ_mod⟩
  simpa [final, hperm, hideal] using hcorr

end Papers.arxiv_2405_11608
