module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.Chen3Qubit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Synthesis Upper Bounds: Theorem 1 and Theorem 2 (`main.tex:146-156, 583-918`)

Proves Theorem 1 (`24` `SQiSW` gates for arbitrary 3-qubit gates, plus the strengthened `23`
`SQiSW` + left-diagonal form of `main.tex:905`), Theorem 2 (the exact recursive upper bound
`(139 / 192) * 4^n - 3 * 2^n + 5 / 3` `SQiSW` gates for arbitrary `n`-qubit gates with `n ≥ 3`),
the counterexample refuting the literal bound at `n = 2` (`main.tex:152`), and unconditional
non-degenerate witnesses for the core synthesis predicates.

## Main results

- `theorem_1_three_qubit_23_sqisw_and_diagonal`: Every `U : Gate 3` factors as `D * W` with
  `IsDiagonalGate D` and `SynthesizableBySQiSW 3 23 W`.
- `theorem_1_three_qubit_sqisw_bound`: Every `U : Gate 3` satisfies `SynthesizableBySQiSW 3 24 U`.
- `theorem_2_n_qubit_sqisw_bound`: For every `n ≥ 3` and `U : Gate n`, `U` is synthesizable by at
  most `(139 / 192) * 4^n - 3 * 2^n + 5 / 3` `SQiSW` gates.
- `theorem_2_literal_fails_at_two`: At `n = 2`, the bound evaluates to `5 / 4` and fails for `swap`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

/-! ### Theorem 1: 3-qubit synthesis with `24` (and `23` + diagonal) `SQiSW` gates -/

/-- Strengthened **Theorem 1 (`main.tex:585-713, 905`)**: Every 3-qubit gate `U : Gate 3` factors
as `D * W` where `D : Gate 3` is diagonal (`IsDiagonalGate D`) and `W : Gate 3` is synthesizable by
at most `23` `SQiSW` gates. -/
theorem theorem_1_three_qubit_23_sqisw_and_diagonal (U : Gate 3) :
    ∃ (D W : Gate 3), IsDiagonalGate D ∧ SynthesizableBySQiSW 3 23 W ∧ U = D * W := by
  obtain ⟨V₁, V₂, V₃, V₄, Δ₁, Δ₂, Δ₃, Δ₄, D₅, D₆, α, β,
    hΔ₁, hΔ₂, hΔ₃, hΔ₄, hD₅, hD₆, hU⟩ := lemma_5_three_qubit_eleven_two_qubit_gates U
  dsimp only at hU
  let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
  let V₅ : Gate 2 := D₅ * (swap * multiplexorRy β * swap)
  let V₆ : Gate 2 := (swap * multiplexorRy α * swap) * D₆
  -- Peel right diagonal off `V₁` and absorb into `V₂`.
  obtain ⟨V₁', D₁, hV₁', hD₁, hV₁_eq⟩ := lemma_6_two_sqisw_and_diagonal_right V₁
  -- Peel left diagonal off `V₃` and absorb into `V₄`.
  obtain ⟨D₃, V₃', hD₃, hV₃', hV₃_eq⟩ := lemma_6_two_sqisw_and_diagonal_left V₃
  -- Peel left diagonal off `V₄ * D₃` to expose the global left diagonal `D`.
  obtain ⟨D₄, V₄', hD₄, hV₄', hV₄_eq⟩ := lemma_6_two_sqisw_and_diagonal_left (V₄ * D₃)
  have hcomm_R1 : place w12 D₁ * place w01 Δ₂ = place w01 Δ₂ * place w12 D₁ :=
    isDiagonalGate_commute (isDiagonalGate_place w12 hD₁) (isDiagonalGate_place w01 hΔ₂)
  have hcomm_R2 : place w12 D₁ * place w02 Δ₁ = place w02 Δ₁ * place w12 D₁ :=
    isDiagonalGate_commute (isDiagonalGate_place w12 hD₁) (isDiagonalGate_place w02 hΔ₁)
  have hcomm_L1 : place w01 Δ₃ * place w12 D₃ = place w12 D₃ * place w01 Δ₃ :=
    isDiagonalGate_commute (isDiagonalGate_place w01 hΔ₃) (isDiagonalGate_place w12 hD₃)
  have hcomm_L2 : place w02 Δ₄ * place w12 D₃ = place w12 D₃ * place w02 Δ₄ :=
    isDiagonalGate_commute (isDiagonalGate_place w02 hΔ₄) (isDiagonalGate_place w12 hD₃)
  let W : Gate 3 :=
    place w12 V₄' * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃' *
    place w01 V₅ * place w02 cz * place w01 V₆ *
    place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * place w12 (D₁ * V₂)
  have hfact : U = place w12 D₄ * W := by
    have hL : place w12 V₄ * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃ =
        place w12 D₄ * (place w12 V₄' * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃') := by
      rw [hV₃_eq, map_mul]
      calc
        place w12 V₄ * place w02 Δ₄ * place w01 Δ₃ * (place w12 D₃ * place w12 V₃')
            = place w12 V₄ * place w02 Δ₄ * (place w01 Δ₃ * place w12 D₃) * place w12 V₃' := by
              simp only [mul_assoc]
        _ = place w12 V₄ * (place w02 Δ₄ * place w12 D₃) * place w01 Δ₃ * place w12 V₃' := by
              rw [hcomm_L1]; simp only [mul_assoc]
        _ = (place w12 V₄ * place w12 D₃) * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃' := by
              rw [hcomm_L2]; simp only [mul_assoc]
        _ = place w12 (V₄ * D₃) * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃' := by
              rw [map_mul]
        _ = place w12 D₄ * (place w12 V₄' * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃') := by
              rw [hV₄_eq, map_mul]; simp only [mul_assoc]
    have hR : place w12 V₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂ =
        place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * place w12 (D₁ * V₂) := by
      rw [hV₁_eq, map_mul, map_mul]
      calc
        place w12 V₁' * place w12 D₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂
            = place w12 V₁' * (place w12 D₁ * place w01 Δ₂) * place w02 Δ₁ * place w12 V₂ := by
              simp only [mul_assoc]
        _ = place w12 V₁' * place w01 Δ₂ * (place w12 D₁ * place w02 Δ₁) * place w12 V₂ := by
              rw [hcomm_R1]; simp only [mul_assoc]
        _ = place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * (place w12 D₁ * place w12 V₂) := by
              rw [hcomm_R2]; simp only [mul_assoc]
    calc
      U = (place w12 V₄ * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃) *
            (place w01 V₅ * place w02 cz * place w01 V₆) *
            (place w12 V₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂) := by
          dsimp only [w01, w02, w12, V₅, V₆]; rw [hU]; simp only [mul_assoc]
      _ = place w12 D₄ * (place w12 V₄' * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃') *
            (place w01 V₅ * place w02 cz * place w01 V₆) *
            (place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * place w12 (D₁ * V₂)) := by
          rw [hL, hR]
      _ = place w12 D₄ * W := by dsimp only [W]; simp only [mul_assoc]
  have hW_syn : SynthesizableBySQiSW 3 23 W := by
    have s1 : SynthesizableBySQiSW 3 2 (place w12 V₄') := synthesizableBySQiSW_place w12 hV₄'
    have s2 : SynthesizableBySQiSW 3 2 (place w02 Δ₄) :=
      synthesizableBySQiSW_place w02 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₄)
    have s3 : SynthesizableBySQiSW 3 2 (place w01 Δ₃) :=
      synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₃)
    have s4 : SynthesizableBySQiSW 3 2 (place w12 V₃') := synthesizableBySQiSW_place w12 hV₃'
    have s5 : SynthesizableBySQiSW 3 2 (place w01 V₅) :=
      synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_diag_mul_swap_muxRy hD₅ β)
    have s6 : SynthesizableBySQiSW 3 2 (place w02 cz) :=
      synthesizableBySQiSW_place w02 synthesizableBySQiSW_two_cz
    have s7 : SynthesizableBySQiSW 3 2 (place w01 V₆) :=
      synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_swap_muxRy_mul_diag hD₆ α)
    have s8 : SynthesizableBySQiSW 3 2 (place w12 V₁') := synthesizableBySQiSW_place w12 hV₁'
    have s9 : SynthesizableBySQiSW 3 2 (place w01 Δ₂) :=
      synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₂)
    have s10 : SynthesizableBySQiSW 3 2 (place w02 Δ₁) :=
      synthesizableBySQiSW_place w02 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₁)
    have s11 : SynthesizableBySQiSW 3 3 (place w12 (D₁ * V₂)) :=
      synthesizableBySQiSW_place w12 (lemma_3_at_most_three_sqisw (D₁ * V₂))
    exact synthesizableBySQiSW_mul
      (synthesizableBySQiSW_mul
        (synthesizableBySQiSW_mul
          (synthesizableBySQiSW_mul
            (synthesizableBySQiSW_mul
              (synthesizableBySQiSW_mul
                (synthesizableBySQiSW_mul
                  (synthesizableBySQiSW_mul
                    (synthesizableBySQiSW_mul
                      (synthesizableBySQiSW_mul s1 s2) s3) s4) s5) s6) s7) s8) s9) s10) s11
  exact ⟨place w12 D₄, W, isDiagonalGate_place w12 hD₄, hW_syn, hfact⟩

/-- **Theorem 1 (`main.tex:147-149, 585-713`)**: Any arbitrary 3-qubit unitary gate `U : Gate 3`
can be synthesized by at most `24` `SQiSW` gates. -/
theorem theorem_1_three_qubit_sqisw_bound (U : Gate 3) : SynthesizableBySQiSW 3 24 U := by
  obtain ⟨V₁, V₂, V₃, V₄, Δ₁, Δ₂, Δ₃, Δ₄, D₅, D₆, α, β,
    hΔ₁, hΔ₂, hΔ₃, hΔ₄, hD₅, hD₆, hU⟩ := lemma_5_three_qubit_eleven_two_qubit_gates U
  dsimp only at hU
  let w01 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 1 (by decide)
  let w02 : Fin 2 ↪ Fin 3 := wire2 (0 : Fin 3) 2 (by decide)
  let w12 : Fin 2 ↪ Fin 3 := wire2 (1 : Fin 3) 2 (by decide)
  let V₅ : Gate 2 := D₅ * (swap * multiplexorRy β * swap)
  let V₆ : Gate 2 := (swap * multiplexorRy α * swap) * D₆
  obtain ⟨V₁', D₁, hV₁', hD₁, hV₁_eq⟩ := lemma_6_two_sqisw_and_diagonal_right V₁
  obtain ⟨D₃, V₃', hD₃, hV₃', hV₃_eq⟩ := lemma_6_two_sqisw_and_diagonal_left V₃
  have hcomm_R1 : place w12 D₁ * place w01 Δ₂ = place w01 Δ₂ * place w12 D₁ :=
    isDiagonalGate_commute (isDiagonalGate_place w12 hD₁) (isDiagonalGate_place w01 hΔ₂)
  have hcomm_R2 : place w12 D₁ * place w02 Δ₁ = place w02 Δ₁ * place w12 D₁ :=
    isDiagonalGate_commute (isDiagonalGate_place w12 hD₁) (isDiagonalGate_place w02 hΔ₁)
  have hcomm_L1 : place w01 Δ₃ * place w12 D₃ = place w12 D₃ * place w01 Δ₃ :=
    isDiagonalGate_commute (isDiagonalGate_place w01 hΔ₃) (isDiagonalGate_place w12 hD₃)
  have hcomm_L2 : place w02 Δ₄ * place w12 D₃ = place w12 D₃ * place w02 Δ₄ :=
    isDiagonalGate_commute (isDiagonalGate_place w02 hΔ₄) (isDiagonalGate_place w12 hD₃)
  have hfact : U =
      place w12 (V₄ * D₃) * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃' *
      place w01 V₅ * place w02 cz * place w01 V₆ *
      place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * place w12 (D₁ * V₂) := by
    have hL : place w12 V₄ * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃ =
        place w12 (V₄ * D₃) * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃' := by
      rw [hV₃_eq, map_mul, map_mul]
      calc
        place w12 V₄ * place w02 Δ₄ * place w01 Δ₃ * (place w12 D₃ * place w12 V₃')
            = place w12 V₄ * place w02 Δ₄ * (place w01 Δ₃ * place w12 D₃) * place w12 V₃' := by
              simp only [mul_assoc]
        _ = place w12 V₄ * (place w02 Δ₄ * place w12 D₃) * place w01 Δ₃ * place w12 V₃' := by
              rw [hcomm_L1]; simp only [mul_assoc]
        _ = place w12 V₄ * place w12 D₃ * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃' := by
              rw [hcomm_L2]; simp only [mul_assoc]
    have hR : place w12 V₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂ =
        place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * place w12 (D₁ * V₂) := by
      rw [hV₁_eq, map_mul, map_mul]
      calc
        place w12 V₁' * place w12 D₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂
            = place w12 V₁' * (place w12 D₁ * place w01 Δ₂) * place w02 Δ₁ * place w12 V₂ := by
              simp only [mul_assoc]
        _ = place w12 V₁' * place w01 Δ₂ * (place w12 D₁ * place w02 Δ₁) * place w12 V₂ := by
              rw [hcomm_R1]; simp only [mul_assoc]
        _ = place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * (place w12 D₁ * place w12 V₂) := by
              rw [hcomm_R2]; simp only [mul_assoc]
    calc
      U = (place w12 V₄ * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃) *
            (place w01 V₅ * place w02 cz * place w01 V₆) *
            (place w12 V₁ * place w01 Δ₂ * place w02 Δ₁ * place w12 V₂) := by
          dsimp only [w01, w02, w12, V₅, V₆]; rw [hU]; simp only [mul_assoc]
      _ = place w12 (V₄ * D₃) * place w02 Δ₄ * place w01 Δ₃ * place w12 V₃' *
            place w01 V₅ * place w02 cz * place w01 V₆ *
            place w12 V₁' * place w01 Δ₂ * place w02 Δ₁ * place w12 (D₁ * V₂) := by
          rw [hL, hR]; simp only [mul_assoc]
  rw [hfact]
  have s1 : SynthesizableBySQiSW 3 3 (place w12 (V₄ * D₃)) :=
    synthesizableBySQiSW_place w12 (lemma_3_at_most_three_sqisw (V₄ * D₃))
  have s2 : SynthesizableBySQiSW 3 2 (place w02 Δ₄) :=
    synthesizableBySQiSW_place w02 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₄)
  have s3 : SynthesizableBySQiSW 3 2 (place w01 Δ₃) :=
    synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₃)
  have s4 : SynthesizableBySQiSW 3 2 (place w12 V₃') := synthesizableBySQiSW_place w12 hV₃'
  have s5 : SynthesizableBySQiSW 3 2 (place w01 V₅) :=
    synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_diag_mul_swap_muxRy hD₅ β)
  have s6 : SynthesizableBySQiSW 3 2 (place w02 cz) :=
    synthesizableBySQiSW_place w02 synthesizableBySQiSW_two_cz
  have s7 : SynthesizableBySQiSW 3 2 (place w01 V₆) :=
    synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_swap_muxRy_mul_diag hD₆ α)
  have s8 : SynthesizableBySQiSW 3 2 (place w12 V₁') := synthesizableBySQiSW_place w12 hV₁'
  have s9 : SynthesizableBySQiSW 3 2 (place w01 Δ₂) :=
    synthesizableBySQiSW_place w01 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₂)
  have s10 : SynthesizableBySQiSW 3 2 (place w02 Δ₁) :=
    synthesizableBySQiSW_place w02 (synthesizableBySQiSW_two_of_isDiagonalGate hΔ₁)
  have s11 : SynthesizableBySQiSW 3 3 (place w12 (D₁ * V₂)) :=
    synthesizableBySQiSW_place w12 (lemma_3_at_most_three_sqisw (D₁ * V₂))
  exact synthesizableBySQiSW_mul
    (synthesizableBySQiSW_mul
      (synthesizableBySQiSW_mul
        (synthesizableBySQiSW_mul
          (synthesizableBySQiSW_mul
            (synthesizableBySQiSW_mul
              (synthesizableBySQiSW_mul
                (synthesizableBySQiSW_mul
                  (synthesizableBySQiSW_mul
                    (synthesizableBySQiSW_mul s1 s2) s3) s4) s5) s6) s7) s8) s9) s10) s11

/-! ### Theorem 2: Recursive `n`-qubit synthesis bound (`n ≥ 3`) (`main.tex:151-155, 852-916`) -/

/-- Exact natural-number upper bound with a left diagonal gate for `n = k + 3` qubits:
`d(3) = 23`, `d(n + 1) = 4 * d(n) + 3 * 2^(n + 1) - 2`. -/
@[nolint defsWithUnderscore]
def sqiswDiagBound : ℕ → ℕ
  | 0 => 23
  | k + 1 => 4 * sqiswDiagBound k + 3 * 2 ^ (k + 4) - 2

@[simp] theorem sqiswDiagBound_zero : sqiswDiagBound 0 = 23 := by rfl

theorem sqiswDiagBound_succ (k : ℕ) :
    sqiswDiagBound (k + 1) = 4 * sqiswDiagBound k + 3 * 2 ^ (k + 4) - 2 := by rfl

/-- Exact natural-number `SQiSW` gate upper bound for `n = k + 3` qubits (`e(n) = d(n) + 1`). -/
@[nolint defsWithUnderscore]
def sqiswExactBound (k : ℕ) : ℕ := sqiswDiagBound k + 1

theorem sqiswExactBound_eq (k : ℕ) : sqiswExactBound k = sqiswDiagBound k + 1 := by rfl

private lemma sqiswDiagBound_closed_form (k : ℕ) :
    (sqiswDiagBound k : ℝ) =
      (139 / 192 : ℝ) * (4 : ℝ) ^ (k + 3) - 3 * (2 : ℝ) ^ (k + 3) + 2 / 3 := by
  induction k with
  | zero =>
    dsimp only [sqiswDiagBound]
    norm_num
  | succ m ih =>
    have hge : 2 ≤ 4 * sqiswDiagBound m + 3 * 2 ^ (m + 4) := by
      have : 1 ≤ 2 ^ (m + 4) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hstep : (sqiswDiagBound (m + 1) : ℝ) =
        4 * (sqiswDiagBound m : ℝ) + 3 * (2 : ℝ) ^ (m + 4) - 2 := by
      change ((4 * sqiswDiagBound m + 3 * 2 ^ (m + 4) - 2 : ℕ) : ℝ) = _
      rw [Nat.cast_sub hge]
      push_cast
      ring
    rw [hstep, ih]
    have h4 : (4 : ℝ) ^ (m + 1 + 3) = 4 * (4 : ℝ) ^ (m + 3) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
    have h2a : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by
      rw [show m + 4 = (m + 3) + 1 by omega, pow_succ']
    rw [h4, h2a]
    ring

private lemma sqisw_n_qubit_induction (k : ℕ) :
    (∀ U : Gate (k + 3), ∃ (D W : Gate (k + 3)),
      IsDiagonalGate D ∧ SynthesizableBySQiSW (k + 3) (sqiswDiagBound k) W ∧ U = D * W) ∧
    (∀ U : Gate (k + 3), SynthesizableBySQiSW (k + 3) (sqiswExactBound k) U) := by
  induction k with
  | zero =>
    exact ⟨theorem_1_three_qubit_23_sqisw_and_diagonal, theorem_1_three_qubit_sqisw_bound⟩
  | succ m ih =>
    rcases ih with ⟨ihD, ihE⟩
    let n : ℕ := m + 3
    have hstep_decomp (U : Gate (n + 1)) :
        ∃ (G₄' : Gate n) (R_tail : Gate (n + 1)),
          SynthesizableBySQiSW (n + 1) (3 * sqiswDiagBound m + 3 * 2 ^ (n + 1) - 2) R_tail ∧
          U = place Fin.castSuccEmb G₄' * R_tail := by
      obtain ⟨L₀, L₁, R₀, R₁, θ, hcsd⟩ := lemma_7_cosine_sine_decomposition U
      obtain ⟨W_Ry, hWRy_syn, hRy_eq⟩ := lemma_1_multiplexorRy_sqisw_peel (s := n) (by omega) θ
      let cz0 : Gate (n + 1) :=
        place (wire2 (⟨0, by omega⟩ : Fin n).castSucc (Fin.last n) (by simp [Fin.ext_iff])) cz
      have hcz0_mul_self : cz0 * cz0 = 1 := by
        dsimp only [cz0]
        rw [← map_mul]
        have hcz2 : cz * cz = 1 := by
          apply gate2EquivUnitaryFin4.injective; apply Subtype.ext
          rw [map_mul, Submonoid.coe_mul, map_one, Submonoid.coe_one, gate2EquivUnitaryFin4_cz]
          ext i j; fin_cases i <;> fin_cases j <;> simp [czMatrix_apply, Matrix.mul_apply]
        rw [hcz2, map_one]
      have hRy_eq' : multiplexorRy θ = cz0 * W_Ry := by
        rw [hRy_eq]
        dsimp only [cz0]
        congr 2
      have hWRy_eq : W_Ry = cz0 * multiplexorRy θ := by
        calc
          W_Ry = 1 * W_Ry := (one_mul W_Ry).symm
          _ = (cz0 * cz0) * W_Ry := by rw [hcz0_mul_self]
          _ = cz0 * (cz0 * W_Ry) := mul_assoc _ _ _
          _ = cz0 * multiplexorRy θ := by rw [← hRy_eq']
      have hcz0_ctrl : cz0 = lastCtrlMultiplexor 1 (place (wire1 ⟨0, by omega⟩) gateZ) :=
        place_cz_last_eq_lastCtrlMultiplexor (m := n) ⟨0, by omega⟩
      have hL_absorb : lastCtrlMultiplexor L₀ L₁ * cz0 =
          lastCtrlMultiplexor L₀ (L₁ * place (wire1 ⟨0, by omega⟩) gateZ) := by
        rw [hcz0_ctrl, lastCtrlMultiplexor_mul, mul_one]
      obtain ⟨G₄, G₃, φ₂, hL_demux⟩ :=
        lemma_8_demultiplexing L₀ (L₁ * place (wire1 ⟨0, by omega⟩) gateZ)
      obtain ⟨G₂, G₁, φ₁, hR_demux⟩ := lemma_8_demultiplexing R₀ R₁
      -- Peel left diagonals through `multiplexorRz φ₁`, `W_Ry`, and `multiplexorRz φ₂`.
      obtain ⟨D₁, W₁, hD₁, hW₁, hG₁⟩ := ihD G₁
      obtain ⟨D₂, W₂, hD₂, hW₂, hG₂⟩ := ihD (G₂ * D₁)
      obtain ⟨D₃, W₃, hD₃, hW₃, hG₃⟩ := ihD (G₃ * D₂)
      have hcomm1 : place Fin.castSuccEmb D₁ * multiplexorRz φ₁ =
          multiplexorRz φ₁ * place Fin.castSuccEmb D₁ := by
        rw [multiplexorRz_eq]; exact place_castSuccEmb_diag_comm_multiplexor hD₁ _
      have hcomm2 : place Fin.castSuccEmb D₂ * W_Ry = W_Ry * place Fin.castSuccEmb D₂ := by
        rw [hWRy_eq]
        have hcd : place Fin.castSuccEmb D₂ * cz0 = cz0 * place Fin.castSuccEmb D₂ :=
          isDiagonalGate_commute (isDiagonalGate_place Fin.castSuccEmb hD₂)
            (isDiagonalGate_place _ isDiagonalGate_cz)
        have hcm : place Fin.castSuccEmb D₂ * multiplexorRy θ =
            multiplexorRy θ * place Fin.castSuccEmb D₂ := by
          rw [multiplexorRy_eq]; exact place_castSuccEmb_diag_comm_multiplexor hD₂ _
        calc
          place Fin.castSuccEmb D₂ * (cz0 * multiplexorRy θ)
              = (place Fin.castSuccEmb D₂ * cz0) * multiplexorRy θ := (mul_assoc _ _ _).symm
          _ = cz0 * (place Fin.castSuccEmb D₂ * multiplexorRy θ) := by rw [hcd, mul_assoc]
          _ = cz0 * multiplexorRy θ * place Fin.castSuccEmb D₂ := by rw [hcm, mul_assoc]
      have hcomm3 : place Fin.castSuccEmb D₃ * multiplexorRz φ₂ =
          multiplexorRz φ₂ * place Fin.castSuccEmb D₃ := by
        rw [multiplexorRz_eq]; exact place_castSuccEmb_diag_comm_multiplexor hD₃ _
      let R_tail : Gate (n + 1) :=
        multiplexorRz φ₂ * place Fin.castSuccEmb W₃ * W_Ry *
        place Fin.castSuccEmb W₂ * multiplexorRz φ₁ * place Fin.castSuccEmb W₁
      have hU_eq : U = place Fin.castSuccEmb (G₄ * D₃) * R_tail := by
        calc
          U = (lastCtrlMultiplexor L₀ L₁ * cz0) * W_Ry * lastCtrlMultiplexor R₀ R₁ := by
                rw [hcsd, hRy_eq']; simp only [mul_assoc]
          _ = (place Fin.castSuccEmb G₄ * multiplexorRz φ₂ * place Fin.castSuccEmb G₃) * W_Ry *
                (place Fin.castSuccEmb G₂ * multiplexorRz φ₁ * place Fin.castSuccEmb G₁) := by
                rw [hL_absorb, hL_demux, hR_demux]
          _ = place Fin.castSuccEmb G₄ * multiplexorRz φ₂ * place Fin.castSuccEmb G₃ * W_Ry *
                place Fin.castSuccEmb G₂ * (multiplexorRz φ₁ * place Fin.castSuccEmb D₁) *
                place Fin.castSuccEmb W₁ := by
                rw [hG₁, map_mul]; simp only [mul_assoc]
          _ = place Fin.castSuccEmb G₄ * multiplexorRz φ₂ * place Fin.castSuccEmb G₃ * W_Ry *
                (place Fin.castSuccEmb G₂ * place Fin.castSuccEmb D₁) * multiplexorRz φ₁ *
                place Fin.castSuccEmb W₁ := by
                rw [← hcomm1]; simp only [mul_assoc]
          _ = place Fin.castSuccEmb G₄ * multiplexorRz φ₂ * place Fin.castSuccEmb G₃ *
                (W_Ry * place Fin.castSuccEmb D₂) * place Fin.castSuccEmb W₂ *
                multiplexorRz φ₁ * place Fin.castSuccEmb W₁ := by
                rw [← map_mul, hG₂, map_mul]; simp only [mul_assoc]
          _ = place Fin.castSuccEmb G₄ * multiplexorRz φ₂ *
                (place Fin.castSuccEmb G₃ * place Fin.castSuccEmb D₂) * W_Ry *
                place Fin.castSuccEmb W₂ * multiplexorRz φ₁ * place Fin.castSuccEmb W₁ := by
                rw [← hcomm2]; simp only [mul_assoc]
          _ = place Fin.castSuccEmb G₄ * (multiplexorRz φ₂ * place Fin.castSuccEmb D₃) *
                place Fin.castSuccEmb W₃ * W_Ry * place Fin.castSuccEmb W₂ *
                multiplexorRz φ₁ * place Fin.castSuccEmb W₁ := by
                rw [← map_mul, hG₃, map_mul]; simp only [mul_assoc]
          _ = place Fin.castSuccEmb (G₄ * D₃) * R_tail := by
                rw [← hcomm3]; dsimp only [R_tail]; rw [map_mul]; simp only [mul_assoc]
      have hR_syn : SynthesizableBySQiSW (n + 1)
          (3 * sqiswDiagBound m + 3 * 2 ^ (n + 1) - 2) R_tail := by
        have sφ₂ : SynthesizableBySQiSW (n + 1) (2 ^ (n + 1)) (multiplexorRz φ₂) :=
          lemma_1_multiplexorRz_sqisw_bound φ₂
        have sW₃ : SynthesizableBySQiSW (n + 1) (sqiswDiagBound m) (place Fin.castSuccEmb W₃) :=
          synthesizableBySQiSW_place Fin.castSuccEmb hW₃
        have sW₂ : SynthesizableBySQiSW (n + 1) (sqiswDiagBound m) (place Fin.castSuccEmb W₂) :=
          synthesizableBySQiSW_place Fin.castSuccEmb hW₂
        have sφ₁ : SynthesizableBySQiSW (n + 1) (2 ^ (n + 1)) (multiplexorRz φ₁) :=
          lemma_1_multiplexorRz_sqisw_bound φ₁
        have sW₁ : SynthesizableBySQiSW (n + 1) (sqiswDiagBound m) (place Fin.castSuccEmb W₁) :=
          synthesizableBySQiSW_place Fin.castSuccEmb hW₁
        have htot := synthesizableBySQiSW_mul
          (synthesizableBySQiSW_mul
            (synthesizableBySQiSW_mul
              (synthesizableBySQiSW_mul
                (synthesizableBySQiSW_mul sφ₂ sW₃) hWRy_syn) sW₂) sφ₁) sW₁
        have hpow : 2 ≤ 2 ^ (n + 1) := by
          have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ']; omega
        have hcnt : 2 ^ (n + 1) + sqiswDiagBound m + (2 ^ (n + 1) - 2) +
            sqiswDiagBound m + 2 ^ (n + 1) + sqiswDiagBound m =
            3 * sqiswDiagBound m + 3 * 2 ^ (n + 1) - 2 := by omega
        rwa [hcnt] at htot
      exact ⟨G₄ * D₃, R_tail, hR_syn, hU_eq⟩
    constructor
    · intro U
      obtain ⟨G₄', R_tail, hR_syn, hU_eq⟩ := hstep_decomp U
      obtain ⟨D₄, W₄, hD₄, hW₄, hG₄'⟩ := ihD G₄'
      refine ⟨place Fin.castSuccEmb D₄, place Fin.castSuccEmb W₄ * R_tail,
        isDiagonalGate_place Fin.castSuccEmb hD₄, ?_, ?_⟩
      · have hmul :=
          synthesizableBySQiSW_mul (synthesizableBySQiSW_place Fin.castSuccEmb hW₄) hR_syn
        have hpow : 2 ≤ 2 ^ (n + 1) := by
          have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ']; omega
        have hcnt : sqiswDiagBound m + (3 * sqiswDiagBound m + 3 * 2 ^ (n + 1) - 2) =
            sqiswDiagBound (m + 1) := by
          change sqiswDiagBound m + (3 * sqiswDiagBound m + 3 * 2 ^ (m + 4) - 2) =
            4 * sqiswDiagBound m + 3 * 2 ^ (m + 4) - 2
          omega
        rwa [hcnt] at hmul
      · rw [hU_eq, hG₄', map_mul, mul_assoc]
    · intro U
      obtain ⟨G₄', R_tail, hR_syn, hU_eq⟩ := hstep_decomp U
      have hG₄'_syn := ihE G₄'
      have hmul := synthesizableBySQiSW_mul
        (synthesizableBySQiSW_place Fin.castSuccEmb hG₄'_syn) hR_syn
      have hpow : 2 ≤ 2 ^ (n + 1) := by
        have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ']; omega
      have hcnt : sqiswExactBound m + (3 * sqiswDiagBound m + 3 * 2 ^ (n + 1) - 2) =
          sqiswExactBound (m + 1) := by
        change (sqiswDiagBound m + 1) + (3 * sqiswDiagBound m + 3 * 2 ^ (m + 4) - 2) =
          (4 * sqiswDiagBound m + 3 * 2 ^ (m + 4) - 2) + 1
        omega
      rw [hU_eq]
      rwa [hcnt] at hmul

/-- **Theorem 2 (`main.tex:151-155, 852-916`, exact repaired statement for `n ≥ 3`)**: For every
`n ≥ 3`, every `n`-qubit unitary gate `U : Gate n` can be synthesized by at most
`(139 / 192) * 4^n - 3 * 2^n + 5 / 3` `SQiSW` gates (an exact natural number for `n ≥ 3`). -/
theorem theorem_2_n_qubit_sqisw_bound {n : ℕ} (hn : 3 ≤ n) (U : Gate n) :
    ∃ k : ℕ, (k : ℝ) = (139 / 192 : ℝ) * (4 : ℝ) ^ n - 3 * (2 : ℝ) ^ n + 5 / 3 ∧
      SynthesizableBySQiSW n k U := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨sqiswExactBound m, ?_, (sqisw_n_qubit_induction m).2 U⟩
  dsimp only [sqiswExactBound]
  push_cast
  rw [sqiswDiagBound_closed_form m]
  ring

/-! ### Counterexample refuting the literal Theorem 2 formula at `n = 2` (`main.tex:152`) -/

/-- **Counterexample to the literal unguarded Theorem 2 bound at `n = 2` (`main.tex:152`)**:
At `n = 2`, `(139 / 192) * 4^2 - 3 * 2^2 + 5 / 3 = 5 / 4 < 3`, whereas `swap : Gate 2` requires
`3` `SQiSW` gates (`not_synthesizableBySQiSW_two_swap`), so no `k ≤ 5 / 4` suffices. -/
theorem theorem_2_literal_fails_at_two :
    (139 / 192 : ℝ) * (4 : ℝ) ^ 2 - 3 * (2 : ℝ) ^ 2 + 5 / 3 = 5 / 4 ∧
    ∀ k : ℕ, (k : ℝ) ≤ (139 / 192 : ℝ) * (4 : ℝ) ^ 2 - 3 * (2 : ℝ) ^ 2 + 5 / 3 →
      ¬ SynthesizableBySQiSW 2 k swap := by
  have hval : (139 / 192 : ℝ) * (4 : ℝ) ^ 2 - 3 * (2 : ℝ) ^ 2 + 5 / 3 = 5 / 4 := by norm_num
  refine ⟨hval, fun k hk => ?_⟩
  rw [hval] at hk
  have hk2 : k ≤ 2 := by
    have hkR : (k : ℝ) < 2 := by linarith
    exact le_of_lt (by exact_mod_cast hkR)
  intro hsyn
  exact not_synthesizableBySQiSW_two_swap (synthesizableBySQiSW_mono hk2 hsyn)

/-! ### Non-degenerate witnesses for synthesis predicates and Weyl-chamber invariants -/

/-- Non-degenerate witness: `sqisw` is `1`-`SQiSW` synthesizable, `cz` is diagonal and
`2`-`SQiSW` synthesizable, and `swap` lies in `WeylChamber` outside `WeylChamberTwoSQiSW`. -/
theorem synthesis_non_vacuity_witnesses :
    SynthesizableByExactSQiSW 2 1 sqisw ∧
    IsDiagonalGate cz ∧
    SynthesizableBySQiSW 2 2 cz ∧
    (Real.pi / 4, Real.pi / 4, Real.pi / 4) ∈ WeylChamber ∧
    (Real.pi / 4, Real.pi / 4, Real.pi / 4) ∉ WeylChamberTwoSQiSW ∧
    LocallyEquiv cz Gate.cnot ∧
    WeylEquiv (Real.pi / 4, 0, 0) (Real.pi / 4, 0, 0) := by
  refine ⟨?_, isDiagonalGate_cz, synthesizableBySQiSW_two_cz, ?_, ?_, ?_, ?_⟩
  · rw [synthesizableByExactSQiSW_iff]
    refine ⟨[⟨2, sqisw, wire2 (0 : Fin 2) 1 (by decide)⟩], ?_, ?_, ?_⟩
    · rw [isSingleOrSQiSW_iff]; intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact Or.inr ⟨rfl, rfl⟩
    · simp
    · simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix]
      apply Subtype.ext; ext y x
      rw [place_apply]
      have htriv : ∀ j : Fin 2, (¬∃ i : Fin 2, wire2 (0 : Fin 2) 1 (by decide) i = j) →
          y j = x j := by
        intro j hj; fin_cases j
        · exact absurd ⟨0, by simp⟩ hj
        · exact absurd ⟨1, by simp⟩ hj
      rw [ite_eq_left_iff.mpr fun h => absurd htriv h]
      have h1 : y ∘ wire2 (0 : Fin 2) 1 (by decide) = y := by
        funext i; fin_cases i <;> simp
      have h2 : x ∘ wire2 (0 : Fin 2) 1 (by decide) = x := by
        funext i; fin_cases i <;> simp
      rw [h1, h2]
  · rw [mem_weylChamber_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨by linarith, le_rfl, ?_, fun _ => by linarith⟩
    rw [abs_of_nonneg (by linarith)]
  · rw [mem_weylChamberTwoSQiSW_iff]
    intro h
    have hpi : 0 < Real.pi := Real.pi_pos
    have habs : |Real.pi / 4| = Real.pi / 4 := abs_of_nonneg (by linarith)
    linarith [h.2]
  · rw [locallyEquiv_iff]
    exact ⟨1, Gate.hadamard, 1, Gate.hadamard, cz_eq_hadamard_cnot_hadamard⟩
  · rw [weylEquiv_iff]
    exact Relation.EqvGen.refl _

end Papers.arxiv_2412_14828
