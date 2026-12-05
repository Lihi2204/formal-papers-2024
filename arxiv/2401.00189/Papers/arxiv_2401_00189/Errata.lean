module

/- Source paper attribution (adapted work): R. Deb and A. K. Das, "On the solution set of
semi-infinite tensor complementarity problem", arXiv:2401.00189 (2023-12-30),
https://arxiv.org/abs/2401.00189. Copyright © 2023 R. Deb, A. K. Das.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (CC BY 4.0
Section 5 Disclaimer of Warranties). Adapted work: AI-generated Lean 4 formalization modified from
the original preprint. No endorsement by the authors or arXiv is implied. -/

public import Papers.arxiv_2401_00189.ErrorBounds
public import Papers.arxiv_2401_00189.Example

/-!
# Statement and Proof-Step Discrepancy Witnesses for Semi-Infinite TCP

Explicit counterexamples witnessing statement discrepancies and proof-step discrepancies in
Section 3 of Deb and Das (`arXiv:2401.00189`), formalized on standard mathlib and complementarity
carriers satisfying all standing assumptions (`Ω.Nonempty`, `IsCompact Ω`, `ContinuousOn`,
`2 ≤ m`, `IsPTensor`, `IsR0Tensor`):

1. **Theorem 3.2 reversed inclusion, inequalities (3.2)–(3.3), and line 336 proof step**:
   `Papers.arxiv_2401_00189.erratum_thm3_2_inclusion_false` shows
   `S* ⊆ SOL(q_max, A_max) ∩ SOL(q_min, A_min)` fails on Example 3.1 (`exampleOmega`,
   `exampleTensor`, `exampleQ1`); `Papers.arxiv_2401_00189.erratum_thm3_2_ineq_false` exhibits a
   continuous `T_{2, 2}` family on `[0, 1]` with `x = ![1, 1] ≥ 0` strictly violating both
   envelope inequalities (3.2) and (3.3); and `erratum_thm3_2_proof_step_false`
   refutes the full solution-set equalities `SOL(q_min, A_min) = SOL(q(ω'ᵢ), A(ω'ᵢ))` and
   `SOL(q_max, A_max) = SOL(q(ω̄ᵢ), A(ω̄ᵢ))` asserted on line 336 when the attaining parameter
   depends on the coordinate `i`.
2. **Example 3.1 intermediate pointwise solution formulas (Cases 1 and 2)**:
   `erratum_ex3_1_pointwise_formula_false` verifies that at `ω = 0 ∈ exampleOmega`,
   the Case 1 intermediate formula `![2 * (1 - 0) / (1 - 2 * 0 ^ 3), 1]` (`![2, 1]`) does not
   belong to `Complementarity.tcpSolutionSet (exampleTensor 0) (exampleQ1 0)`; and
   `Papers.arxiv_2401_00189.erratum_ex3_1_case2_pointwise_formula_false` witnesses the sign error,
   empty real root locus at `ω = 9 / 10`, and omitted solution `![1, 0]` at `ω = 1` in Case 2.
3. **Theorem 3.4 residual omission and strict positivity `0 < ε`**:
   `sitcpLiteralOrderTwoResidual` defines the literal order-2 residual omitting
   `+ q ω`; `Papers.arxiv_2401_00189.erratum_thm3_4_missing_q_false` refutes the `ε`-error bound for
   that residual under all standing assumptions, and
   `erratum_thm3_4_strict_eps_false` shows that even with the repaired residual
   `sitcpZzhResidual`, the strict requirement `0 < ε` bounded by `diam (SOL(q ω₀, A ω₀))` fails
   when the fiber solution set is a singleton.
4. **Theorem 3.6 proof-step normalization for `m ≥ 3`**:
   `erratum_thm3_6_proof_normalization_false` proves that for any `3 ≤ m` and any
   unbounded sequence `x : ℕ → EuclideanSpace ℝ (Fin 1)`, the rescaled sequence
   `(‖x n‖ ^ (m - 1))⁻¹ • x n` converges to `0` and therefore admits no subsequence converging
   to a unit vector `x₀`.

## Main declarations

- `Papers.arxiv_2401_00189.erratum_thm3_2_inclusion_false`
- `Papers.arxiv_2401_00189.erratum_thm3_2_ineq_false`
- `Papers.arxiv_2401_00189.erratum_thm3_2_proof_step_false`
- `Papers.arxiv_2401_00189.erratum_ex3_1_pointwise_formula_false`
- `Papers.arxiv_2401_00189.erratum_ex3_1_case2_pointwise_formula_false`
- `Papers.arxiv_2401_00189.sitcpLiteralOrderTwoResidual`
- `Papers.arxiv_2401_00189.erratum_thm3_4_missing_q_false`
- `Papers.arxiv_2401_00189.erratum_thm3_4_strict_eps_false`
- `Papers.arxiv_2401_00189.erratum_thm3_6_proof_normalization_false`

## Source correspondence

Anchored to `Semi-infinite_TCP.tex`, Section 3:
- Theorem 3.2 (`\label{relation with max and min}`, eqs. (3.2)–(3.3), line 336):
  `erratum_thm3_2_inclusion_false`, `erratum_thm3_2_ineq_false`, `erratum_thm3_2_proof_step_false`.
- Example 3.1 (`\begin{examp}`, Cases 1 and 2):
  `erratum_ex3_1_pointwise_formula_false`, `erratum_ex3_1_case2_pointwise_formula_false`.
- Theorem 3.4 (global `ε`-error bound): `sitcpLiteralOrderTwoResidual`,
  `erratum_thm3_4_missing_q_false`, `erratum_thm3_4_strict_eps_false`.
- Theorem 3.6 (`only if` proof normalization): `erratum_thm3_6_proof_normalization_false`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2401_00189

/-! ### Theorem 3.2: Reversed inclusion, inequalities (3.2)–(3.3), and line 336 proof step -/

section Theorem32Errata

/-- On the compact interval family `exampleOmega = Set.Icc 0 1` with `exampleTensor` and
`exampleQ1`, the reverse envelope inclusion `S* ⊆ SOL(q_max, A_max) ∩ SOL(q_min, A_min)` fails,
as witnessed by `![0, 1]`. -/
theorem erratum_thm3_2_inclusion_false :
    ¬ (sitcpSolutionSet exampleQ1 exampleTensor exampleOmega ⊆
      Complementarity.tcpSolutionSet (supTensor exampleTensor exampleOmega)
          (supVec exampleQ1 exampleOmega) ∩
        Complementarity.tcpSolutionSet (infTensor exampleTensor exampleOmega)
          (infVec exampleQ1 exampleOmega)) :=
  fun hsub ↦ exampleQ1_strict_inclusion.2.2 (hsub exampleQ1_strict_inclusion.2.1)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- On `exampleOmega = Set.Icc 0 1` with the continuous order-2 tensor family
`A ω = diag(1 - ω, ω)`, `q ω = ![ω, 1 - ω]`, and `x = ![1, 1] ≥ 0`, both reversed envelope
inequalities fail strictly at coordinate `0`:
`sup_ω (A ω x + q ω)₀ = 1 < 2 = (A_max x + q_max)₀` and
`(A_min x + q_min)₀ = 0 < 1 = inf_ω (A ω x + q ω)₀`. -/
theorem erratum_thm3_2_ineq_false :
    (let A : ℝ → (Fin 2 → Fin 2) → ℝ :=
      fun ω ↦ Complementarity.tensorOfMatrix (Matrix.diagonal ![1 - ω, ω])
    let q : ℝ → Fin 2 → ℝ := fun ω ↦ ![ω, 1 - ω]
    ContinuousOn A exampleOmega ∧ ContinuousOn q exampleOmega ∧
    (∀ i : Fin 2, 0 ≤ (![(1 : ℝ), 1] : Fin 2 → ℝ) i) ∧
    sSup ((fun ω ↦ (Complementarity.tensorMulVec (A ω) ![1, 1] + q ω) 0) '' exampleOmega) <
      (Complementarity.tensorMulVec (supTensor A exampleOmega) ![1, 1] +
        supVec q exampleOmega) 0 ∧
    (Complementarity.tensorMulVec (infTensor A exampleOmega) ![1, 1] +
        infVec q exampleOmega) 0 <
      sInf ((fun ω ↦ (Complementarity.tensorMulVec (A ω) ![1, 1] + q ω) 0) '' exampleOmega)) := by
  intro A q
  have hcontA : ContinuousOn A exampleOmega := by
    refine continuousOn_pi.mpr fun α ↦ ?_
    simp only [A, Complementarity.tensorOfMatrix_apply]
    rcases fin2_cases (α 0) with h0 | h0 <;> rcases fin2_cases (α 1) with h1 | h1 <;>
      rw [h0, h1]
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; fun_prop
    · simp only [Matrix.diagonal_apply_ne _ Fin.zero_ne_one]; fun_prop
    · simp only [Matrix.diagonal_apply_ne _ Fin.zero_ne_one.symm]; fun_prop
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one]; fun_prop
  have hcontQ : ContinuousOn q exampleOmega := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · simp only [q, Matrix.cons_val_zero]; fun_prop
    · simp only [q, Matrix.cons_val_one]; fun_prop
  have hx_nn : ∀ i : Fin 2, 0 ≤ (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hval : ∀ ω : ℝ, (Complementarity.tensorMulVec (A ω) ![1, 1] + q ω) 0 = 1 := fun ω ↦ by
    simp only [A, q, Pi.add_apply, Complementarity.tensorMulVec_tensorOfMatrix,
      Matrix.mulVec_diagonal, Matrix.cons_val_zero, mul_one]
    ring
  have himg :
      (fun ω ↦ (Complementarity.tensorMulVec (A ω) ![1, 1] + q ω) 0) '' exampleOmega = {1} := by
    simp_rw [hval]
    exact nonempty_exampleOmega.image_const 1
  have hsupA :
      supTensor A exampleOmega = Complementarity.tensorOfMatrix (Matrix.diagonal ![1, 1]) := by
    funext α
    rw [supTensor_apply, exampleOmega_def]
    simp only [A, Complementarity.tensorOfMatrix_apply]
    rcases fin2_cases (α 0) with h0 | h0 <;> rcases fin2_cases (α 1) with h1 | h1 <;>
      simp [h0, h1]
  have hinfA :
      infTensor A exampleOmega = Complementarity.tensorOfMatrix (Matrix.diagonal ![0, 0]) := by
    funext α
    rw [infTensor_apply, exampleOmega_def]
    simp only [A, Complementarity.tensorOfMatrix_apply]
    rcases fin2_cases (α 0) with h0 | h0 <;> rcases fin2_cases (α 1) with h1 | h1 <;>
      simp [h0, h1]
  have hsupQ0 : supVec q exampleOmega 0 = 1 := by
    rw [supVec_apply, exampleOmega_def]
    simp [q]
  have hinfQ0 : infVec q exampleOmega 0 = 0 := by
    rw [infVec_apply, exampleOmega_def]
    simp [q]
  refine ⟨hcontA, hcontQ, hx_nn, ?_, ?_⟩
  · rw [himg, csSup_singleton, Pi.add_apply, hsupA, Complementarity.tensorMulVec_tensorOfMatrix,
      Matrix.mulVec_diagonal, hsupQ0]
    norm_num
  · rw [himg, csInf_singleton, Pi.add_apply, hinfA, Complementarity.tensorMulVec_tensorOfMatrix,
      Matrix.mulVec_diagonal, hinfQ0]
    norm_num

private lemma sSup_image_pair {f : ℝ → ℝ} :
    sSup (f '' {(0 : ℝ), 1}) = max (f 0) (f 1) := by
  have himg : f '' {(0 : ℝ), 1} = {f 0, f 1} := Set.image_pair f 0 1
  rw [himg]
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_) (max_le ?_ ?_)
  · rintro y (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact le_csSup ⟨max (f 0) (f 1), by rintro y (rfl | rfl) <;> simp⟩ (Or.inl rfl)
  · exact le_csSup ⟨max (f 0) (f 1), by rintro y (rfl | rfl) <;> simp⟩ (Or.inr rfl)

private lemma sInf_image_pair {f : ℝ → ℝ} :
    sInf (f '' {(0 : ℝ), 1}) = min (f 0) (f 1) := by
  have himg : f '' {(0 : ℝ), 1} = {f 0, f 1} := Set.image_pair f 0 1
  rw [himg]
  refine le_antisymm (le_min ?_ ?_) (le_csInf (Set.insert_nonempty _ _) ?_)
  · exact csInf_le ⟨min (f 0) (f 1), by rintro y (rfl | rfl) <;> simp⟩ (Or.inl rfl)
  · exact csInf_le ⟨min (f 0) (f 1), by rintro y (rfl | rfl) <;> simp⟩ (Or.inr rfl)
  · rintro y (rfl | rfl)
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- On `Ω = {0, 1}` with `A ω = diag(1 + ω, 2 - ω)` and `q ω = ![-1 + ω, -ω]`, row-wise common
attainment holds for both `infTensor` (`ω' = 0` at row `0`, `1` at row `1`) and `supTensor`
(`ωb = 1` at row `0`, `0` at row `1`), yet `![1, 1] ∈ SOL(q_min, A_min)` and
`![0, 0] ∈ SOL(q_max, A_max)` belong to neither `SOL(q 0, A 0)` nor `SOL(q 1, A 1)`. -/
theorem erratum_thm3_2_proof_step_false :
    (let Ω : Set ℝ := {0, 1}
    let A : ℝ → (Fin 2 → Fin 2) → ℝ :=
      fun ω ↦ Complementarity.tensorOfMatrix (Matrix.diagonal ![1 + ω, 2 - ω])
    let q : ℝ → Fin 2 → ℝ := fun ω ↦ ![-1 + ω, -ω]
    Ω.Nonempty ∧ IsCompact Ω ∧ ContinuousOn A Ω ∧ ContinuousOn q Ω ∧
    (∀ i : Fin 2, ∃ ω' ∈ Ω,
      Complementarity.rowSubtensor (infTensor A Ω) i = Complementarity.rowSubtensor (A ω') i ∧
        infVec q Ω i = q ω' i) ∧
    (∀ i : Fin 2, ∃ ωb ∈ Ω,
      Complementarity.rowSubtensor (supTensor A Ω) i = Complementarity.rowSubtensor (A ωb) i ∧
        supVec q Ω i = q ωb i) ∧
    (![(1 : ℝ), 1] ∈ Complementarity.tcpSolutionSet (infTensor A Ω) (infVec q Ω) ∧
      ∀ ω ∈ Ω, ![(1 : ℝ), 1] ∉ Complementarity.tcpSolutionSet (A ω) (q ω)) ∧
    (![(0 : ℝ), 0] ∈ Complementarity.tcpSolutionSet (supTensor A Ω) (supVec q Ω) ∧
      ∀ ω ∈ Ω, ![(0 : ℝ), 0] ∉ Complementarity.tcpSolutionSet (A ω) (q ω))) := by
  intro Ω A q
  have hne : Ω.Nonempty := ⟨0, Or.inl rfl⟩
  have hcomp : IsCompact Ω := isCompact_singleton.insert 0
  have hcontA : ContinuousOn A Ω := by
    refine continuousOn_pi.mpr fun α ↦ ?_
    simp only [A, Complementarity.tensorOfMatrix_apply]
    rcases fin2_cases (α 0) with h0 | h0 <;> rcases fin2_cases (α 1) with h1 | h1 <;>
      rw [h0, h1]
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; fun_prop
    · simp only [Matrix.diagonal_apply_ne _ Fin.zero_ne_one]; fun_prop
    · simp only [Matrix.diagonal_apply_ne _ Fin.zero_ne_one.symm]; fun_prop
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one]; fun_prop
  have hcontQ : ContinuousOn q Ω := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    rcases fin2_cases i with rfl | rfl
    · simp only [q, Matrix.cons_val_zero]; fun_prop
    · simp only [q, Matrix.cons_val_one]; fun_prop
  have hinfA :
      infTensor A Ω = Complementarity.tensorOfMatrix (Matrix.diagonal ![1, 1]) := by
    funext α
    rw [infTensor_apply]
    have himg := sInf_image_pair (f := fun ω ↦ A ω α)
    rw [himg]
    simp only [A, Complementarity.tensorOfMatrix_apply]
    (rcases fin2_cases (α 0) with h0 | h0 <;> rcases fin2_cases (α 1) with h1 | h1 <;>
      simp [h0, h1]); norm_num
  have hsupA :
      supTensor A Ω = Complementarity.tensorOfMatrix (Matrix.diagonal ![2, 2]) := by
    funext α
    rw [supTensor_apply]
    have himg := sSup_image_pair (f := fun ω ↦ A ω α)
    rw [himg]
    simp only [A, Complementarity.tensorOfMatrix_apply]
    (rcases fin2_cases (α 0) with h0 | h0 <;> rcases fin2_cases (α 1) with h1 | h1 <;>
      simp [h0, h1]); norm_num
  have hinfQ : infVec q Ω = ![-1, -1] := by
    ext i
    rw [infVec_apply]
    have himg := sInf_image_pair (f := fun ω ↦ q ω i)
    rw [himg]
    rcases fin2_cases i with rfl | rfl <;> simp [q]
  have hsupQ : supVec q Ω = ![0, 0] := by
    ext i
    rw [supVec_apply]
    have himg := sSup_image_pair (f := fun ω ↦ q ω i)
    rw [himg]
    rcases fin2_cases i with rfl | rfl <;> simp [q]
  have hmin : ∀ i : Fin 2, ∃ ω' ∈ Ω,
      Complementarity.rowSubtensor (infTensor A Ω) i = Complementarity.rowSubtensor (A ω') i ∧
        infVec q Ω i = q ω' i := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · refine ⟨0, Or.inl rfl, funext fun β ↦ ?_, by simp [hinfQ, q]⟩
      rw [Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2),
        Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2), hinfA]
      rcases fin2_cases (β 0) with h0 | h0 <;> simp [A, h0]
    · refine ⟨1, Or.inr rfl, funext fun β ↦ ?_, by simp [hinfQ, q]⟩
      rw [Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2),
        Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2), hinfA]
      (rcases fin2_cases (β 0) with h0 | h0 <;> simp [A, h0]); norm_num
  have hmax : ∀ i : Fin 2, ∃ ωb ∈ Ω,
      Complementarity.rowSubtensor (supTensor A Ω) i = Complementarity.rowSubtensor (A ωb) i ∧
        supVec q Ω i = q ωb i := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · refine ⟨1, Or.inr rfl, funext fun β ↦ ?_, by simp [hsupQ, q]⟩
      rw [Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2),
        Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2), hsupA]
      (rcases fin2_cases (β 0) with h0 | h0 <;> simp [A, h0]); norm_num
    · refine ⟨0, Or.inl rfl, funext fun β ↦ ?_, by simp [hsupQ, q]⟩
      rw [Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2),
        Complementarity.rowSubtensor_apply (by decide : 1 ≤ 2), hsupA]
      rcases fin2_cases (β 0) with h0 | h0 <;> simp [A, h0]
  refine ⟨hne, hcomp, hcontA, hcontQ, hmin, hmax, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff, hinfA, hinfQ]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      rcases fin2_cases i with rfl | rfl <;>
      simp [Complementarity.tensorMulVec_tensorOfMatrix, Matrix.mulVec_diagonal]
  · rintro ω (rfl | rfl) hmem
    · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff] at hmem
      have hc := hmem.2.2 1
      simp only [A, q, Pi.add_apply, Complementarity.tensorMulVec_tensorOfMatrix,
        Matrix.mulVec_diagonal, Matrix.cons_val_one] at hc
      norm_num at hc
    · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff] at hmem
      have hc := hmem.2.2 0
      simp only [A, q, Pi.add_apply, Complementarity.tensorMulVec_tensorOfMatrix,
        Matrix.mulVec_diagonal, Matrix.cons_val_zero, mul_one] at hc
      norm_num at hc
  · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff, hsupA, hsupQ]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      rcases fin2_cases i with rfl | rfl <;>
      simp [Complementarity.tensorMulVec_tensorOfMatrix, Matrix.mulVec_diagonal]
  · rintro ω (rfl | rfl) hmem
    · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff] at hmem
      have hfeas := hmem.2.1 0
      simp only [A, q, Pi.add_apply, Complementarity.tensorMulVec_tensorOfMatrix,
        Matrix.mulVec_diagonal, Matrix.cons_val_zero, mul_zero] at hfeas
      norm_num at hfeas
    · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff] at hmem
      have hfeas := hmem.2.1 1
      simp only [A, q, Pi.add_apply, Complementarity.tensorMulVec_tensorOfMatrix,
        Matrix.mulVec_diagonal, Matrix.cons_val_one] at hfeas
      norm_num at hfeas

end Theorem32Errata

/-! ### Example 3.1: Intermediate pointwise solution formula discrepancies -/

section Example31Errata

/-- At `ω = 0 ∈ exampleOmega`, the Case 1 vector `![2 * (1 - 0) / (1 - 2 * 0 ^ 3), 1]`
(`![2, 1]`) does not belong to `Complementarity.tcpSolutionSet (exampleTensor 0) (exampleQ1 0)`. -/
theorem erratum_ex3_1_pointwise_formula_false :
    (0 : ℝ) ∈ exampleOmega ∧
      ![(2 * (1 - (0 : ℝ)) / (1 - 2 * (0 : ℝ) ^ 3)), 1] ∉
        Complementarity.tcpSolutionSet (exampleTensor 0) (exampleQ1 0) := by
  refine ⟨zero_mem_exampleOmega, fun hmem ↦ ?_⟩
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff] at hmem
  have hcomp0 := hmem.2.2 0
  simp only [Pi.add_apply, tensorMulVec_exampleTensor_eq, exampleQ1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hcomp0
  norm_num at hcomp0

/-- Three explicit properties of `exampleTensor`, `exampleQ2`, and `exampleOmega`:
1. at `ω₁ = 1 / 2`, the positive root `α₁ = (4 + 2 * Real.sqrt 13) / 3` of
   `ω₁²(1 - 2ω₁³)x₁² - 2ω₁(1 - ω₁)x₁ - (1 - ω₁²) = 0` fails to make `![α₁, 1 / ω₁]` a solution
   of `TCP(exampleTensor (1 / 2), exampleQ2 (1 / 2))`;
2. at `ω₂ = 9 / 10`, the sign-flipped quadratic
   `ω₂²(1 - 2ω₂³)x₁² + 2ω₂(1 - ω₂)x₁ - (1 - ω₂²)` is strictly negative for every `x₁ : ℝ`;
3. at `ω = 1`, `![1, 0]` solves `TCP(exampleTensor 1, exampleQ2 1)` yet is absent from
   `{![0, 0], ![α, 1 / 1]}` for every `α : ℝ`. -/
theorem erratum_ex3_1_case2_pointwise_formula_false :
    let ω₁ : ℝ := 1 / 2
    let α₁ : ℝ := (4 + 2 * Real.sqrt 13) / 3
    let ω₂ : ℝ := 9 / 10
    (ω₁ ∈ exampleOmega ∧ 0 < α₁ ∧
      ω₁ ^ 2 * (1 - 2 * ω₁ ^ 3) * α₁ ^ 2 - 2 * ω₁ * (1 - ω₁) * α₁ - (1 - ω₁ ^ 2) = 0 ∧
      ![α₁, 1 / ω₁] ∉ Complementarity.tcpSolutionSet (exampleTensor ω₁) (exampleQ2 ω₁)) ∧
    (ω₂ ∈ exampleOmega ∧
      ∀ x₁ : ℝ,
        ω₂ ^ 2 * (1 - 2 * ω₂ ^ 3) * x₁ ^ 2 + 2 * ω₂ * (1 - ω₂) * x₁ - (1 - ω₂ ^ 2) < 0) ∧
    ((1 : ℝ) ∈ exampleOmega ∧
      ![(1 : ℝ), 0] ∈ Complementarity.tcpSolutionSet (exampleTensor 1) (exampleQ2 1) ∧
      ∀ α : ℝ, ![(1 : ℝ), 0] ∉ ({![0, 0], ![α, 1 / (1 : ℝ)]} : Set (Fin 2 → ℝ))) := by
  intro ω₁ α₁ ω₂
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hα₁_pos : 0 < α₁ := by positivity
  have hquad : ω₁ ^ 2 * (1 - 2 * ω₁ ^ 3) * α₁ ^ 2 - 2 * ω₁ * (1 - ω₁) * α₁ - (1 - ω₁ ^ 2) = 0 := by
    dsimp only [ω₁, α₁]
    ring_nf
    rw [hsq13]
    ring
  refine ⟨⟨⟨by norm_num [ω₁], by norm_num [ω₁]⟩, hα₁_pos, hquad, fun hmem ↦ ?_⟩,
    ⟨⟨by norm_num [ω₂], by norm_num [ω₂]⟩, fun x₁ ↦ ?_⟩,
    ⟨one_mem_exampleOmega, ?_, fun α hmem ↦ ?_⟩⟩
  · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff] at hmem
    have hcomp0 := hmem.2.2 0
    simp only [Pi.add_apply, tensorMulVec_exampleTensor_eq, exampleQ2_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hcomp0
    have hlin : (1 - 2 * ω₁ ^ 3) * α₁ ^ 2 + 2 * (1 - ω₁) * α₁ * (1 / ω₁) - (1 / ω₁) ^ 2 + 1 =
        4 * α₁ := by
      have hquad4 : (1 - 2 * ω₁ ^ 3) * α₁ ^ 2 - 2 * (1 - ω₁) * α₁ * (1 / ω₁) -
          (1 / ω₁) ^ 2 + 1 = 0 := by
        have h' : 4 * (ω₁ ^ 2 * (1 - 2 * ω₁ ^ 3) * α₁ ^ 2 - 2 * ω₁ * (1 - ω₁) * α₁ -
            (1 - ω₁ ^ 2)) = 0 := by rw [hquad, mul_zero]
        dsimp only [ω₁] at h' ⊢
        linarith
      dsimp only [ω₁] at hquad4 ⊢
      linarith
    rw [hlin] at hcomp0
    nlinarith
  · dsimp only [ω₂]
    nlinarith [sq_nonneg (37098 * x₁ - 9000)]
  · rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      rcases fin2_cases i with rfl | rfl <;>
      simp [tensorMulVec_exampleTensor_eq, exampleQ2_apply] <;>
      norm_num
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1
    · have hc0 := congrFun h0 0
      norm_num at hc0
    · have hc1 := congrFun h1 1
      norm_num at hc1

end Example31Errata

/-! ### Theorem 3.4: Residual omission and strict positivity `0 < ε` -/

section Theorem34Errata

/-- Order-2 semi-infinite residual omitting the `+ q ω` summand inside the second contraction
term. -/
noncomputable def sitcpLiteralOrderTwoResidual {ι ΩType : Type*} [Fintype ι]
    (A : ΩType → (Fin 2 → ι) → ℝ) (Ω : Set ΩType) (y x : ι → ℝ) : ℝ :=
  sSup ((fun ω ↦ ‖WithLp.toLp 2 fun i ↦
    min (x i)
      (Complementarity.tensorMulVec (A ω) (x - y) i +
        Complementarity.tensorMulVec (A ω) y i)‖) '' Ω)

theorem sitcpLiteralOrderTwoResidual_def {ι ΩType : Type*} [Fintype ι]
    (A : ΩType → (Fin 2 → ι) → ℝ) (Ω : Set ΩType) (y x : ι → ℝ) :
    sitcpLiteralOrderTwoResidual A Ω y x =
      sSup ((fun ω ↦ ‖WithLp.toLp 2 fun i ↦
        min (x i)
          (Complementarity.tensorMulVec (A ω) (x - y) i +
            Complementarity.tensorMulVec (A ω) y i)‖) '' Ω) :=
  rfl

private lemma tcpSolutionSet_idTensor2_fin1_neg_one :
    Complementarity.tcpSolutionSet (Complementarity.idTensor 2 (Fin 1)) (fun _ : Fin 1 ↦ -1) =
      {fun _ ↦ 1} := by
  ext x
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmap, hcomp⟩
    have h0 := hmap 0
    have hc0 := hcomp 0
    simp only [Pi.add_apply, Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 2),
      Nat.add_one_sub_one, pow_one] at h0 hc0
    have hx0 : x 0 = 1 := by
      rcases mul_eq_zero.mp hc0 with hx | hx
      · linarith
      · linarith
    ext i
    fin_cases i
    exact hx0
  · rintro rfl
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 2)]

private lemma tcpSolutionSet_idTensor2_fin1_one :
    Complementarity.tcpSolutionSet (Complementarity.idTensor 2 (Fin 1)) (fun _ : Fin 1 ↦ 1) =
      {0} := by
  ext x
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, _, hcomp⟩
    have hx0 := hx 0
    have hc0 := hcomp 0
    simp only [Pi.add_apply, Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 2),
      Nat.add_one_sub_one, pow_one] at hc0
    have hzero : x 0 = 0 := by nlinarith
    ext i
    fin_cases i
    exact hzero
  · rintro rfl
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 2)]

/-- On `Ω = {0}`, `A ω = idTensor 2 (Fin 1)`, `q ω = -1`, and `y = 1`, all standing `P`-tensor
SITCP assumptions hold, yet the global `ε`-error bound for `sitcpLiteralOrderTwoResidual` fails
at `x = 0`. -/
theorem erratum_thm3_4_missing_q_false :
    (let Ω : Set ℝ := {0}
    let A : ℝ → (Fin 2 → Fin 1) → ℝ := fun _ ↦ Complementarity.idTensor 2 (Fin 1)
    let q : ℝ → Fin 1 → ℝ := fun _ _ ↦ -1
    let y : Fin 1 → ℝ := fun _ ↦ 1
    Ω.Nonempty ∧ IsCompact Ω ∧ ContinuousOn A Ω ∧ ContinuousOn q Ω ∧ (0 : ℝ) ∈ Ω ∧
    Complementarity.IsPTensor (A 0) ∧
    y ∈ sitcpSolutionSet q A Ω ∧
    y ∈ Complementarity.tcpSolutionSet (A 0) (q 0) ∧
    ¬ ∃ c > 0, ∃ ε ≥ 0,
      ε ≤ Metric.diam (WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A 0) (q 0)) ∧
      ∀ x : Fin 1 → ℝ,
        Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' sitcpSolutionSet q A Ω) ≤
          c * sitcpLiteralOrderTwoResidual A Ω y x + ε) := by
  intro Ω A q y
  have hy_tcp : y ∈ Complementarity.tcpSolutionSet (A 0) (q 0) := by
    rw [show Complementarity.tcpSolutionSet (A 0) (q 0) = {y} from
      tcpSolutionSet_idTensor2_fin1_neg_one]
    exact Set.mem_singleton y
  have hy_sitcp : y ∈ sitcpSolutionSet q A Ω := by
    rw [mem_sitcpSolutionSet, isSITCPSolution_iff]
    refine ⟨fun _ ↦ by norm_num [y], fun ω hω ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hω]
    exact Complementarity.mem_tcpSolutionSet.mp hy_tcp
  have hS_eq : sitcpSolutionSet q A Ω = {y} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hy_sitcp)
    have hsub := sitcpSolutionSet_subset_tcpSolutionSet (q := q) (A := A) (Set.mem_singleton 0)
    rwa [show Complementarity.tcpSolutionSet (A 0) (q 0) = {y} from
      tcpSolutionSet_idTensor2_fin1_neg_one] at hsub
  refine ⟨Set.singleton_nonempty 0, isCompact_singleton, continuousOn_const, continuousOn_const,
    Set.mem_singleton 0, Complementarity.isPTensor_idTensor even_two le_rfl, hy_sitcp, hy_tcp,
    ?_⟩
  rintro ⟨c, -, ε, hε_nn, hε_diam, hbd⟩
  have hdiam0 :
      Metric.diam (WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A 0) (q 0)) = 0 := by
    rw [show Complementarity.tcpSolutionSet (A 0) (q 0) = {y} from
      tcpSolutionSet_idTensor2_fin1_neg_one, Set.image_singleton, Metric.diam_singleton]
  have hε0 : ε = 0 := le_antisymm (hε_diam.trans hdiam0.le) hε_nn
  have hres0 : sitcpLiteralOrderTwoResidual A Ω y 0 = 0 := by
    simp only [sitcpLiteralOrderTwoResidual, Ω, Set.image_singleton]
    have h0 :
        ‖WithLp.toLp 2 fun i : Fin 1 ↦
          min ((0 : Fin 1 → ℝ) i)
            (Complementarity.tensorMulVec (A 0) (0 - y) i +
              Complementarity.tensorMulVec (A 0) y i)‖ = 0 := by
      have hvec :
          (WithLp.toLp 2 fun i : Fin 1 ↦
            min ((0 : Fin 1 → ℝ) i)
              (Complementarity.tensorMulVec (A 0) (0 - y) i +
                Complementarity.tensorMulVec (A 0) y i)) = 0 := by
        ext i
        fin_cases i
        simp [A, y, Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 2)]
      rw [hvec, norm_zero]
    rw [h0, csSup_singleton]
  have hinf1 :
      Metric.infDist (WithLp.toLp 2 (0 : Fin 1 → ℝ)) (WithLp.toLp 2 '' sitcpSolutionSet q A Ω) =
        1 := by
    rw [hS_eq, Set.image_singleton, Metric.infDist_singleton, dist_eq_norm, WithLp.toLp_zero,
      zero_sub, norm_neg]
    have hsq : ‖WithLp.toLp 2 y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [y]
    nlinarith [norm_nonneg (WithLp.toLp 2 y)]
  have h0_ineq := hbd 0
  rw [hinf1, hres0, hε0, mul_zero, add_zero] at h0_ineq
  norm_num at h0_ineq

/-- Even with `sitcpZzhResidual`, on `Ω = {0}`, `A ω = idTensor 2 (Fin 1)`, and `q ω = 1`, all
hypotheses hold (including the `0 ≤ ε` error bound), yet no `ε > 0` can satisfy
`ε ≤ diam (toLp 2 '' tcpSolutionSet (A 0) (q 0))` because the fiber solution set is `{0}`. -/
theorem erratum_thm3_4_strict_eps_false :
    (let Ω : Set ℝ := {0}
    let A : ℝ → (Fin 2 → Fin 1) → ℝ := fun _ ↦ Complementarity.idTensor 2 (Fin 1)
    let q : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    Ω.Nonempty ∧ IsCompact Ω ∧ ContinuousOn A Ω ∧ ContinuousOn q Ω ∧ (0 : ℝ) ∈ Ω ∧
    Complementarity.IsPTensor (A 0) ∧
    (sitcpSolutionSet q A Ω).Nonempty ∧
    (∃ c > 0, ∃ ε ≥ 0,
      ε ≤ Metric.diam (WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A 0) (q 0)) ∧
      ∀ x : Fin 1 → ℝ,
        Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' sitcpSolutionSet q A Ω) ≤
          c * sitcpZzhResidual 2 q A Ω 0 x + ε) ∧
    ¬ ∃ ε > 0, ε ≤ Metric.diam (WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A 0) (q 0))) := by
  intro Ω A q
  have hne : Ω.Nonempty := Set.singleton_nonempty 0
  have hcomp : IsCompact Ω := isCompact_singleton
  have hcontA : ContinuousOn A Ω := continuousOn_const
  have hcontQ : ContinuousOn q Ω := continuousOn_const
  have h0_mem : (0 : ℝ) ∈ Ω := Set.mem_singleton 0
  have hP : Complementarity.IsPTensor (A 0) :=
    Complementarity.isPTensor_idTensor even_two le_rfl
  have h0_tcp : (0 : Fin 1 → ℝ) ∈ Complementarity.tcpSolutionSet (A 0) (q 0) := by
    rw [show Complementarity.tcpSolutionSet (A 0) (q 0) = {0} from
      tcpSolutionSet_idTensor2_fin1_one]
    exact Set.mem_singleton 0
  have h0_sitcp : (0 : Fin 1 → ℝ) ∈ sitcpSolutionSet q A Ω := by
    rw [mem_sitcpSolutionSet, isSITCPSolution_iff]
    refine ⟨fun _ ↦ le_rfl, fun ω hω ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hω]
    exact Complementarity.mem_tcpSolutionSet.mp h0_tcp
  have hsne : (sitcpSolutionSet q A Ω).Nonempty := ⟨0, h0_sitcp⟩
  have hrep :=
    sitcp_epsErrorBound_of_isPTensor (by decide : 2 ≤ 2) hcomp hcontA hcontQ hsne h0_mem hP
      h0_tcp
  refine ⟨hne, hcomp, hcontA, hcontQ, h0_mem, hP, hsne, hrep, ?_⟩
  rintro ⟨ε, hε_pos, hε_diam⟩
  have hdiam0 :
      Metric.diam (WithLp.toLp 2 '' Complementarity.tcpSolutionSet (A 0) (q 0)) = 0 := by
    rw [show Complementarity.tcpSolutionSet (A 0) (q 0) = {0} from
      tcpSolutionSet_idTensor2_fin1_one, Set.image_singleton, Metric.diam_singleton]
  linarith

end Theorem34Errata

/-! ### Theorem 3.6: Proof-step normalization discrepancy for `m ≥ 3` -/

section Theorem36Errata

/-- For any order `m ≥ 3` and any sequence `x : ℕ → EuclideanSpace ℝ (Fin 1)` with `‖x n‖ → ∞`,
the rescaled sequence `(‖x n‖ ^ (m - 1))⁻¹ • x n` converges to `0`, so no subsequence can
converge to a unit vector `x₀`. -/
theorem erratum_thm3_6_proof_normalization_false {m : ℕ} (hm : 3 ≤ m)
    (x : ℕ → EuclideanSpace ℝ (Fin 1))
    (hx : Filter.Tendsto (fun n ↦ ‖x n‖) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (‖x n‖ ^ (m - 1))⁻¹ • x n) Filter.atTop (𝓝 0) ∧
      ¬ ∃ x₀ : EuclideanSpace ℝ (Fin 1), ‖x₀‖ = 1 ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (fun k ↦ (‖x (φ k)‖ ^ (m - 1))⁻¹ • x (φ k)) Filter.atTop (𝓝 x₀) := by
  have hm2 : 1 ≤ m - 2 := by omega
  have hm_eq : m - 1 = (m - 2) + 1 := by omega
  have hpow_top : Filter.Tendsto (fun n ↦ ‖x n‖ ^ (m - 2)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hx
    filter_upwards [hx.eventually_ge_atTop 1] with n hn
    exact (pow_one ‖x n‖).symm.trans_le (pow_le_pow_right₀ hn hm2)
  have hinv_lim : Filter.Tendsto (fun n ↦ (‖x n‖ ^ (m - 2))⁻¹) Filter.atTop (𝓝 0) :=
    hpow_top.inv_tendsto_atTop
  have hnorm_lim :
      Filter.Tendsto (fun n ↦ ‖(‖x n‖ ^ (m - 1))⁻¹ • x n‖) Filter.atTop (𝓝 0) := by
    refine hinv_lim.congr' ?_
    filter_upwards [hx.eventually_ge_atTop 1] with n hn
    have hpos : 0 < ‖x n‖ := lt_of_lt_of_le zero_lt_one hn
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hpos.le _)),
      hm_eq, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have hlim0 : Filter.Tendsto (fun n ↦ (‖x n‖ ^ (m - 1))⁻¹ • x n) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  refine ⟨hlim0, ?_⟩
  rintro ⟨x₀, hx₀_norm, φ, hφ_mono, hx₀_lim⟩
  have hsub0 := hlim0.comp hφ_mono.tendsto_atTop
  have hx₀_eq : x₀ = 0 := tendsto_nhds_unique hx₀_lim hsub0
  rw [hx₀_eq, norm_zero] at hx₀_norm
  norm_num at hx₀_norm

end Theorem36Errata

end Papers.arxiv_2401_00189
