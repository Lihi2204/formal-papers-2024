module

/- Source paper attribution (adapted work): R. Deb and A. K. Das, "On the solution set of
semi-infinite tensor complementarity problem", arXiv:2401.00189 (2023-12-30),
https://arxiv.org/abs/2401.00189. Copyright © 2023 R. Deb, A. K. Das.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (CC BY 4.0
Section 5 Disclaimer of Warranties). Adapted work: AI-generated Lean 4 formalization modified from
the original preprint. No endorsement by the authors or arXiv is implied. -/

public import Papers.arxiv_2401_00189.Defs

/-!
# Illustrative Example and Non-Vacuity Witnesses for Semi-Infinite TCP

Formalization of Example 3.1 from Deb and Das (`arXiv:2401.00189`) on `Ω = [0, 1]` with an
order-3 dimension-2 tensor family `exampleTensor`, demonstrating both strict inclusion
`SOL(q_max, A_max) ∩ SOL(q_min, A_min) ⊂ S*` (for `exampleQ1`) and equality
`S* = SOL(q_max, A_max) ∩ SOL(q_min, A_min)` (for `exampleQ2`), together with a joint
non-vacuity witness for the main structured-tensor theorems on a genuine non-diagonal order-4
dimension-2 `P`-, `R₀`-, and `S`-tensor family.

## Main declarations

- **Concrete example data**: `exampleOmega`, `exampleTensor`,
  `Papers.arxiv_2401_00189.exampleQ1`, `Papers.arxiv_2401_00189.exampleQ2`,
  `continuousOn_exampleTensor`, `continuousOn_exampleQ1`,
  `continuousOn_exampleQ2`, `tensorMulVec_exampleTensor`.
- **Componentwise envelopes**: `Papers.arxiv_2401_00189.supTensor_exampleTensor_eq`,
  `Papers.arxiv_2401_00189.tensorMulVec_supTensor_exampleTensor`,
  `Papers.arxiv_2401_00189.infTensor_exampleTensor_eq`,
  `Papers.arxiv_2401_00189.tensorMulVec_infTensor_exampleTensor`,
  `Papers.arxiv_2401_00189.supVec_exampleQ1_eq`, `Papers.arxiv_2401_00189.infVec_exampleQ1_eq`,
  `Papers.arxiv_2401_00189.supVec_exampleQ2_eq`, `Papers.arxiv_2401_00189.infVec_exampleQ2_eq`.
- **Exact solution sets**: `Papers.arxiv_2401_00189.sitcpSolutionSet_exampleQ1_eq`,
  `Papers.arxiv_2401_00189.tcpSolutionSet_max_exampleQ1_eq`,
  `tcpSolutionSet_min_exampleQ1_eq`, `exampleQ1_strict_inclusion`,
  `Papers.arxiv_2401_00189.sitcpSolutionSet_exampleQ2_eq`,
  `Papers.arxiv_2401_00189.tcpSolutionSet_max_exampleQ2_eq`,
  `Papers.arxiv_2401_00189.tcpSolutionSet_min_exampleQ2_eq`, `Papers.arxiv_2401_00189.exampleQ2_eq`.
- **Higher-order joint non-vacuity witness**: `Papers.arxiv_2401_00189.nonDiagWitnessTensor`,
  `nonDiagWitnessVec`, `isSemiInfiniteSTensor_nonDiagWitnessTensor`,
  `Papers.arxiv_2401_00189.isSemiInfiniteR0Tensor_nonDiagWitnessTensor`,
  `Papers.arxiv_2401_00189.isPTensor_nonDiagWitnessTensor_zero`,
  `Papers.arxiv_2401_00189.isR0Tensor_nonDiagWitnessTensor_zero`,
  `Papers.arxiv_2401_00189.nonempty_sitcpSolutionSet_nonDiagWitness`,
  `Papers.arxiv_2401_00189.exists_nonDiag_order4_sitcp_witness`.

## Source correspondence

Anchored to `Semi-infinite_TCP.tex`:
- Section 3 (`\label{relation with max and min}`, `\begin{examp}`): Example 3.1 (`exampleTensor`,
  `exampleQ1`, `exampleQ2`, envelope evaluations, and solution-set comparisons).
- Section 3 (Main Theorems): `exists_nonDiag_order4_sitcp_witness` shows joint satisfiability of
  all hypothesis bundles on a non-diagonal `T_{4,2}` SITCP.
-/

@[expose] public section

namespace Papers.arxiv_2401_00189

/-! ### Helper lemmas for `[0, 1]` envelopes and `Fin 2` contractions -/

section Helpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_fin2_fun {R : Type*} [AddCommMonoid R] (f : (Fin 2 → Fin 2) → R) :
    ∑ α : Fin 2 → Fin 2, f α =
      f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun α ↦ (α 0, α 1),
      fun ⟨a, b⟩ ↦ rfl,
      fun α ↦ funext fun k ↦ by fin_cases k <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, e, add_assoc]

private lemma sSup_image_Icc_eq {a b : ℝ} {f : ℝ → ℝ} {M ω₀ : ℝ}
    (hω₀ : ω₀ ∈ Set.Icc a b) (hval : f ω₀ = M) (hle : ∀ ω ∈ Set.Icc a b, f ω ≤ M) :
    sSup (f '' Set.Icc a b) = M :=
  le_antisymm
    (csSup_le ⟨f ω₀, ω₀, hω₀, rfl⟩ fun _ ⟨ω, hω, h⟩ ↦ h ▸ hle ω hω)
    (le_csSup ⟨M, fun _ ⟨ω, hω, h⟩ ↦ h ▸ hle ω hω⟩ ⟨ω₀, hω₀, hval⟩)

private lemma sInf_image_Icc_eq {a b : ℝ} {f : ℝ → ℝ} {m ω₀ : ℝ}
    (hω₀ : ω₀ ∈ Set.Icc a b) (hval : f ω₀ = m) (hle : ∀ ω ∈ Set.Icc a b, m ≤ f ω) :
    sInf (f '' Set.Icc a b) = m :=
  le_antisymm
    (csInf_le ⟨m, fun _ ⟨ω, hω, h⟩ ↦ h ▸ hle ω hω⟩ ⟨ω₀, hω₀, hval⟩)
    (le_csInf ⟨f ω₀, ω₀, hω₀, rfl⟩ fun _ ⟨ω, hω, h⟩ ↦ h ▸ hle ω hω)

private lemma cons_val_two_eq {R : Type*} (a b c : R) : ![a, b, c] 2 = c := rfl

private lemma mem_tcpSolutionSet_fin2_iff {m : ℕ} {A : (Fin m → Fin 2) → ℝ} {q x : Fin 2 → ℝ} :
    x ∈ Complementarity.tcpSolutionSet A q ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧
      0 ≤ Complementarity.tensorMulVec A x 0 + q 0 ∧
      0 ≤ Complementarity.tensorMulVec A x 1 + q 1 ∧
      x 0 * (Complementarity.tensorMulVec A x 0 + q 0) = 0 ∧
      x 1 * (Complementarity.tensorMulVec A x 1 + q 1) = 0 := by
  rw [Complementarity.mem_tcpSolutionSet, Complementarity.isTCPSolution_iff]
  simp only [Fin.forall_fin_two, Pi.add_apply]
  tauto

end Helpers

/-! ### Example 3.1: Concrete data and continuity -/

section ExampleData

/-- Compact parameter interval `Ω = [0, 1]`. -/
def exampleOmega : Set ℝ := Set.Icc (0 : ℝ) 1

theorem exampleOmega_def : exampleOmega = Set.Icc (0 : ℝ) 1 := rfl

/-- Nonemptiness of `exampleOmega = [0, 1]`. -/
theorem nonempty_exampleOmega : exampleOmega.Nonempty := ⟨0, by simp [exampleOmega_def]⟩

/-- Compactness of `exampleOmega = [0, 1]`. -/
theorem isCompact_exampleOmega : IsCompact exampleOmega := isCompact_Icc

/-- Membership of `0` in `exampleOmega = [0, 1]`. -/
theorem zero_mem_exampleOmega : (0 : ℝ) ∈ exampleOmega := by simp [exampleOmega_def]

/-- Membership of `1` in `exampleOmega = [0, 1]`. -/
theorem one_mem_exampleOmega : (1 : ℝ) ∈ exampleOmega := by simp [exampleOmega_def]

/-- Order-3, dimension-2 parameter-dependent tensor family `A(ω) ∈ T_{3,2}`. -/
def exampleTensor (ω : ℝ) : (Fin 3 → Fin 2) → ℝ := fun α ↦
  ![![![1 - 2 * ω ^ 3, 1 - ω], ![1 - ω, -1]],
    ![![0, 0], ![0, -ω ^ 2]]] (α 0) (α 1) (α 2)

theorem exampleTensor_def (ω : ℝ) :
    exampleTensor ω = fun α ↦
      ![![![1 - 2 * ω ^ 3, 1 - ω], ![1 - ω, -1]],
        ![![0, 0], ![0, -ω ^ 2]]] (α 0) (α 1) (α 2) :=
  rfl

@[simp]
theorem exampleTensor_apply (ω : ℝ) (α : Fin 3 → Fin 2) :
    exampleTensor ω α =
      ![![![1 - 2 * ω ^ 3, 1 - ω], ![1 - ω, -1]],
        ![![0, 0], ![0, -ω ^ 2]]] (α 0) (α 1) (α 2) :=
  rfl

/-- Parameter-dependent vector `q₁(ω) = (1, ω²)ᵀ`. -/
def exampleQ1 (ω : ℝ) : Fin 2 → ℝ := ![1, ω ^ 2]

theorem exampleQ1_def (ω : ℝ) : exampleQ1 ω = ![1, ω ^ 2] := rfl

@[simp]
theorem exampleQ1_apply (ω : ℝ) (i : Fin 2) : exampleQ1 ω i = ![1, ω ^ 2] i := rfl

/-- Constant vector `q₂(ω) = (1, 1)ᵀ`. -/
def exampleQ2 (_ : ℝ) : Fin 2 → ℝ := ![1, 1]

theorem exampleQ2_def (ω : ℝ) : exampleQ2 ω = ![1, 1] := rfl

@[simp]
theorem exampleQ2_apply (ω : ℝ) (i : Fin 2) : exampleQ2 ω i = ![1, 1] i := rfl

/-- Continuity of `exampleTensor` on `exampleOmega`. -/
theorem continuousOn_exampleTensor : ContinuousOn exampleTensor exampleOmega := by
  refine continuousOn_pi.mpr fun α ↦ ?_
  rcases fin2_cases (α 0) with h0 | h0 <;>
    rcases fin2_cases (α 1) with h1 | h1 <;>
    rcases fin2_cases (α 2) with h2 | h2 <;>
    simp only [exampleTensor_apply, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop

/-- Continuity of `exampleQ1` on `exampleOmega`. -/
theorem continuousOn_exampleQ1 : ContinuousOn exampleQ1 exampleOmega := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · simp only [exampleQ1_apply, Matrix.cons_val_zero]
    fun_prop
  · simp only [exampleQ1_apply, Matrix.cons_val_one]
    fun_prop

/-- Continuity of `exampleQ2` on `exampleOmega`. -/
theorem continuousOn_exampleQ2 : ContinuousOn exampleQ2 exampleOmega :=
  continuousOn_const

private lemma tensorMulVec_fin3_fin2 (A : (Fin 3 → Fin 2) → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    Complementarity.tensorMulVec A x i =
      A ![i, 0, 0] * (x 0 * x 0) + A ![i, 0, 1] * (x 0 * x 1) +
        (A ![i, 1, 0] * (x 1 * x 0) + A ![i, 1, 1] * (x 1 * x 1)) := by
  rw [Complementarity.tensorMulVec_apply (by decide : 1 ≤ 3), sum_fin2_fun]
  simp [Fin.prod_univ_two]

/-- Coordinate formulas for the contraction `tensorMulVec (exampleTensor ω) x`. -/
theorem tensorMulVec_exampleTensor (ω : ℝ) (x : Fin 2 → ℝ) :
    Complementarity.tensorMulVec (exampleTensor ω) x 0 =
        (1 - 2 * ω ^ 3) * x 0 ^ 2 + 2 * (1 - ω) * x 0 * x 1 - x 1 ^ 2 ∧
      Complementarity.tensorMulVec (exampleTensor ω) x 1 = -ω ^ 2 * x 1 ^ 2 := by
  constructor
  · rw [tensorMulVec_fin3_fin2]
    simp only [exampleTensor_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_two_eq]
    ring
  · rw [tensorMulVec_fin3_fin2]
    simp only [exampleTensor_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_two_eq]
    ring

@[simp]
theorem tensorMulVec_exampleTensor_eq (ω : ℝ) (x : Fin 2 → ℝ) :
    Complementarity.tensorMulVec (exampleTensor ω) x =
      ![(1 - 2 * ω ^ 3) * x 0 ^ 2 + 2 * (1 - ω) * x 0 * x 1 - x 1 ^ 2, -ω ^ 2 * x 1 ^ 2] := by
  ext i
  rcases fin2_cases i with rfl | rfl
  · exact (tensorMulVec_exampleTensor ω x).1
  · exact (tensorMulVec_exampleTensor ω x).2

end ExampleData

/-! ### Exact envelope evaluations on `Ω = [0, 1]` -/

section Envelopes

/-- Componentwise supremum tensor `supTensor exampleTensor exampleOmega`. -/
theorem supTensor_exampleTensor_eq :
    supTensor exampleTensor exampleOmega = fun α ↦
      ![![![(1 : ℝ), 1], ![1, -1]], ![![(0 : ℝ), 0], ![0, 0]]] (α 0) (α 1) (α 2) := by
  funext α
  rw [supTensor_apply, exampleOmega_def]
  rcases fin2_cases (α 0) with h0 | h0 <;>
    rcases fin2_cases (α 1) with h1 | h1 <;>
    rcases fin2_cases (α 2) with h2 | h2 <;>
    simp only [exampleTensor_apply, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact sSup_image_Icc_eq zero_mem_exampleOmega (by norm_num) fun ω hω ↦ by
      have hp : 0 ≤ ω ^ 3 := pow_nonneg hω.1 3
      linarith
  · exact sSup_image_Icc_eq zero_mem_exampleOmega (by norm_num) fun ω hω ↦ by linarith [hω.1]
  · exact sSup_image_Icc_eq zero_mem_exampleOmega (by norm_num) fun ω hω ↦ by linarith [hω.1]
  · exact sSup_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sSup_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sSup_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sSup_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sSup_image_Icc_eq zero_mem_exampleOmega (by norm_num) fun ω _ ↦ by
      nlinarith [sq_nonneg ω]

/-- Contraction formula for `supTensor exampleTensor exampleOmega`. -/
@[simp]
theorem tensorMulVec_supTensor_exampleTensor (x : Fin 2 → ℝ) :
    Complementarity.tensorMulVec (supTensor exampleTensor exampleOmega) x =
      ![x 0 ^ 2 + 2 * x 0 * x 1 - x 1 ^ 2, 0] := by
  rw [supTensor_exampleTensor_eq]
  ext i
  rcases fin2_cases i with rfl | rfl
  · rw [tensorMulVec_fin3_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_two_eq]
    ring
  · rw [tensorMulVec_fin3_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_two_eq]
    ring

/-- Componentwise infimum tensor `infTensor exampleTensor exampleOmega`. -/
theorem infTensor_exampleTensor_eq :
    infTensor exampleTensor exampleOmega = fun α ↦
      ![![![(-1 : ℝ), 0], ![0, -1]], ![![(0 : ℝ), 0], ![0, -1]]] (α 0) (α 1) (α 2) := by
  funext α
  rw [infTensor_apply, exampleOmega_def]
  rcases fin2_cases (α 0) with h0 | h0 <;>
    rcases fin2_cases (α 1) with h1 | h1 <;>
    rcases fin2_cases (α 2) with h2 | h2 <;>
    simp only [exampleTensor_apply, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact sInf_image_Icc_eq one_mem_exampleOmega (by norm_num) fun ω hω ↦ by
      have hp : ω ^ 3 ≤ 1 := pow_le_one₀ hω.1 hω.2
      linarith
  · exact sInf_image_Icc_eq one_mem_exampleOmega (by norm_num) fun ω hω ↦ by linarith [hω.2]
  · exact sInf_image_Icc_eq one_mem_exampleOmega (by norm_num) fun ω hω ↦ by linarith [hω.2]
  · exact sInf_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sInf_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sInf_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sInf_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sInf_image_Icc_eq one_mem_exampleOmega (by norm_num) fun ω hω ↦ by
      have hp : ω ^ 2 ≤ 1 := pow_le_one₀ hω.1 hω.2
      linarith

/-- Contraction formula for `infTensor exampleTensor exampleOmega`. -/
@[simp]
theorem tensorMulVec_infTensor_exampleTensor (x : Fin 2 → ℝ) :
    Complementarity.tensorMulVec (infTensor exampleTensor exampleOmega) x =
      ![-x 0 ^ 2 - x 1 ^ 2, -x 1 ^ 2] := by
  rw [infTensor_exampleTensor_eq]
  ext i
  rcases fin2_cases i with rfl | rfl
  · rw [tensorMulVec_fin3_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_two_eq]
    ring
  · rw [tensorMulVec_fin3_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_two_eq]
    ring

/-- Upper envelope vector `supVec exampleQ1 exampleOmega = ![1, 1]`. -/
@[simp]
theorem supVec_exampleQ1_eq : supVec exampleQ1 exampleOmega = ![1, 1] := by
  ext i
  rw [supVec_apply, exampleOmega_def]
  rcases fin2_cases i with rfl | rfl
  · exact sSup_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sSup_image_Icc_eq one_mem_exampleOmega (by norm_num) fun ω hω ↦
      pow_le_one₀ hω.1 hω.2

/-- Lower envelope vector `infVec exampleQ1 exampleOmega = ![1, 0]`. -/
@[simp]
theorem infVec_exampleQ1_eq : infVec exampleQ1 exampleOmega = ![1, 0] := by
  ext i
  rw [infVec_apply, exampleOmega_def]
  rcases fin2_cases i with rfl | rfl
  · exact sInf_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl
  · exact sInf_image_Icc_eq zero_mem_exampleOmega (by norm_num) fun ω _ ↦ sq_nonneg ω

/-- Upper envelope vector `supVec exampleQ2 exampleOmega = ![1, 1]`. -/
@[simp]
theorem supVec_exampleQ2_eq : supVec exampleQ2 exampleOmega = ![1, 1] := by
  ext i
  rw [supVec_apply, exampleOmega_def]
  rcases fin2_cases i with rfl | rfl <;>
    exact sSup_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl

/-- Lower envelope vector `infVec exampleQ2 exampleOmega = ![1, 1]`. -/
@[simp]
theorem infVec_exampleQ2_eq : infVec exampleQ2 exampleOmega = ![1, 1] := by
  ext i
  rw [infVec_apply, exampleOmega_def]
  rcases fin2_cases i with rfl | rfl <;>
    exact sInf_image_Icc_eq zero_mem_exampleOmega rfl fun _ _ ↦ le_rfl

end Envelopes

/-! ### Exact solution-set calculations for Cases 1 and 2 -/

section SolutionSets

private lemma eq_zero_or_one_of_sq_complement {t : ℝ} (ht : 0 ≤ t) (hle : 0 ≤ -t ^ 2 + 1)
    (hcomp : t * (-t ^ 2 + 1) = 0) : t = 0 ∨ t = 1 := by
  rcases mul_eq_zero.mp hcomp with rfl | hsq
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hsq1 : t ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exact h1
    · linarith

/-- Exact SITCP solution set `{![0, 0], ![0, 1]}` for Case 1 (`exampleQ1`). -/
theorem sitcpSolutionSet_exampleQ1_eq :
    sitcpSolutionSet exampleQ1 exampleTensor exampleOmega = {![0, 0], ![0, 1]} := by
  ext x
  simp only [mem_sitcpSolutionSet, isSITCPSolution_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hsol⟩
    have h1 := Complementarity.mem_tcpSolutionSet.mpr (hsol 1 one_mem_exampleOmega)
    rw [mem_tcpSolutionSet_fin2_iff] at h1
    simp only [tensorMulVec_exampleTensor_eq, exampleQ1_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, mul_one, sub_self] at h1
    rcases h1 with ⟨hx0, hx1, h1_0, h1_1, hc1_0, hc1_1⟩
    rcases eq_zero_or_one_of_sq_complement hx1 (by linarith) (by linarith) with hx1_0 | hx1_1
    · have h0_le : 0 ≤ -x 0 ^ 2 + 1 := by rw [hx1_0] at h1_0; linarith
      have h0_comp : x 0 * (-x 0 ^ 2 + 1) = 0 := by rw [hx1_0] at hc1_0; linarith
      rcases eq_zero_or_one_of_sq_complement hx0 h0_le h0_comp with hx0_0 | hx0_1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> assumption)
      · have h0 := Complementarity.mem_tcpSolutionSet.mpr (hsol 0 zero_mem_exampleOmega)
        rw [mem_tcpSolutionSet_fin2_iff] at h0
        simp only [tensorMulVec_exampleTensor_eq, exampleQ1_apply, hx0_1, hx1_0,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        norm_num at h0
    · have hx0_le : 0 ≤ -(x 0 ^ 2) := by rw [hx1_1] at h1_0; linarith
      have hx0_eq : x 0 = 0 := by nlinarith
      exact Or.inr (funext fun i ↦ by fin_cases i <;> assumption)
  · rintro (rfl | rfl)
    · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun ω _ ↦ ?_⟩
      rw [Complementarity.isTCPSolution_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        rcases fin2_cases i with rfl | rfl <;>
        simp [sq_nonneg ω]
    · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun ω _ ↦ ?_⟩
      rw [Complementarity.isTCPSolution_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        rcases fin2_cases i with rfl | rfl <;>
        simp

/-- Exact upper-envelope TCP solution set `{![0, 0]}` for Case 1 (`exampleQ1`). -/
theorem tcpSolutionSet_max_exampleQ1_eq :
    Complementarity.tcpSolutionSet (supTensor exampleTensor exampleOmega)
        (supVec exampleQ1 exampleOmega) = {![0, 0]} := by
  ext x
  rw [mem_tcpSolutionSet_fin2_iff, Set.mem_singleton_iff]
  simp only [tensorMulVec_supTensor_exampleTensor, supVec_exampleQ1_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  constructor
  · rintro ⟨hx0, hx1, -, -, hcomp0, hcomp1⟩
    have hx1_eq : x 1 = 0 := by linarith
    have hx0_eq : x 0 = 0 := by
      rw [hx1_eq] at hcomp0
      nlinarith [sq_nonneg (x 0)]
    exact funext fun i ↦ by fin_cases i <;> assumption
  · rintro rfl
    norm_num

/-- Exact lower-envelope TCP solution set `{![0, 0], ![1, 0]}` for Case 1 (`exampleQ1`). -/
theorem tcpSolutionSet_min_exampleQ1_eq :
    Complementarity.tcpSolutionSet (infTensor exampleTensor exampleOmega)
        (infVec exampleQ1 exampleOmega) = {![0, 0], ![1, 0]} := by
  ext x
  rw [mem_tcpSolutionSet_fin2_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [tensorMulVec_infTensor_exampleTensor, infVec_exampleQ1_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  constructor
  · rintro ⟨hx0, hx1, hpos0, hpos1, hcomp0, -⟩
    have hx1_eq : x 1 = 0 := by nlinarith
    rw [hx1_eq] at hpos0 hcomp0
    have hle : 0 ≤ -x 0 ^ 2 + 1 := by linarith
    have hcomp : x 0 * (-x 0 ^ 2 + 1) = 0 := by linarith
    rcases eq_zero_or_one_of_sq_complement hx0 hle hcomp with hx0_0 | hx0_1
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> assumption)
    · exact Or.inr (funext fun i ↦ by fin_cases i <;> assumption)
  · rintro (rfl | rfl) <;> norm_num

/-- Strict envelope inclusion `SOL(q_max, A_max) ∩ SOL(q_min, A_min) ⊂ S*` for `exampleQ1`,
witnessed by `![0, 1]`. -/
theorem exampleQ1_strict_inclusion :
    (Complementarity.tcpSolutionSet (supTensor exampleTensor exampleOmega)
        (supVec exampleQ1 exampleOmega) ∩
      Complementarity.tcpSolutionSet (infTensor exampleTensor exampleOmega)
        (infVec exampleQ1 exampleOmega) ⊂
      sitcpSolutionSet exampleQ1 exampleTensor exampleOmega) ∧
    ![(0 : ℝ), 1] ∈ sitcpSolutionSet exampleQ1 exampleTensor exampleOmega ∧
    ![(0 : ℝ), 1] ∉
      Complementarity.tcpSolutionSet (supTensor exampleTensor exampleOmega)
        (supVec exampleQ1 exampleOmega) ∩
      Complementarity.tcpSolutionSet (infTensor exampleTensor exampleOmega)
        (infVec exampleQ1 exampleOmega) := by
  rw [tcpSolutionSet_max_exampleQ1_eq, tcpSolutionSet_min_exampleQ1_eq,
    sitcpSolutionSet_exampleQ1_eq]
  have hinter : ({![0, 0]} ∩ {![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) = {![0, 0]} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  rw [hinter]
  have hneq : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ ![0, 0] := by
    intro h
    have h1 := congrFun h 1
    norm_num at h1
  refine ⟨⟨fun x hx ↦ ?_, fun hsub ↦ hneq (hsub (Or.inr rfl))⟩, Or.inr rfl, hneq⟩
  rw [Set.mem_singleton_iff] at hx
  exact Or.inl hx

/-- Exact SITCP solution set `{![0, 0]}` for Case 2 (`exampleQ2`). -/
theorem sitcpSolutionSet_exampleQ2_eq :
    sitcpSolutionSet exampleQ2 exampleTensor exampleOmega = {![0, 0]} := by
  ext x
  simp only [mem_sitcpSolutionSet, isSITCPSolution_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hsol⟩
    have h1 := Complementarity.mem_tcpSolutionSet.mpr (hsol 1 one_mem_exampleOmega)
    rw [mem_tcpSolutionSet_fin2_iff] at h1
    simp only [tensorMulVec_exampleTensor_eq, exampleQ2_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, mul_one, sub_self] at h1
    rcases h1 with ⟨hx0, hx1, h1_0, h1_1, hc1_0, hc1_1⟩
    rcases eq_zero_or_one_of_sq_complement hx1 (by linarith) (by linarith) with hx1_0 | hx1_1
    · have h0_le : 0 ≤ -x 0 ^ 2 + 1 := by rw [hx1_0] at h1_0; linarith
      have h0_comp : x 0 * (-x 0 ^ 2 + 1) = 0 := by rw [hx1_0] at hc1_0; linarith
      rcases eq_zero_or_one_of_sq_complement hx0 h0_le h0_comp with hx0_0 | hx0_1
      · exact funext fun i ↦ by fin_cases i <;> assumption
      · have h0 := Complementarity.mem_tcpSolutionSet.mpr (hsol 0 zero_mem_exampleOmega)
        rw [mem_tcpSolutionSet_fin2_iff] at h0
        simp only [tensorMulVec_exampleTensor_eq, exampleQ2_apply, hx0_1, hx1_0,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        norm_num at h0
    · have hx0_le : 0 ≤ -(x 0 ^ 2) := by rw [hx1_1] at h1_0; linarith
      have hx0_eq : x 0 = 0 := by nlinarith
      have h0 := Complementarity.mem_tcpSolutionSet.mpr (hsol 0 zero_mem_exampleOmega)
      rw [mem_tcpSolutionSet_fin2_iff] at h0
      simp only [tensorMulVec_exampleTensor_eq, exampleQ2_apply, hx0_eq, hx1_1,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      norm_num at h0
  · rintro rfl
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun ω _ ↦ ?_⟩
    rw [Complementarity.isTCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      rcases fin2_cases i with rfl | rfl <;>
      simp

/-- Exact upper-envelope TCP solution set `{![0, 0]}` for Case 2 (`exampleQ2`). -/
theorem tcpSolutionSet_max_exampleQ2_eq :
    Complementarity.tcpSolutionSet (supTensor exampleTensor exampleOmega)
        (supVec exampleQ2 exampleOmega) = {![0, 0]} := by
  simpa [supVec_exampleQ2_eq, supVec_exampleQ1_eq] using tcpSolutionSet_max_exampleQ1_eq

/-- Exact lower-envelope TCP solution set `{![0, 0], ![1, 0], ![0, 1]}` for Case 2
(`exampleQ2`). -/
theorem tcpSolutionSet_min_exampleQ2_eq :
    Complementarity.tcpSolutionSet (infTensor exampleTensor exampleOmega)
        (infVec exampleQ2 exampleOmega) = {![0, 0], ![1, 0], ![0, 1]} := by
  ext x
  rw [mem_tcpSolutionSet_fin2_iff, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  simp only [tensorMulVec_infTensor_exampleTensor, infVec_exampleQ2_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hx0, hx1, hpos0, hpos1, hcomp0, hcomp1⟩
    rcases eq_zero_or_one_of_sq_complement hx1 hpos1 hcomp1 with hx1_0 | hx1_1
    · rw [hx1_0] at hpos0 hcomp0
      have hle : 0 ≤ -x 0 ^ 2 + 1 := by linarith
      have hcomp : x 0 * (-x 0 ^ 2 + 1) = 0 := by linarith
      rcases eq_zero_or_one_of_sq_complement hx0 hle hcomp with hx0_0 | hx0_1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> assumption)
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> assumption))
    · have hx0_le : 0 ≤ -(x 0 ^ 2) := by
        rw [hx1_1] at hpos0
        linarith
      have hx0_eq : x 0 = 0 := by nlinarith
      exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> assumption))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Exact envelope equality `S* = SOL(q_max, A_max) ∩ SOL(q_min, A_min)` for Case 2
(`exampleQ2`). -/
theorem exampleQ2_eq :
    sitcpSolutionSet exampleQ2 exampleTensor exampleOmega =
      Complementarity.tcpSolutionSet (supTensor exampleTensor exampleOmega)
          (supVec exampleQ2 exampleOmega) ∩
        Complementarity.tcpSolutionSet (infTensor exampleTensor exampleOmega)
          (infVec exampleQ2 exampleOmega) := by
  rw [sitcpSolutionSet_exampleQ2_eq, tcpSolutionSet_max_exampleQ2_eq,
    tcpSolutionSet_min_exampleQ2_eq]
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_insert_iff]
  tauto

end SolutionSets

/-! ### Joint non-vacuity witness for order-4 `P`-, `R₀`-, and `S`-tensor SITCP -/

section NonVacuityWitness

/-- Continuous parameter-dependent order-4, dimension-2 non-diagonal tensor family
`A(ω) = (1 + ω) • nonDiagPTensor4` on `Ω = [0, 1]`. -/
def nonDiagWitnessTensor (ω : ℝ) : (Fin 4 → Fin 2) → ℝ :=
  (1 + ω) • Complementarity.nonDiagPTensor4

theorem nonDiagWitnessTensor_def (ω : ℝ) :
    nonDiagWitnessTensor ω = (1 + ω) • Complementarity.nonDiagPTensor4 := rfl

@[simp]
theorem nonDiagWitnessTensor_apply (ω : ℝ) (α : Fin 4 → Fin 2) :
    nonDiagWitnessTensor ω α = (1 + ω) * Complementarity.nonDiagPTensor4 α := rfl

/-- Parameter-dependent vector `q(ω) = (-(1 + ω), 0)ᵀ` ensuring `![1, 0]` is a common
solution across all `ω ∈ [0, 1]`. -/
def nonDiagWitnessVec (ω : ℝ) : Fin 2 → ℝ := ![-(1 + ω), 0]

theorem nonDiagWitnessVec_def (ω : ℝ) : nonDiagWitnessVec ω = ![-(1 + ω), 0] := rfl

@[simp]
theorem nonDiagWitnessVec_apply (ω : ℝ) (i : Fin 2) :
    nonDiagWitnessVec ω i = ![-(1 + ω), 0] i := rfl

private lemma tensorMulVec_single_0111 (c : ℝ) (x : Fin 2 → ℝ) :
    Complementarity.tensorMulVec
        (fun α : Fin 4 → Fin 2 ↦
          if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then c else 0) x =
      ![c * x 1 ^ 3, 0] := by
  let P : (Fin 4 → Fin 2) → ℝ :=
    fun α ↦ if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then c else 0
  have hP0 : Complementarity.tensorMulVec P x 0 = c * x 1 ^ 3 := by
    rw [Complementarity.tensorMulVec_apply (by decide : 1 ≤ 4),
      Finset.sum_eq_single (fun _ : Fin 3 ↦ (1 : Fin 2))]
    · have hidx : (Fin.cons (0 : Fin 2) (fun _ : Fin 3 ↦ (1 : Fin 2)) ∘
          Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 4)).symm) = ![0, 1, 1, 1] :=
        funext fun j ↦ by fin_cases j <;> rfl
      rw [hidx]
      have hcond : ![0, 1, 1, 1] 0 = (0 : Fin 2) ∧ ![0, 1, 1, 1] 1 = (1 : Fin 2) ∧
          ![0, 1, 1, 1] 2 = (1 : Fin 2) ∧ ![0, 1, 1, 1] 3 = (1 : Fin 2) := by
        decide
      have hite : P ![0, 1, 1, 1] = c := by
        simp only [P]
        split_ifs with h
        · rfl
        · exact absurd hcond h
      simp only [hite, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro α _ hne
      have hnot : ¬ (α 0 = 1 ∧ α 1 = 1 ∧ α 2 = 1) := fun ⟨h0, h1, h2⟩ ↦
        hne <| funext fun j ↦ by fin_cases j <;> assumption
      have hidx : (Fin.cons (0 : Fin 2) α ∘
          Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 4)).symm) = ![0, α 0, α 1, α 2] :=
        funext fun j ↦ by fin_cases j <;> rfl
      rw [hidx]
      simp [P, hnot]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  have hP1 : Complementarity.tensorMulVec P x 1 = 0 := by
    rw [Complementarity.tensorMulVec_apply (by decide : 1 ≤ 4)]
    exact Finset.sum_eq_zero fun α _ ↦ by simp [P]
  ext i
  rcases fin2_cases i with rfl | rfl
  · exact hP0
  · exact hP1

private lemma tensorMulVec_nonDiagPTensor4_eq (x : Fin 2 → ℝ) :
    Complementarity.tensorMulVec Complementarity.nonDiagPTensor4 x =
      ![x 0 ^ 3 - 3 * x 1 ^ 3, x 1 ^ 3] := by
  let P : (Fin 4 → Fin 2) → ℝ :=
    fun α ↦ if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then -3 else 0
  have hsplit : Complementarity.nonDiagPTensor4 =
      Complementarity.idTensor 4 (Fin 2) + P :=
    funext fun α ↦ Complementarity.nonDiagPTensor4_apply α
  have hid0 : Complementarity.tensorMulVec (Complementarity.idTensor 4 (Fin 2)) x 0 =
      x 0 ^ 3 := Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4) x 0
  have hid1 : Complementarity.tensorMulVec (Complementarity.idTensor 4 (Fin 2)) x 1 =
      x 1 ^ 3 := Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4) x 1
  have hP0 : Complementarity.tensorMulVec P x 0 = -3 * x 1 ^ 3 := by
    simpa using congrFun (tensorMulVec_single_0111 (-3) x) 0
  have hP1 : Complementarity.tensorMulVec P x 1 = 0 := by
    simpa using congrFun (tensorMulVec_single_0111 (-3) x) 1
  ext i
  rw [hsplit, Complementarity.tensorMulVec_add_left]
  rcases fin2_cases i with rfl | rfl
  · simp only [Pi.add_apply, hid0, hP0, Matrix.cons_val_zero]
    ring
  · simp only [Pi.add_apply, hid1, hP1, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]

/-- Contraction formula for `nonDiagWitnessTensor ω`. -/
@[simp]
theorem tensorMulVec_nonDiagWitnessTensor (ω : ℝ) (x : Fin 2 → ℝ) :
    Complementarity.tensorMulVec (nonDiagWitnessTensor ω) x =
      ![(1 + ω) * (x 0 ^ 3 - 3 * x 1 ^ 3), (1 + ω) * x 1 ^ 3] := by
  rw [nonDiagWitnessTensor_def, Complementarity.tensorMulVec_smul_left,
    tensorMulVec_nonDiagPTensor4_eq]
  ext i
  rcases fin2_cases i with rfl | rfl <;> simp

/-- `nonDiagWitnessTensor ω` is non-diagonal at `![0, 1, 1, 1]` for every `ω ∈ [0, 1]`. -/
theorem nonDiagWitnessTensor_not_diag {ω : ℝ} (hω : ω ∈ exampleOmega) :
    nonDiagWitnessTensor ω ![0, 1, 1, 1] ≠ 0 := by
  have hpos : 0 < 1 + ω := by linarith [hω.1]
  rw [nonDiagWitnessTensor_apply]
  exact mul_ne_zero hpos.ne' Complementarity.nonDiagPTensor4_not_diag

/-- Continuity of `nonDiagWitnessTensor` on `exampleOmega`. -/
theorem continuousOn_nonDiagWitnessTensor :
    ContinuousOn nonDiagWitnessTensor exampleOmega := by
  refine continuousOn_pi.mpr fun α ↦ ?_
  simp only [nonDiagWitnessTensor_apply]
  fun_prop

/-- Continuity of `nonDiagWitnessVec` on `exampleOmega`. -/
theorem continuousOn_nonDiagWitnessVec :
    ContinuousOn nonDiagWitnessVec exampleOmega := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · simp only [nonDiagWitnessVec_apply, Matrix.cons_val_zero]
    fun_prop
  · simp only [nonDiagWitnessVec_apply, Matrix.cons_val_one]
    fun_prop

/-- `nonDiagWitnessTensor 0` is a `P`-tensor. -/
theorem isPTensor_nonDiagWitnessTensor_zero :
    Complementarity.IsPTensor (nonDiagWitnessTensor 0) := by
  have h0 : nonDiagWitnessTensor 0 = Complementarity.nonDiagPTensor4 := by
    ext α
    simp [nonDiagWitnessTensor_apply]
  rw [h0]
  exact Complementarity.isPTensor_nonDiagPTensor4

/-- `nonDiagWitnessTensor 0` is an `R₀`-tensor. -/
theorem isR0Tensor_nonDiagWitnessTensor_zero :
    Complementarity.IsR0Tensor (nonDiagWitnessTensor 0) :=
  isPTensor_nonDiagWitnessTensor_zero.isR0Tensor

/-- `nonDiagWitnessTensor ω` is a `P`-tensor for every `ω ∈ exampleOmega`. -/
theorem isPTensor_nonDiagWitnessTensor {ω : ℝ} (hω : ω ∈ exampleOmega) :
    Complementarity.IsPTensor (nonDiagWitnessTensor ω) := by
  have hpos : 0 < 1 + ω := by linarith [hω.1]
  rw [Complementarity.isPTensor_iff]
  intro x hx
  obtain ⟨i, hi⟩ := Complementarity.isPTensor_nonDiagPTensor4 x hx
  refine ⟨i, ?_⟩
  rw [nonDiagWitnessTensor_def, Complementarity.tensorMulVec_smul_left, Pi.smul_apply,
    smul_eq_mul, show x i * ((1 + ω) * Complementarity.tensorMulVec
      Complementarity.nonDiagPTensor4 x i) =
      (1 + ω) * (x i * Complementarity.tensorMulVec Complementarity.nonDiagPTensor4 x i) by ring]
  exact mul_pos hpos hi

/-- `nonDiagWitnessTensor` is a semi-infinite `S`-tensor on `exampleOmega`. -/
theorem isSemiInfiniteSTensor_nonDiagWitnessTensor :
    IsSemiInfiniteSTensor nonDiagWitnessTensor exampleOmega := by
  rw [isSemiInfiniteSTensor_iff]
  refine ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, fun ω hω i ↦ ?_⟩
  have hpos : 0 < 1 + ω := by linarith [hω.1]
  rw [tensorMulVec_nonDiagWitnessTensor]
  rcases fin2_cases i with rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> nlinarith

/-- The lower envelope `infTensor nonDiagWitnessTensor exampleOmega` is an `S`-tensor. -/
theorem isSTensor_infTensor_nonDiagWitnessTensor :
    Complementarity.IsSTensor (infTensor nonDiagWitnessTensor exampleOmega) := by
  rw [Complementarity.isSTensor_iff]
  refine ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
  let Q : (Fin 4 → Fin 2) → ℝ :=
    fun α ↦ if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then -6 else 0
  have hmin_eq : infTensor nonDiagWitnessTensor exampleOmega =
      Complementarity.idTensor 4 (Fin 2) + Q := by
    ext α
    rw [infTensor_apply, exampleOmega_def]
    by_cases hidx : α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1
    · have hid : Complementarity.idTensor 4 (Fin 2) α = 0 := by
        rw [Complementarity.idTensor_apply_of_pos (by decide : 0 < 4)]
        split_ifs with hall
        · exfalso
          have h01 := (hall 0).trans (hall 1).symm
          rw [hidx.1, hidx.2.1] at h01
          exact absurd h01 (by decide)
        · rfl
      have hnd : Complementarity.nonDiagPTensor4 α = -3 := by
        rw [Complementarity.nonDiagPTensor4_apply, hid]
        simp [hidx]
      have hs : sInf ((fun ω ↦ nonDiagWitnessTensor ω α) '' Set.Icc (0 : ℝ) 1) = -6 :=
        sInf_image_Icc_eq one_mem_exampleOmega
          (by simp only [nonDiagWitnessTensor_apply, hnd]; norm_num)
          fun ω hω ↦ by
            simp only [nonDiagWitnessTensor_apply, hnd]
            linarith [hω.2]
      simp only [hs, Pi.add_apply, hid, zero_add, Q, hidx, and_self, ↓reduceIte]
    · have hnd_nn : 0 ≤ Complementarity.nonDiagPTensor4 α := by
        rw [Complementarity.nonDiagPTensor4_apply]
        simp only [hidx, ↓reduceIte, add_zero]
        rw [Complementarity.idTensor_apply_of_pos (by decide : 0 < 4)]
        split_ifs <;> norm_num
      have hs : sInf ((fun ω ↦ nonDiagWitnessTensor ω α) '' Set.Icc (0 : ℝ) 1) =
          Complementarity.nonDiagPTensor4 α :=
        sInf_image_Icc_eq zero_mem_exampleOmega
          (by simp only [nonDiagWitnessTensor_apply, add_zero, one_mul])
          fun ω hω ↦ by
            simp only [nonDiagWitnessTensor_apply]
            nlinarith [hω.1]
      rw [hs, Pi.add_apply, Complementarity.nonDiagPTensor4_apply]
      simp [Q, hidx]
  have hid0 : Complementarity.tensorMulVec (Complementarity.idTensor 4 (Fin 2)) ![2, 1] 0 =
      (2 : ℝ) ^ 3 := Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4) ![2, 1] 0
  have hid1 : Complementarity.tensorMulVec (Complementarity.idTensor 4 (Fin 2)) ![2, 1] 1 =
      (1 : ℝ) ^ 3 := Complementarity.tensorMulVec_idTensor (by decide : 1 ≤ 4) ![2, 1] 1
  have hQ0 : Complementarity.tensorMulVec Q ![2, 1] 0 = -6 := by
    simpa [Q] using congrFun (tensorMulVec_single_0111 (-6) ![2, 1]) 0
  have hQ1 : Complementarity.tensorMulVec Q ![2, 1] 1 = 0 := by
    simpa [Q] using congrFun (tensorMulVec_single_0111 (-6) ![2, 1]) 1
  rw [hmin_eq, Complementarity.tensorMulVec_add_left]
  rcases fin2_cases i with rfl | rfl
  · simp only [Pi.add_apply, hid0, hQ0]
    norm_num
  · simp only [Pi.add_apply, hid1, hQ1, add_zero]
    norm_num

/-- `nonDiagWitnessTensor` is a semi-infinite `R₀`-tensor on `exampleOmega`. -/
theorem isSemiInfiniteR0Tensor_nonDiagWitnessTensor :
    IsSemiInfiniteR0Tensor nonDiagWitnessTensor exampleOmega := by
  rw [isSemiInfiniteR0Tensor_iff]
  intro x hx
  exact isPTensor_nonDiagWitnessTensor_zero.isR0Tensor x
    (hx.isTCPSolution zero_mem_exampleOmega)

/-- `![1, 0]` belongs to `sitcpSolutionSet nonDiagWitnessVec nonDiagWitnessTensor exampleOmega`. -/
theorem mem_sitcpSolutionSet_nonDiagWitness :
    ![(1 : ℝ), 0] ∈ sitcpSolutionSet nonDiagWitnessVec nonDiagWitnessTensor exampleOmega := by
  rw [mem_sitcpSolutionSet, isSITCPSolution_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun ω _ ↦ ?_⟩
  rw [Complementarity.isTCPSolution_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    rcases fin2_cases i with rfl | rfl <;>
    simp [tensorMulVec_nonDiagWitnessTensor]

/-- Nonemptiness of `sitcpSolutionSet nonDiagWitnessVec nonDiagWitnessTensor exampleOmega`. -/
theorem nonempty_sitcpSolutionSet_nonDiagWitness :
    (sitcpSolutionSet nonDiagWitnessVec nonDiagWitnessTensor exampleOmega).Nonempty :=
  ⟨![(1 : ℝ), 0], mem_sitcpSolutionSet_nonDiagWitness⟩

/-- Joint non-vacuity witness showing that all hypothesis bundles of the main SITCP existence,
envelope, `S`-tensor feasibility, `P`-tensor error-bound, and `R₀`-tensor level-boundedness
theorems are simultaneously satisfiable on a genuine non-diagonal `T_{4,2}` SITCP. -/
theorem exists_nonDiag_order4_sitcp_witness :
    ∃ (A : ℝ → (Fin 4 → Fin 2) → ℝ) (q : ℝ → Fin 2 → ℝ) (Ω : Set ℝ) (ω₀ : ℝ),
      Ω.Nonempty ∧ IsCompact Ω ∧ ω₀ ∈ Ω ∧
        ContinuousOn A Ω ∧ ContinuousOn q Ω ∧
        A ω₀ ![0, 1, 1, 1] ≠ 0 ∧ A 0 ≠ A 1 ∧
        IsSemiInfiniteSTensor A Ω ∧
        Complementarity.IsSTensor (infTensor A Ω) ∧
        IsSemiInfiniteR0Tensor A Ω ∧
        Complementarity.IsPTensor (A ω₀) ∧
        Complementarity.IsR0Tensor (A ω₀) ∧
        (sitcpSolutionSet q A Ω).Nonempty := by
  refine ⟨nonDiagWitnessTensor, nonDiagWitnessVec, exampleOmega, 0,
    nonempty_exampleOmega, isCompact_exampleOmega, zero_mem_exampleOmega,
    continuousOn_nonDiagWitnessTensor, continuousOn_nonDiagWitnessVec,
    nonDiagWitnessTensor_not_diag zero_mem_exampleOmega, ?_,
    isSemiInfiniteSTensor_nonDiagWitnessTensor,
    isSTensor_infTensor_nonDiagWitnessTensor,
    isSemiInfiniteR0Tensor_nonDiagWitnessTensor,
    isPTensor_nonDiagWitnessTensor_zero,
    isR0Tensor_nonDiagWitnessTensor_zero,
    nonempty_sitcpSolutionSet_nonDiagWitness⟩
  intro h
  have h0 := congrFun h ![0, 0, 0, 0]
  have hid : Complementarity.idTensor 4 (Fin 2) ![0, 0, 0, 0] = 1 := by
    rw [Complementarity.idTensor_apply_of_pos (by decide : 0 < 4)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun j ↦ by fin_cases j <;> rfl) h]
  have hnd : Complementarity.nonDiagPTensor4 ![0, 0, 0, 0] = 1 := by
    rw [Complementarity.nonDiagPTensor4_apply, hid]
    simp
  simp only [nonDiagWitnessTensor_apply, hnd] at h0
  linarith

end NonVacuityWitness

end Papers.arxiv_2401_00189
