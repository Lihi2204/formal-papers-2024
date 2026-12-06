module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Hoang Trinh, Nhat-Minh Le-Phan,
   Hyo-Sung Ahn, "The networked input-output economic problem", arXiv:2412.13564 (v2),
   https://arxiv.org/abs/2412.13564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13564.OpenModel

/-!
# Simulation Examples (Section III) and Formalization-Notes Counterexamples

Formalizes Section III of Minh Hoang Trinh, Nhat-Minh Le-Phan, and Hyo-Sung Ahn,
*The networked input-output economic problem* (`arXiv:2412.13564v2`), together with compiling
counterexamples on genuine `Matrix` carriers for the mathematical notes documented in
`README.md#formalization-notes`:

1. **Five-agent, three-industry simulation network (`Section III`, Figure 1)**:
   * `simWeights`: the `5 × 5` column-stochastic scaling matrix with nonzero weights
     `w_{11} = 0.4`, `w_{21} = 0.6`, `w_{25} = w_{45} = 0.5`, and `w_{13} = w_{32} = w_{34} = 1`
     (0-indexed on `Fin 5`).
   * `simClosedA`, `simClosed_joint_hyp`, `simClosed_tendsto_unique`: Section III-A closed network
     satisfying all hypotheses of `closed_model_tendsto` (`Theorem 1`), proving convergence of
     `orbit simWeights simClosedA 0 x₀ k` to `(∑ ip, x₀ ip) • γ` where `γ` is strictly positive
     precisely on the out-root component `{0, 1, 2} × Fin 3` (`v_1, v_2, v_3`) and vanishes on
     `{3, 4} × Fin 3` (`v_4, v_5`).
   * `simOpenA`, `simOpenY`, `simOpen_joint_hyp`, `simOpen_agent5_equilibrium`: Section III-B open
     network satisfying all hypotheses of `open_model_tendsto` (`Theorem 2`), verifying that the
     unique equilibrium `x* = (1 - aggMatrix simWeights simOpenA)⁻¹ *ᵥ simOpenY` is nonnegative
     and satisfies `x* (4, 0) = 1 / 2`, `x* (4, 1) = 1 / 2`, and `x* (4, 2) = 0`.
2. **Formalization-notes counterexamples (`README.md#formalization-notes`)**:
   * `erratum1_colStochastic_limit_ne_one_vecMulVec`: verifies for a `2 × 2` column-stochastic
     matrix `W` having an in-root with aperiodic induced subgraph that `W ^ k` converges to
     `γ 1_2ᵀ` rather than `1_2 γ̃ᵀ`.
   * `erratum2_closed_without_selfLoop` and `erratum2_open_without_selfLoop`: show on `n = 3, d = 3`
     that without `HasOutRootSelfLoop W`, Lemma 4, Theorem 1, Lemma 5, and Theorem 2 fail even
     when `AssumptionOne W`, `AssumptionTwo W A`, and `ClosedModelHyp` / `OpenModelHyp` hold.
   * `erratum3_diagonal_damping_not_positive`: falsifies the claim in Remark 1 (Section II-B)
     that `(1 - m) A_{ij} + (m / d) I_d` is entrywise positive and column-stochastic.

## Main declarations

* `Papers.arxiv_2412_13564.simWeights`, `Papers.arxiv_2412_13564.simClosedA11`,
  `Papers.arxiv_2412_13564.simOtherA`, `Papers.arxiv_2412_13564.simClosedA`,
  `Papers.arxiv_2412_13564.simOpenA11`, `Papers.arxiv_2412_13564.simOpenA`,
  `Papers.arxiv_2412_13564.simOpenY`
* `Papers.arxiv_2412_13564.simClosed_joint_hyp`,
  `Papers.arxiv_2412_13564.simClosed_tendsto_unique`
* `Papers.arxiv_2412_13564.simOpen_joint_hyp`,
  `Papers.arxiv_2412_13564.simOpen_agent5_equilibrium`
* `Papers.arxiv_2412_13564.erratum1_colStochastic_limit_ne_one_vecMulVec`
* `Papers.arxiv_2412_13564.erratum2Weights`, `Papers.arxiv_2412_13564.erratum2ClosedBlocks`,
  `Papers.arxiv_2412_13564.erratum2OpenBlocks`,
  `Papers.arxiv_2412_13564.erratum2_closed_without_selfLoop`,
  `Papers.arxiv_2412_13564.erratum2_open_without_selfLoop`
* `Papers.arxiv_2412_13564.erratum3_diagonal_damping_not_positive`

## Source correspondence

* `draft.tex` (`arXiv:2412.13564v2`):
  * Section III-A (`sec:c15_sim`): `simWeights`, `simClosedA11`, `simOtherA`, `simClosedA`,
    `simClosed_joint_hyp`, `simClosed_tendsto_unique`.
  * Section III-B (`sec:c15_sim`): `simOpenA11`, `simOpenA`, `simOpenY`, `simOpen_joint_hyp`,
    `simOpen_agent5_equilibrium`.
  * Section I-A (Lemma 1(iii)), Section II-B (Lemma 4, Theorem 1, Remark 1), Section II-C
    (Lemma 5, Theorem 2): `erratum1_colStochastic_limit_ne_one_vecMulVec`,
    `erratum2_closed_without_selfLoop`, `erratum2_open_without_selfLoop`,
    `erratum3_diagonal_damping_not_positive`.
-/

public section

namespace Papers.arxiv_2412_13564

open Filter Matrix
open scoped Topology

/-! ### 1. Five-agent, three-industry simulation network (Section III) -/

section SimulationExamples

/-- Scaling weight matrix `W : Matrix (Fin 5) (Fin 5) ℝ` in Section III (Figure 1):
nonzero entries `w_{11} = 0.4`, `w_{21} = 0.6`, `w_{25} = w_{45} = 0.5`, and
`w_{13} = w_{32} = w_{34} = 1` (0-indexed on `Fin 5`). -/
@[nolint defsWithUnderscore]
noncomputable def simWeights : Matrix (Fin 5) (Fin 5) ℝ :=
  ![ ![2 / 5, 0, 1, 0,     0    ],
     ![3 / 5, 0, 0, 0,     1 / 2],
     ![0,     1, 0, 1,     0    ],
     ![0,     0, 0, 0,     1 / 2],
     ![0,     0, 0, 0,     0    ] ]

/-- Input–output matrix `A_{11}` in Section III-A (closed model). -/
@[nolint defsWithUnderscore]
noncomputable def simClosedA11 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![0,     1 / 5, 3 / 10],
     ![1 / 2, 3 / 5, 1 / 2 ],
     ![1 / 2, 1 / 5, 1 / 5 ] ]

/-- Common input–output matrix `A_{ij}` for `(i, j) ≠ (0, 0)` in Section III-A and III-B. -/
@[nolint defsWithUnderscore]
noncomputable def simOtherA : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![3 / 5, 1 / 5, 1 / 5 ],
     ![1 / 5, 3 / 5, 1 / 10],
     ![1 / 5, 1 / 5, 7 / 10] ]

/-- Input–output matrix family `A_{ij}` in Section III-A (closed model). -/
@[nolint defsWithUnderscore]
noncomputable def simClosedA (i j : Fin 5) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 ∧ j = 0 then simClosedA11 else simOtherA

/-- Modified input–output matrix `A_{11}` in Section III-B (open model). -/
@[nolint defsWithUnderscore]
noncomputable def simOpenA11 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![0,     1 / 5, 3 / 10],
     ![1 / 5, 2 / 5, 1 / 10],
     ![1 / 5, 0,     3 / 10] ]

/-- Input–output matrix family `A_{ij}` in Section III-B (open model). -/
@[nolint defsWithUnderscore]
noncomputable def simOpenA (i j : Fin 5) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 ∧ j = 0 then simOpenA11 else simOtherA

/-- External demand vector `y = 0.5 [1, 1, 0_{10}ᵀ, 1, 1, 0]ᵀ` in Section III-B. -/
@[nolint defsWithUnderscore]
noncomputable def simOpenY (ip : Fin 5 × Fin 3) : ℝ :=
  if (ip.1 = 0 ∨ ip.1 = 4) ∧ (ip.2 = 0 ∨ ip.2 = 1) then 1 / 2 else 0

/-- `simWeights` is column-stochastic (`simWeights ∈ colStochastic ℝ (Fin 5)`). -/
theorem simWeights_mem_colStochastic : simWeights ∈ colStochastic ℝ (Fin 5) := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [simWeights] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_five, simWeights] <;> norm_num

private lemma simWeights_support_adj_iff (u v : Fin 5) :
    simWeights.supportDigraph.Adj u v ↔
      (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by
  rw [Matrix.supportDigraph_adj]
  fin_cases u <;> fin_cases v <;> simp [simWeights]

private lemma simWeights_closed_34 {u v : Fin 5}
    (h : Relation.ReflTransGen simWeights.supportDigraph.Adj u v)
    (hu : u = 3 ∨ u = 4) : v = 3 ∨ v = 4 := by
  induction h with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    rw [simWeights_support_adj_iff] at hbc
    rcases ih with rfl | rfl <;> fin_cases c <;> simp_all

/-- The out-roots of `simWeights.supportDigraph` are `{0, 1, 2}` (agents `v_1, v_2, v_3`). -/
theorem outRoots_simWeights : outRoots simWeights.supportDigraph = {0, 1, 2} := by
  have h02 : simWeights.supportDigraph.Adj 0 2 := (simWeights_support_adj_iff 0 2).mpr (by simp)
  have h21 : simWeights.supportDigraph.Adj 2 1 := (simWeights_support_adj_iff 2 1).mpr (by simp)
  have h10 : simWeights.supportDigraph.Adj 1 0 := (simWeights_support_adj_iff 1 0).mpr (by simp)
  have h23 : simWeights.supportDigraph.Adj 2 3 := (simWeights_support_adj_iff 2 3).mpr (by simp)
  have h34 : simWeights.supportDigraph.Adj 3 4 := (simWeights_support_adj_iff 3 4).mpr (by simp)
  have h0_out : (0 : Fin 5) ∈ outRoots simWeights.supportDigraph := by
    rw [mem_outRoots_iff]
    intro u
    fin_cases u
    · exact .refl
    · exact (Relation.ReflTransGen.single h02).tail h21
    · exact Relation.ReflTransGen.single h02
    · exact (Relation.ReflTransGen.single h02).tail h23
    · exact ((Relation.ReflTransGen.single h02).tail h23).tail h34
  have h1_out : (1 : Fin 5) ∈ outRoots simWeights.supportDigraph :=
    mem_outRoots_iff.mpr fun u ↦ Relation.ReflTransGen.head h10 (mem_outRoots_iff.mp h0_out u)
  have h2_out : (2 : Fin 5) ∈ outRoots simWeights.supportDigraph :=
    mem_outRoots_iff.mpr fun u ↦ Relation.ReflTransGen.head h21 (mem_outRoots_iff.mp h1_out u)
  ext v
  refine ⟨fun hv ↦ ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso
      rcases simWeights_closed_34 (mem_outRoots_iff.mp hv 0) (Or.inl rfl) with h03 | h04
      · exact (by decide : (0 : Fin 5) ≠ 3) h03
      · exact (by decide : (0 : Fin 5) ≠ 4) h04
    · exfalso
      rcases simWeights_closed_34 (mem_outRoots_iff.mp hv 0) (Or.inr rfl) with h03 | h04
      · exact (by decide : (0 : Fin 5) ≠ 3) h03
      · exact (by decide : (0 : Fin 5) ≠ 4) h04
  · rintro (rfl | rfl | rfl)
    · exact h0_out
    · exact h1_out
    · exact h2_out

/-- `simWeights` satisfies `AssumptionOne` (column-stochastic with nonempty, strongly connected,
aperiodic out-root subgraph). -/
theorem simWeights_assumptionOne : AssumptionOne simWeights := by
  rw [assumptionOne_def]
  refine ⟨simWeights_mem_colStochastic, ?_, ?_⟩
  · rw [outRoots_simWeights]
    exact ⟨0, by simp⟩
  · intro instF
    let B := Matrix.submatrixClass simWeights (outRoots simWeights.supportDigraph)
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦
      nonneg_of_mem_colStochastic simWeights_mem_colStochastic
    have h0' : (0 : Fin 5) ∈ outRoots simWeights.supportDigraph := by
      rw [outRoots_simWeights]; simp
    have h1' : (1 : Fin 5) ∈ outRoots simWeights.supportDigraph := by
      rw [outRoots_simWeights]; simp
    have h2' : (2 : Fin 5) ∈ outRoots simWeights.supportDigraph := by
      rw [outRoots_simWeights]; simp
    have h00 : 0 < B ⟨0, h0'⟩ ⟨0, h0'⟩ := by
      dsimp only [B]; rw [Matrix.submatrixClass_apply]; simp [simWeights]
    have hB_irr : B.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hB_nn]
      have a02 : B.supportDigraph.Adj ⟨0, h0'⟩ ⟨2, h2'⟩ := by
        rw [Matrix.supportDigraph_adj]; dsimp only [B]; rw [Matrix.submatrixClass_apply]
        simp [simWeights]
      have a21 : B.supportDigraph.Adj ⟨2, h2'⟩ ⟨1, h1'⟩ := by
        rw [Matrix.supportDigraph_adj]; dsimp only [B]; rw [Matrix.submatrixClass_apply]
        simp [simWeights]
      have a10 : B.supportDigraph.Adj ⟨1, h1'⟩ ⟨0, h0'⟩ := by
        rw [Matrix.supportDigraph_adj]; dsimp only [B]; rw [Matrix.submatrixClass_apply]
        simp [simWeights]
      have hmem : ∀ x : outRoots simWeights.supportDigraph, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
        intro ⟨x, hx⟩
        rw [outRoots_simWeights] at hx
        simpa using hx
      refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
      · rcases hmem u with hu0 | hu1 | hu2 <;> rcases hmem v with hv0 | hv1 | hv2
        · have hu_eq : u = ⟨0, h0'⟩ := Subtype.ext hu0
          have hv_eq : v = ⟨0, h0'⟩ := Subtype.ext hv0
          subst hu_eq; subst hv_eq; exact .refl
        · have hu_eq : u = ⟨0, h0'⟩ := Subtype.ext hu0
          have hv_eq : v = ⟨1, h1'⟩ := Subtype.ext hv1
          subst hu_eq; subst hv_eq; exact (Relation.ReflTransGen.single a02).tail a21
        · have hu_eq : u = ⟨0, h0'⟩ := Subtype.ext hu0
          have hv_eq : v = ⟨2, h2'⟩ := Subtype.ext hv2
          subst hu_eq; subst hv_eq; exact Relation.ReflTransGen.single a02
        · have hu_eq : u = ⟨1, h1'⟩ := Subtype.ext hu1
          have hv_eq : v = ⟨0, h0'⟩ := Subtype.ext hv0
          subst hu_eq; subst hv_eq; exact Relation.ReflTransGen.single a10
        · have hu_eq : u = ⟨1, h1'⟩ := Subtype.ext hu1
          have hv_eq : v = ⟨1, h1'⟩ := Subtype.ext hv1
          subst hu_eq; subst hv_eq; exact .refl
        · have hu_eq : u = ⟨1, h1'⟩ := Subtype.ext hu1
          have hv_eq : v = ⟨2, h2'⟩ := Subtype.ext hv2
          subst hu_eq; subst hv_eq; exact (Relation.ReflTransGen.single a10).tail a02
        · have hu_eq : u = ⟨2, h2'⟩ := Subtype.ext hu2
          have hv_eq : v = ⟨0, h0'⟩ := Subtype.ext hv0
          subst hu_eq; subst hv_eq; exact (Relation.ReflTransGen.single a21).tail a10
        · have hu_eq : u = ⟨2, h2'⟩ := Subtype.ext hu2
          have hv_eq : v = ⟨1, h1'⟩ := Subtype.ext hv1
          subst hu_eq; subst hv_eq; exact Relation.ReflTransGen.single a21
        · have hu_eq : u = ⟨2, h2'⟩ := Subtype.ext hu2
          have hv_eq : v = ⟨2, h2'⟩ := Subtype.ext hv2
          subst hu_eq; subst hv_eq; exact .refl
      · rcases hmem u with hu0 | hu1 | hu2
        · have hu_eq : u = ⟨0, h0'⟩ := Subtype.ext hu0
          subst hu_eq; exact ⟨⟨2, h2'⟩, a02⟩
        · have hu_eq : u = ⟨1, h1'⟩ := Subtype.ext hu1
          subst hu_eq; exact ⟨⟨0, h0'⟩, a10⟩
        · have hu_eq : u = ⟨2, h2'⟩ := Subtype.ext hu2
          subst hu_eq; exact ⟨⟨1, h1'⟩, a21⟩
    rw [isAperiodic_def]
    refine ⟨hB_irr, ?_⟩
    let i₀ : outRoots simWeights.supportDigraph := ⟨0, h0'⟩
    rw [Matrix.matrixPeriod_eq_statePeriod hB_irr i₀]
    refine Nat.dvd_antisymm ?_ (one_dvd _)
    exact Matrix.statePeriod_dvd_of_pow_pos (le_refl 1) (by simpa [B, i₀] using h00)

/-- `simWeights` has a positive self-loop at out-root `0` (`w_{11} = 2 / 5 > 0`). -/
theorem simWeights_hasOutRootSelfLoop : HasOutRootSelfLoop simWeights :=
  (hasOutRootSelfLoop_def simWeights).mpr
    ⟨0, by rw [outRoots_simWeights]; simp, by simp [simWeights]⟩

private lemma simClosedA11_isPrimitive : simClosedA11.IsPrimitive := by
  have hnn : ∀ p q, 0 ≤ simClosedA11 p q := fun p q ↦ by
    fin_cases p <;> fin_cases q <;> simp [simClosedA11] <;> norm_num
  refine ⟨hnn, 2, by norm_num, fun p q ↦ ?_⟩
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases p <;> fin_cases q <;> simp [simClosedA11] <;> norm_num

private lemma simOtherA_isPrimitive : simOtherA.IsPrimitive := by
  have hpos : ∀ p q, 0 < simOtherA p q := fun p q ↦ by
    fin_cases p <;> fin_cases q <;> simp [simOtherA]
  exact ⟨fun p q ↦ (hpos p q).le, 1, zero_lt_one, fun p q ↦ by simpa using hpos p q⟩

private lemma simOpenA11_isPrimitive : simOpenA11.IsPrimitive := by
  have hnn : ∀ p q, 0 ≤ simOpenA11 p q := fun p q ↦ by
    fin_cases p <;> fin_cases q <;> simp [simOpenA11] <;> norm_num
  refine ⟨hnn, 2, by norm_num, fun p q ↦ ?_⟩
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases p <;> fin_cases q <;> simp [simOpenA11] <;> norm_num

/-- `simClosedA` satisfies `AssumptionTwo` with `simWeights`. -/
theorem simClosedA_assumptionTwo : AssumptionTwo simWeights simClosedA := by
  rw [assumptionTwo_def]
  intro i j _
  dsimp [simClosedA]
  split_ifs
  · refine ⟨simClosedA11_isPrimitive, fun q ↦ ?_⟩
    fin_cases q <;> simp [Fin.sum_univ_three, simClosedA11] <;> norm_num
  · refine ⟨simOtherA_isPrimitive, fun q ↦ ?_⟩
    fin_cases q <;> simp [Fin.sum_univ_three, simOtherA] <;> norm_num

/-- **Joint non-vacuity witness for Theorem 1 (`closed_model_tendsto`)** on the 5-agent,
3-industry closed network of Section III-A (`arXiv:2412.13564v2`). -/
theorem simClosed_joint_hyp :
    AssumptionOne simWeights ∧
    AssumptionTwo simWeights simClosedA ∧
    HasOutRootSelfLoop simWeights ∧ ClosedModelHyp simWeights simClosedA 0 := by
  refine ⟨simWeights_assumptionOne, simClosedA_assumptionTwo, simWeights_hasOutRootSelfLoop,
    (closedModelHyp_def _ _ _).mpr ⟨fun i j _ ↦ ?_, rfl⟩⟩
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun p q ↦ ?_, fun q ↦ ?_⟩
  · dsimp [simClosedA]; split_ifs
    · fin_cases p <;> fin_cases q <;> simp [simClosedA11] <;> norm_num
    · fin_cases p <;> fin_cases q <;> simp [simOtherA] <;> norm_num
  · dsimp [simClosedA]; split_ifs
    · fin_cases q <;> simp [Fin.sum_univ_three, simClosedA11] <;> norm_num
    · fin_cases q <;> simp [Fin.sum_univ_three, simOtherA] <;> norm_num

/-- **Section III-A closed-model convergence**: for any initial price vector `x₀`, the 5-agent,
3-industry closed model converges to `(∑ ip, x₀ ip) • γ`, where `γ` is the unique normalized
right `1`-eigenvector of `aggMatrix simWeights simClosedA` (nonnegative, strictly positive on
agents `{0, 1, 2}` (`v_1, v_2, v_3`), and zero on `{3, 4}` (`v_4, v_5`)). -/
theorem simClosed_tendsto_unique :
    ∃ γ : Fin 5 × Fin 3 → ℝ, (∀ ip, 0 ≤ γ ip) ∧ (∑ ip, γ ip = 1) ∧
      aggMatrix simWeights simClosedA *ᵥ γ = γ ∧
      (∀ γ' : Fin 5 × Fin 3 → ℝ,
        (∑ ip, γ' ip = 1) → aggMatrix simWeights simClosedA *ᵥ γ' = γ' → γ' = γ) ∧
      (∀ ip, 0 < γ ip ↔ ip.1 ∈ ({0, 1, 2} : Set (Fin 5))) ∧
      (∀ x₀ : Fin 5 × Fin 3 → ℝ,
        Tendsto (fun k : ℕ ↦ orbit simWeights simClosedA 0 x₀ k) atTop
          (𝓝 ((∑ ip, x₀ ip) • γ))) := by
  obtain ⟨h1, h2, hloop, hclosed⟩ := simClosed_joint_hyp
  simpa [outRoots_simWeights] using closed_model_tendsto h1 h2 hloop hclosed

/-- `simOpenA` satisfies `AssumptionTwo` with `simWeights`. -/
theorem simOpenA_assumptionTwo : AssumptionTwo simWeights simOpenA := by
  rw [assumptionTwo_def]
  intro i j _
  dsimp [simOpenA]
  split_ifs
  · refine ⟨simOpenA11_isPrimitive, fun q ↦ ?_⟩
    fin_cases q <;> simp [Fin.sum_univ_three, simOpenA11] <;> norm_num
  · refine ⟨simOtherA_isPrimitive, fun q ↦ ?_⟩
    fin_cases q <;> simp [Fin.sum_univ_three, simOtherA] <;> norm_num

/-- **Joint non-vacuity witness for Theorem 2 (`open_model_tendsto`)** on the 5-agent,
3-industry open network of Section III-B (`arXiv:2412.13564v2`). -/
theorem simOpen_joint_hyp :
    AssumptionOne simWeights ∧
    AssumptionTwo simWeights simOpenA ∧
    HasOutRootSelfLoop simWeights ∧ OpenModelHyp simWeights simOpenA simOpenY ∧
    ∀ ip : Fin 5 × Fin 3, 0 ≤ simOpenY ip := by
  refine ⟨simWeights_assumptionOne, simOpenA_assumptionTwo, simWeights_hasOutRootSelfLoop,
    (openModelHyp_def _ _ _).mpr ⟨⟨0, by rw [outRoots_simWeights]; simp,
      0, by rw [outRoots_simWeights]; simp, by simp [simWeights],
      (isStrictlyColSubstochastic_def _).mpr
        ⟨(isColSubstochastic_def _).mpr
          ⟨fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [simOpenA, simOpenA11] <;> norm_num,
           fun q ↦ by
             fin_cases q <;> simp [Fin.sum_univ_three, simOpenA, simOpenA11] <;> norm_num⟩,
         ⟨0, by simp [Fin.sum_univ_three, simOpenA, simOpenA11]; norm_num⟩⟩⟩,
      fun h0 ↦ by
        have hval := congrFun h0 (0, 0)
        simp [simOpenY] at hval⟩,
    fun ip ↦ ?_⟩
  dsimp [simOpenY]
  split_ifs <;> norm_num

/-- **Section III-B open-model convergence and equilibrium value at agent 5 (`v_5`, index `4`)**:
`orbit simWeights simOpenA simOpenY x₀ k` converges to the unique nonnegative equilibrium
`x* = (1 - aggMatrix simWeights simOpenA)⁻¹ *ᵥ simOpenY`, whose agent-5 components are
`x* (4, 0) = 1 / 2`, `x* (4, 1) = 1 / 2`, and `x* (4, 2) = 0`. -/
theorem simOpen_agent5_equilibrium (x₀ : Fin 5 × Fin 3 → ℝ) :
    let xStar := ((1 : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℝ) -
      aggMatrix simWeights simOpenA)⁻¹ *ᵥ simOpenY
    Tendsto (fun k : ℕ ↦ orbit simWeights simOpenA simOpenY x₀ k) atTop (𝓝 xStar) ∧
    (∀ ip, 0 ≤ xStar ip) ∧
    xStar (4, 0) = 1 / 2 ∧ xStar (4, 1) = 1 / 2 ∧ xStar (4, 2) = 0 := by
  obtain ⟨h1, h2, hloop, hopen, hy_nn⟩ := simOpen_joint_hyp
  obtain ⟨hu, ⟨xStar', hxStar'_sol, hxStar'_uniq⟩, _, hlim, _⟩ :=
    open_model_tendsto h1 h2 hloop hopen
  have hρ : Matrix.perronRoot (aggMatrix simWeights simOpenA) < 1 :=
    open_perronRoot_aggMatrix_lt_one h1 h2 hloop hopen
  have h1_sto := ((assumptionOne_def simWeights).mp h1).1
  have h2' := (assumptionTwo_def simWeights simOpenA).mp h2
  have hAgg_nn : ∀ u v : Fin 5 × Fin 3, 0 ≤ aggMatrix simWeights simOpenA u v := by
    intro ⟨i, p⟩ ⟨j, q⟩
    have hWnn : 0 ≤ simWeights i j := nonneg_of_mem_colStochastic h1_sto
    rcases hWnn.eq_or_lt with h0 | hpos
    · rw [aggMatrix_apply, ← h0, zero_mul]
    · rw [aggMatrix_apply]
      exact mul_nonneg hWnn ((h2' i j hpos).1.nonneg p q)
  have hinv_nn : ∀ u v : Fin 5 × Fin 3,
      0 ≤ ((1 : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℝ) -
        aggMatrix simWeights simOpenA)⁻¹ u v :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hAgg_nn hρ
  set xStar := ((1 : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℝ) -
    aggMatrix simWeights simOpenA)⁻¹ *ᵥ simOpenY
  have hxStar_sol : xStar = aggMatrix simWeights simOpenA *ᵥ xStar + simOpenY := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hsub : ((1 : Matrix (Fin 5 × Fin 3) (Fin 5 × Fin 3) ℝ) -
        aggMatrix simWeights simOpenA) *ᵥ xStar = simOpenY := by
      simp only [xStar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add, add_comm] at hsub
    exact hsub
  have hrow4 : ∀ p : Fin 3, xStar (4, p) = simOpenY (4, p) := by
    intro p
    have h4 := congrFun hxStar_sol (4, p)
    have hzero : (aggMatrix simWeights simOpenA *ᵥ xStar) (4, p) = 0 := by
      simp only [mulVec, dotProduct, aggMatrix_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hw : simWeights 4 j = 0 := by fin_cases j <;> simp [simWeights]
      simp [hw]
    dsimp at h4
    rw [hzero, zero_add] at h4
    exact h4
  refine ⟨hlim x₀, fun ip ↦ by
      simp only [xStar, mulVec, dotProduct]
      exact Finset.sum_nonneg fun jq _ ↦ mul_nonneg (hinv_nn ip jq) (hy_nn jq),
    ?_, ?_, ?_⟩
  · rw [hrow4 0]; simp [simOpenY]
  · rw [hrow4 1]; simp [simOpenY]
  · rw [hrow4 2]; simp [simOpenY]

end SimulationExamples

/-! ### 2. Compiling counterexamples for formalization notes (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- **Note 1 counterexample (Section I-A, Lemma 1(iii))**:
For the `2 × 2` column-stochastic matrix `W = Matrix.of ![![1, 1/2], ![0, 1/2]]`, `W.supportDigraph`
has in-root `{1}` (whose `1 × 1` submatrix `[[1/2]]` is aperiodic) and `AssumptionOne W` holds, yet
`W ^ k` converges to `![![1, 1], ![0, 0]] = Matrix.vecMulVec ![1, 0] 1` (`γ 1_2ᵀ`), NOT to
`Matrix.vecMulVec 1 γ` (`1_2 γᵀ`) for any vector `γ : Fin 2 → ℝ`. -/
theorem erratum1_colStochastic_limit_ne_one_vecMulVec :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![0, 1 / 2]]
    W ∈ colStochastic ℝ (Fin 2) ∧
    (inRoots W.supportDigraph).Nonempty ∧
    (∀ [Fintype (inRoots W.supportDigraph)],
      IsAperiodic (Matrix.submatrixClass W (inRoots W.supportDigraph))) ∧
    (∀ (k : ℕ), W ^ (k + 1) =
      Matrix.of ![![1, 1 - (1 / 2 : ℝ) ^ (k + 1)], ![0, (1 / 2 : ℝ) ^ (k + 1)]]) ∧
    ¬ ∃ γ : Fin 2 → ℝ, Tendsto (fun k : ℕ ↦ W ^ k) atTop (𝓝 (Matrix.vecMulVec 1 γ)) := by
  intro W
  have hsto : W ∈ colStochastic ℝ (Fin 2) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W]
    · fin_cases j <;> simp [Fin.sum_univ_two, W]; norm_num
  have hinRoots : inRoots W.supportDigraph = {1} := by
    have h01 : W.supportDigraph.Adj 0 1 := by rw [Matrix.supportDigraph_adj]; simp [W]
    ext v
    simp only [mem_inRoots_iff, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · by_contra hne1
      have hv0 : v = 0 := by fin_cases v <;> simp_all
      subst hv0
      have hwalk := hv 1
      have h1_closed : ∀ {a b : Fin 2}, Relation.ReflTransGen W.supportDigraph.Adj a b →
          a = 1 → b = 1 := by
        intro a b hab ha
        induction hab with
        | refl => exact ha
        | @tail c d _ hcd ih =>
          rw [Matrix.supportDigraph_adj] at hcd
          subst ih
          fin_cases d <;> simp [W] at hcd ⊢
      exact (by decide : (0 : Fin 2) ≠ 1) (h1_closed hwalk rfl)
    · subst hv
      intro u
      fin_cases u
      · exact Relation.ReflTransGen.single h01
      · exact .refl
  have hne_in : (inRoots W.supportDigraph).Nonempty := by rw [hinRoots]; exact ⟨1, rfl⟩
  have haper_in : ∀ [Fintype (inRoots W.supportDigraph)],
      IsAperiodic (Matrix.submatrixClass W (inRoots W.supportDigraph)) := by
    intro instF
    let B := Matrix.submatrixClass W (inRoots W.supportDigraph)
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ nonneg_of_mem_colStochastic hsto
    have h1_in : (1 : Fin 2) ∈ inRoots W.supportDigraph := by rw [hinRoots]; rfl
    have h11_pos : 0 < B ⟨1, h1_in⟩ ⟨1, h1_in⟩ := by
      dsimp only [B]; rw [Matrix.submatrixClass_apply]; simp [W]
    have hsub : ∀ x : inRoots W.supportDigraph, x = ⟨1, h1_in⟩ := by
      intro ⟨x, hx⟩
      rw [hinRoots] at hx
      exact Subtype.ext hx
    have hB_irr : B.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hB_nn]
      refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
      · rw [hsub u, hsub v]
      · rw [hsub u]
        exact ⟨⟨1, h1_in⟩, (Matrix.supportDigraph_adj B _ _).mpr h11_pos⟩
    rw [isAperiodic_def]
    refine ⟨hB_irr, ?_⟩
    rw [Matrix.matrixPeriod_eq_statePeriod hB_irr ⟨1, h1_in⟩]
    exact Nat.dvd_one.mp
      (Matrix.statePeriod_dvd_of_pow_pos (le_refl 1) (by simpa [B] using h11_pos))
  have hpow : ∀ k : ℕ, W ^ (k + 1) =
      Matrix.of ![![1, 1 - (1 / 2 : ℝ) ^ (k + 1)], ![0, (1 / 2 : ℝ) ^ (k + 1)]] := by
    intro k
    induction k with
    | zero =>
      rw [pow_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [W]; norm_num
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [W]
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [W, pow_succ]; ring
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [W]
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [W]; ring
  refine ⟨hsto, hne_in, haper_in, hpow, ?_⟩
  rintro ⟨γ, hlim⟩
  have h00 : Tendsto (fun k : ℕ ↦ (W ^ (k + 1)) 0 0) atTop (𝓝 (Matrix.vecMulVec 1 γ 0 0)) :=
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 0)) 0).comp (tendsto_add_atTop_nat 1)
  have h10 : Tendsto (fun k : ℕ ↦ (W ^ (k + 1)) 1 0) atTop (𝓝 (Matrix.vecMulVec 1 γ 1 0)) :=
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 1)) 0).comp (tendsto_add_atTop_nat 1)
  have h00' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (γ 0)) := by
    refine (h00.congr' (Eventually.of_forall fun k ↦ ?_)).trans_eq ?_
    · simp [hpow]
    · simp [Matrix.vecMulVec_apply]
  have h10' : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (γ 0)) := by
    refine (h10.congr' (Eventually.of_forall fun k ↦ ?_)).trans_eq ?_
    · simp [hpow]
    · simp [Matrix.vecMulVec_apply]
  have h1eq : (1 : ℝ) = γ 0 := tendsto_nhds_unique tendsto_const_nhds h00'
  have h0eq : (0 : ℝ) = γ 0 := tendsto_nhds_unique tendsto_const_nhds h10'
  linarith

/-- `3 × 3` strongly connected, aperiodic, column-stochastic weight matrix with zero diagonal
(`¬ HasOutRootSelfLoop erratum2Weights`) for the Note 2 counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def erratum2Weights : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![0, 1, 1 / 2],
     ![0, 0, 1 / 2],
     ![1, 0, 0    ] ]

/-- Closed-model `3 × 3` primitive column-stochastic blocks for the Note 2 counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def erratum2ClosedBlocks (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 ∧ j = 1 then
    ![ ![0,     1, 0    ],
       ![1 / 2, 0, 1 / 2],
       ![1 / 2, 0, 1 / 2] ]
  else if i = 1 ∧ j = 2 then
    ![ ![1 / 2, 1 / 2, 0],
       ![0,     0,     1],
       ![1 / 2, 1 / 2, 0] ]
  else if i = 2 ∧ j = 0 then
    ![ ![0, 1 / 2, 1 / 2],
       ![0, 1 / 2, 1 / 2],
       ![1, 0,     0    ] ]
  else
    ![ ![0,     0,     1],
       ![1 / 2, 1 / 2, 0],
       ![1 / 2, 1 / 2, 0] ]

/-- Open-model `3 × 3` primitive blocks (strictly substochastic at `(0, 1)`) for Note 2. -/
@[nolint defsWithUnderscore]
noncomputable def erratum2OpenBlocks (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 ∧ j = 1 then
    ![ ![0,     1, 0    ],
       ![1 / 4, 0, 1 / 2],
       ![1 / 4, 0, 1 / 2] ]
  else erratum2ClosedBlocks i j

private lemma erratum2Weights_mem_colStochastic :
    erratum2Weights ∈ colStochastic ℝ (Fin 3) := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [erratum2Weights]
  · fin_cases j <;> simp [Fin.sum_univ_three, erratum2Weights]; norm_num

private lemma outRoots_erratum2Weights :
    outRoots erratum2Weights.supportDigraph = Set.univ := by
  have h01 : erratum2Weights.supportDigraph.Adj 0 1 := by
    rw [Matrix.supportDigraph_adj]; simp [erratum2Weights]
  have h02 : erratum2Weights.supportDigraph.Adj 0 2 := by
    rw [Matrix.supportDigraph_adj]; simp [erratum2Weights]
  have h12 : erratum2Weights.supportDigraph.Adj 1 2 := by
    rw [Matrix.supportDigraph_adj]; simp [erratum2Weights]
  have h20 : erratum2Weights.supportDigraph.Adj 2 0 := by
    rw [Matrix.supportDigraph_adj]; simp [erratum2Weights]
  ext u
  simp only [mem_outRoots_iff, Set.mem_univ, iff_true]
  intro v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h02
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact .refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact .refl

private lemma erratum2Weights_assumptionOne : AssumptionOne erratum2Weights := by
  rw [assumptionOne_def]
  refine ⟨erratum2Weights_mem_colStochastic, ?_, ?_⟩
  · rw [outRoots_erratum2Weights]; exact ⟨0, trivial⟩
  · intro instF
    let B := Matrix.submatrixClass erratum2Weights (outRoots erratum2Weights.supportDigraph)
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦
      nonneg_of_mem_colStochastic erratum2Weights_mem_colStochastic
    have h0' : (0 : Fin 3) ∈ outRoots erratum2Weights.supportDigraph := by
      rw [outRoots_erratum2Weights]; trivial
    have h1' : (1 : Fin 3) ∈ outRoots erratum2Weights.supportDigraph := by
      rw [outRoots_erratum2Weights]; trivial
    have h2' : (2 : Fin 3) ∈ outRoots erratum2Weights.supportDigraph := by
      rw [outRoots_erratum2Weights]; trivial
    have h01_pos : 0 < B ⟨0, h0'⟩ ⟨1, h1'⟩ := by
      dsimp only [B]; rw [Matrix.submatrixClass_apply]; simp [erratum2Weights]
    have h02_pos : 0 < B ⟨0, h0'⟩ ⟨2, h2'⟩ := by
      dsimp only [B]; rw [Matrix.submatrixClass_apply]; simp [erratum2Weights]
    have h12_pos : 0 < B ⟨1, h1'⟩ ⟨2, h2'⟩ := by
      dsimp only [B]; rw [Matrix.submatrixClass_apply]; simp [erratum2Weights]
    have h20_pos : 0 < B ⟨2, h2'⟩ ⟨0, h0'⟩ := by
      dsimp only [B]; rw [Matrix.submatrixClass_apply]; simp [erratum2Weights]
    have hB_irr : B.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hB_nn]
      have a01 : B.supportDigraph.Adj ⟨0, h0'⟩ ⟨1, h1'⟩ :=
        (Matrix.supportDigraph_adj B _ _).mpr h01_pos
      have a02 : B.supportDigraph.Adj ⟨0, h0'⟩ ⟨2, h2'⟩ :=
        (Matrix.supportDigraph_adj B _ _).mpr h02_pos
      have a12 : B.supportDigraph.Adj ⟨1, h1'⟩ ⟨2, h2'⟩ :=
        (Matrix.supportDigraph_adj B _ _).mpr h12_pos
      have a20 : B.supportDigraph.Adj ⟨2, h2'⟩ ⟨0, h0'⟩ :=
        (Matrix.supportDigraph_adj B _ _).mpr h20_pos
      refine ⟨fun ⟨u, _⟩ ⟨v, _⟩ ↦ ?_, fun ⟨u, _⟩ ↦ ?_⟩
      · fin_cases u <;> fin_cases v
        · exact .refl
        · exact Relation.ReflTransGen.single a01
        · exact Relation.ReflTransGen.single a02
        · exact (Relation.ReflTransGen.single a12).tail a20
        · exact .refl
        · exact Relation.ReflTransGen.single a12
        · exact Relation.ReflTransGen.single a20
        · exact (Relation.ReflTransGen.single a20).tail a01
        · exact .refl
      · fin_cases u
        · exact ⟨⟨1, h1'⟩, a01⟩
        · exact ⟨⟨2, h2'⟩, a12⟩
        · exact ⟨⟨0, h0'⟩, a20⟩
    rw [isAperiodic_def]
    refine ⟨hB_irr, ?_⟩
    let i₀ : outRoots erratum2Weights.supportDigraph := ⟨0, h0'⟩
    rw [Matrix.matrixPeriod_eq_statePeriod hB_irr i₀]
    refine Nat.dvd_antisymm ?_ (one_dvd _)
    have hpow2 : 0 < (B ^ 2) i₀ i₀ := by
      rw [pow_two, Matrix.mul_apply]
      exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hB_nn _ m) (hB_nn m _))
        ⟨⟨2, h2'⟩, Finset.mem_univ _, mul_pos h02_pos h20_pos⟩
    have hpow2_02 : 0 < (B ^ 2) i₀ ⟨2, h2'⟩ := by
      rw [pow_two, Matrix.mul_apply]
      exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hB_nn _ m) (hB_nn m _))
        ⟨⟨1, h1'⟩, Finset.mem_univ _, mul_pos h01_pos h12_pos⟩
    have hpow3 : 0 < (B ^ 3) i₀ i₀ := by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun m _ ↦ mul_nonneg (pow_apply_nonneg hB_nn 2 i₀ m) (hB_nn m i₀))
        ⟨⟨2, h2'⟩, Finset.mem_univ _, mul_pos hpow2_02 h20_pos⟩
    have hd2 := Matrix.statePeriod_dvd_of_pow_pos (by norm_num) hpow2
    have hd3 := Matrix.statePeriod_dvd_of_pow_pos (by norm_num) hpow3
    simpa using Nat.dvd_gcd hd2 hd3

private lemma erratum2_primitive_of_entries {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hnn : ∀ p q, 0 ≤ M p q)
    (hsc : ∀ p q : Fin 3, Relation.ReflTransGen M.supportDigraph.Adj p q)
    (h1 : ∃ p : Fin 3, 0 < M p p) : M.IsPrimitive := by
  classical
  have hex : ∀ p : Fin 3, ∃ q : Fin 3, 0 < M p q := fun p ↦ by
    by_contra hall; push Not at hall
    obtain ⟨q, hne⟩ : ∃ q : Fin 3, p ≠ q := by
      fin_cases p
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have hwalk := hsc p q
    rcases Relation.ReflTransGen.cases_head hwalk with heq | ⟨r, hpr, _⟩
    · exact hne heq
    · have hlt : M p r ≤ 0 := hall r
      have hadj : 0 < M p r := (Matrix.supportDigraph_adj M p r).mp hpr
      linarith
  have hirr : M.IsIrreducible :=
    (Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hnn).mpr
      ⟨hsc, hex⟩
  rw [Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one]
  refine ⟨hirr, ?_⟩
  obtain ⟨p₀, hp₀⟩ := h1
  rw [Matrix.matrixPeriod_eq_statePeriod hirr p₀]
  exact Nat.dvd_one.mp (Matrix.statePeriod_dvd_of_pow_pos (le_refl 1) (by simpa using hp₀))

private lemma erratum2ClosedBlocks_assumptionTwo :
    AssumptionTwo erratum2Weights erratum2ClosedBlocks := by
  rw [assumptionTwo_def]
  intro i j _
  have hsc_01 : ∀ p q : Fin 3,
      Relation.ReflTransGen (erratum2ClosedBlocks 0 1).supportDigraph.Adj p q := by
    have h01 : (erratum2ClosedBlocks 0 1).supportDigraph.Adj 0 1 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h10 : (erratum2ClosedBlocks 0 1).supportDigraph.Adj 1 0 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h12 : (erratum2ClosedBlocks 0 1).supportDigraph.Adj 1 2 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h20 : (erratum2ClosedBlocks 0 1).supportDigraph.Adj 2 0 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    intro p q; fin_cases p <;> fin_cases q
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact Relation.ReflTransGen.single h10
    · exact .refl
    · exact Relation.ReflTransGen.single h12
    · exact Relation.ReflTransGen.single h20
    · exact (Relation.ReflTransGen.single h20).tail h01
    · exact .refl
  have hsc_12 : ∀ p q : Fin 3,
      Relation.ReflTransGen (erratum2ClosedBlocks 1 2).supportDigraph.Adj p q := by
    have h01 : (erratum2ClosedBlocks 1 2).supportDigraph.Adj 0 1 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h12 : (erratum2ClosedBlocks 1 2).supportDigraph.Adj 1 2 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h20 : (erratum2ClosedBlocks 1 2).supportDigraph.Adj 2 0 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h21 : (erratum2ClosedBlocks 1 2).supportDigraph.Adj 2 1 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    intro p q; fin_cases p <;> fin_cases q
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact (Relation.ReflTransGen.single h12).tail h20
    · exact .refl
    · exact Relation.ReflTransGen.single h12
    · exact Relation.ReflTransGen.single h20
    · exact Relation.ReflTransGen.single h21
    · exact .refl
  have hsc_20 : ∀ p q : Fin 3,
      Relation.ReflTransGen (erratum2ClosedBlocks 2 0).supportDigraph.Adj p q := by
    have h01 : (erratum2ClosedBlocks 2 0).supportDigraph.Adj 0 1 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h02 : (erratum2ClosedBlocks 2 0).supportDigraph.Adj 0 2 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h12 : (erratum2ClosedBlocks 2 0).supportDigraph.Adj 1 2 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h20 : (erratum2ClosedBlocks 2 0).supportDigraph.Adj 2 0 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    intro p q; fin_cases p <;> fin_cases q
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h02
    · exact (Relation.ReflTransGen.single h12).tail h20
    · exact .refl
    · exact Relation.ReflTransGen.single h12
    · exact Relation.ReflTransGen.single h20
    · exact (Relation.ReflTransGen.single h20).tail h01
    · exact .refl
  have hsc_other : ∀ p q : Fin 3,
      Relation.ReflTransGen (erratum2ClosedBlocks 0 2).supportDigraph.Adj p q := by
    have h02 : (erratum2ClosedBlocks 0 2).supportDigraph.Adj 0 2 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h10 : (erratum2ClosedBlocks 0 2).supportDigraph.Adj 1 0 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h20 : (erratum2ClosedBlocks 0 2).supportDigraph.Adj 2 0 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    have h21 : (erratum2ClosedBlocks 0 2).supportDigraph.Adj 2 1 := by
      rw [Matrix.supportDigraph_adj]; simp [erratum2ClosedBlocks]
    intro p q; fin_cases p <;> fin_cases q
    · exact .refl
    · exact (Relation.ReflTransGen.single h02).tail h21
    · exact Relation.ReflTransGen.single h02
    · exact Relation.ReflTransGen.single h10
    · exact .refl
    · exact (Relation.ReflTransGen.single h10).tail h02
    · exact Relation.ReflTransGen.single h20
    · exact Relation.ReflTransGen.single h21
    · exact .refl
  fin_cases i <;> fin_cases j
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        (by simpa [erratum2ClosedBlocks] using hsc_other) ⟨1, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        hsc_01 ⟨2, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        hsc_other ⟨1, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        (by simpa [erratum2ClosedBlocks] using hsc_other) ⟨1, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        (by simpa [erratum2ClosedBlocks] using hsc_other) ⟨1, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        hsc_12 ⟨0, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        hsc_20 ⟨1, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        (by simpa [erratum2ClosedBlocks] using hsc_other) ⟨1, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩
  · exact ⟨erratum2_primitive_of_entries
        (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks])
        (by simpa [erratum2ClosedBlocks] using hsc_other) ⟨1, by simp [erratum2ClosedBlocks]⟩,
      fun q ↦ by fin_cases q <;> simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num⟩

/-- **Note 2 closed-model counterexample (`draft.tex` Lemma 4 & Theorem 1)**:
`erratum2Weights` and `erratum2ClosedBlocks` satisfy `AssumptionOne`, `AssumptionTwo`, and
`ClosedModelHyp` (without `HasOutRootSelfLoop`), yet `(aggMatrix ... )ᵀ.supportDigraph` has empty
in-root set (since `{(0, 0), (1, 1), (2, 2)}` is decoupled from the other `6` vertices). -/
theorem erratum2_closed_without_selfLoop :
    AssumptionOne erratum2Weights ∧
    AssumptionTwo erratum2Weights erratum2ClosedBlocks ∧
    ClosedModelHyp erratum2Weights erratum2ClosedBlocks 0 ∧
    inRoots (aggMatrix erratum2Weights erratum2ClosedBlocks)ᵀ.supportDigraph = ∅ := by
  refine ⟨erratum2Weights_assumptionOne, erratum2ClosedBlocks_assumptionTwo, ?_, ?_⟩
  · rw [closedModelHyp_def]
    refine ⟨fun i j _ ↦ ?_, rfl⟩
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun p q ↦ ?_, fun q ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> simp [erratum2ClosedBlocks]
    · fin_cases i <;> fin_cases j <;> fin_cases q <;>
        simp [Fin.sum_univ_three, erratum2ClosedBlocks] <;> norm_num
  · ext ip
    simp only [Set.mem_empty_iff_false, iff_false, mem_inRoots_iff, not_forall]
    have hadj_imp : ∀ b c : Fin 3 × Fin 3,
        (aggMatrix erratum2Weights erratum2ClosedBlocks)ᵀ.supportDigraph.Adj b c →
        (b.1 = b.2 ↔ c.1 = c.2) := by
      intro ⟨bi, bp⟩ ⟨ci, cp⟩ hbc
      have hpos : 0 < erratum2Weights ci bi * erratum2ClosedBlocks ci bi cp bp := by
        simpa [Matrix.supportDigraph_adj, Matrix.transpose_apply, aggMatrix_apply] using hbc
      fin_cases bi <;> fin_cases ci <;> fin_cases bp <;> fin_cases cp <;>
        simp [erratum2Weights, erratum2ClosedBlocks] at hpos ⊢
    have hwalk_eq : ∀ u v : Fin 3 × Fin 3,
        Relation.ReflTransGen
          (aggMatrix erratum2Weights erratum2ClosedBlocks)ᵀ.supportDigraph.Adj u v →
        (u.1 = u.2 ↔ v.1 = v.2) := by
      intro u v huv
      induction huv with
      | refl => exact Iff.rfl
      | @tail b c _ hbc ih => exact ih.trans (hadj_imp b c hbc)
    by_cases hip : ip.1 = ip.2
    · refine ⟨(0, 1), fun hwalk ↦ ?_⟩
      exact (by decide : (0 : Fin 3) ≠ 1) ((hwalk_eq (0, 1) ip hwalk).mpr hip)
    · refine ⟨(0, 0), fun hwalk ↦ ?_⟩
      exact hip ((hwalk_eq (0, 0) ip hwalk).mp rfl)

/-- **Note 2 open-model counterexample (`draft.tex` Lemma 5 & Theorem 2)**:
With `erratum2Weights` and `erratum2OpenBlocks` (strictly column-substochastic on `(0, 1)` inside
the out-root subgraph), `AssumptionOne`, `AssumptionTwo`, and `OpenModelHyp` all hold (without
`HasOutRootSelfLoop`), yet `1 - aggMatrix erratum2Weights erratum2OpenBlocks` fails to be
invertible because `γ` supported on `{(0, 0), (1, 1), (2, 2)}` is in the kernel of `1 - Ā`. -/
theorem erratum2_open_without_selfLoop :
    AssumptionOne erratum2Weights ∧
    AssumptionTwo erratum2Weights erratum2OpenBlocks ∧
    OpenModelHyp erratum2Weights erratum2OpenBlocks (fun _ ↦ 1) ∧
    ¬ IsUnit ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) -
      aggMatrix erratum2Weights erratum2OpenBlocks) := by
  refine ⟨erratum2Weights_assumptionOne, ?_, ?_, ?_⟩
  · rw [assumptionTwo_def]
    intro i j hij
    by_cases h01 : i = 0 ∧ j = 1
    · rcases h01 with ⟨rfl, rfl⟩
      have hsc_01 : ∀ p q : Fin 3,
          Relation.ReflTransGen (erratum2OpenBlocks 0 1).supportDigraph.Adj p q := by
        have h01' : (erratum2OpenBlocks 0 1).supportDigraph.Adj 0 1 := by
          rw [Matrix.supportDigraph_adj]; simp [erratum2OpenBlocks]
        have h10 : (erratum2OpenBlocks 0 1).supportDigraph.Adj 1 0 := by
          rw [Matrix.supportDigraph_adj]; simp [erratum2OpenBlocks]
        have h12 : (erratum2OpenBlocks 0 1).supportDigraph.Adj 1 2 := by
          rw [Matrix.supportDigraph_adj]; simp [erratum2OpenBlocks]
        have h20 : (erratum2OpenBlocks 0 1).supportDigraph.Adj 2 0 := by
          rw [Matrix.supportDigraph_adj]; simp [erratum2OpenBlocks]
        intro p q; fin_cases p <;> fin_cases q
        · exact .refl
        · exact Relation.ReflTransGen.single h01'
        · exact (Relation.ReflTransGen.single h01').tail h12
        · exact Relation.ReflTransGen.single h10
        · exact .refl
        · exact Relation.ReflTransGen.single h12
        · exact Relation.ReflTransGen.single h20
        · exact (Relation.ReflTransGen.single h20).tail h01'
        · exact .refl
      refine ⟨erratum2_primitive_of_entries
          (fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2OpenBlocks])
          hsc_01 ⟨2, by simp [erratum2OpenBlocks]⟩, fun q ↦ ?_⟩
      fin_cases q <;> simp [Fin.sum_univ_three, erratum2OpenBlocks] <;> norm_num
    · have heq : erratum2OpenBlocks i j = erratum2ClosedBlocks i j := by
        simp [erratum2OpenBlocks, h01]
      rw [heq]
      exact (assumptionTwo_def _ _).mp erratum2ClosedBlocks_assumptionTwo i j hij
  · rw [openModelHyp_def]
    refine ⟨⟨0, by rw [outRoots_erratum2Weights]; trivial,
        1, by rw [outRoots_erratum2Weights]; trivial, by simp [erratum2Weights],
        (isStrictlyColSubstochastic_def _).mpr
          ⟨(isColSubstochastic_def _).mpr
            ⟨fun p q ↦ by fin_cases p <;> fin_cases q <;> simp [erratum2OpenBlocks],
             fun q ↦ by
               fin_cases q <;> simp [Fin.sum_univ_three, erratum2OpenBlocks] <;> norm_num⟩,
           ⟨0, by simp [Fin.sum_univ_three, erratum2OpenBlocks]; norm_num⟩⟩⟩, ?_⟩
    intro h0
    have hval := congrFun h0 (0, 0)
    norm_num at hval
  · intro hu
    let γ : Fin 3 × Fin 3 → ℝ := fun ip ↦
      if ip = (0, 0) then 2 else if ip = (1, 1) then 1 else if ip = (2, 2) then 2 else 0
    have hker : ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) -
        aggMatrix erratum2Weights erratum2OpenBlocks) *ᵥ γ = 0 := by
      ext ⟨i, p⟩
      simp only [Pi.zero_apply, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Matrix.sub_apply, Matrix.one_apply, aggMatrix_apply]
      fin_cases i <;> fin_cases p <;>
        simp [γ, erratum2Weights, erratum2OpenBlocks, erratum2ClosedBlocks] ; norm_num
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hmul := Matrix.nonsing_inv_mul _ hdet
    have hγ0 : γ = 0 := by
      calc γ = ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) -
            aggMatrix erratum2Weights erratum2OpenBlocks)⁻¹ *ᵥ
            (((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) -
              aggMatrix erratum2Weights erratum2OpenBlocks) *ᵥ γ) := by
            simp only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    have hval := congrFun hγ0 (0, 0)
    simp [γ] at hval

/-- **Note 3 counterexample (`draft.tex` Remark 1, Section II-B)**:
For `A = Matrix.of ![![1, 0], ![0, 1]] ∈ colStochastic ℝ (Fin 2)` and `m = 1 / 2`, the diagonal
perturbation `B_diag = (1 - m) • A + (m / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)` has zero
off-diagonal entry `B_diag 0 1 = 0` and column sum `3 / 4 ≠ 1`, refuting `draft.tex`'s claim that
`(1 - m) A_{ij} + (m / d) I_d` is a positive column-stochastic matrix. -/
theorem erratum3_diagonal_damping_not_positive :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let B_diag : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 - (1 / 2 : ℝ)) • A + ((1 / 2 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    A ∈ colStochastic ℝ (Fin 2) ∧ B_diag 0 1 = 0 ∧ B_diag 0 0 = 3 / 4 ∧
      ∑ p : Fin 2, B_diag p 0 = 3 / 4 := by
  intro A B_diag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A]
    · fin_cases j <;> simp [Fin.sum_univ_two, A]
  · simp [B_diag, A]
  · simp [B_diag, A]; norm_num
  · simp [B_diag, A, Fin.sum_univ_two]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2412_13564
