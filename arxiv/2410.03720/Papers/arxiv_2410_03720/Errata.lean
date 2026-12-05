module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03720.InteriorPoint
public import Papers.arxiv_2410_03720.NeighborhoodOptimization
public import Papers.arxiv_2410_03720.UniEGNN

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies

Formal counterexamples and verified repairs for mathematical discrepancies in `arXiv:2410.03720v1`
(`main.tex`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.03720».erratum_steplength_unbounded_and_exits_interior`: unboundedness of
  literal `qpProductStepSet` and exit from `IsInterior` vs. `qpPositivityStep` (`main.tex:731`,
  `852`, `856`).
- `Papers.«arxiv-2410.03720».erratum_sparse_vrh_no_uniform_uniEGNNNet_ipm`: impossibility of
  uniform `UniEGNNNet` IPM step simulation on sparse `varRelHypergraph` for isolated zero-row
  constraints (`main.tex:207-215`, `261`, `266`, `808-871`).
- `Papers.«arxiv-2410.03720».erratum_innerCG_missing_inv_main_tex_814_820`: missing primal
  inverse `(X⁻¹ Z + Q)⁻¹`, `X` vs. `X⁻¹` factor, and Schur RHS signs in `main.tex:814, 820`.
- `Papers.«arxiv-2410.03720».erratum_symNewton_slack_recovery_main_tex_577`: inverted `W⁻¹ Y`
  ratio vs. `W Y⁻¹` in `main.tex:577`.
- `Papers.«arxiv-2410.03720».erratum_qp_constraint_sign_main_tex_627`: reversed `A_j x ≤ b_j`
  inequality vs. `A x ≥ b` in `main.tex:627` (and fidelity of `QPInstance.toQCQP` on `![1]`).
- `Papers.«arxiv-2410.03720».erratum_altPrimalRhs_main_tex_719`: `-Qᵀ y` vs. `-Aᵀ y` in Eq. (24)
  (`main.tex:719`).
- `Papers.«arxiv-2410.03720».erratum_ipm_permuted_direction_main_tex_725`: mismatched direction
  permutation `(Δx, Δy, Δz, Δw)` vs. `(x, w, y, z)` in `main.tex:725, 738, 785`.
- `Papers.«arxiv-2410.03720».erratum_qmkp_unsummmed_constraint_main_tex_891`: missing item sum
  in QMKP knapsack constraint (`main.tex:891`).
- `Papers.«arxiv-2410.03720».erratum_acp_nat_floor_div_zero_main_tex_1264`: `totalVarIncidences /
  s_max = 0` vs. nonempty `QCQP.acpPartition` in Algorithm `\ref{alg:neighborhood_partition}`
  (`main.tex:1258, 1264, 1271, 1277`).
- `Papers.«arxiv-2410.03720».erratum_lemmaCG_thmIPM_omitted_hypotheses_main_tex_261_266`:
  counterexamples establishing necessity of `I.Q.PosSemidef`, `I.Q.IsSymm`, and `it₀.IsInterior`
  omitted from Lemma `\ref{lemma:CG}` and Theorem `\ref{theorem:UniEGNN_IPM}` (`main.tex:261, 266`).
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix Optimization.InteriorPoint
open scoped Hypergraph

private lemma finOne_mulVec_zero {M : Matrix (Fin 1) (Fin 1) ℝ} {v : Fin 1 → ℝ} :
    (M *ᵥ v) 0 = M 0 0 * v 0 := by
  simp [Matrix.mulVec, dotProduct]

private lemma posSemidef_singleton_one : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v ↦ ?_⟩
  simpa [dotProduct, mulVec] using mul_self_nonneg (v 0)

private lemma isInterior_singleton {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) : (⟨![x], ![y], ![z], ![w]⟩ : QPIterate 1 1).IsInterior :=
  QPIterate.isInterior_iff.mpr
    ⟨fun i ↦ by fin_cases i; simpa using hx, fun j ↦ by fin_cases j; simpa using hy,
     fun i ↦ by fin_cases i; simpa using hz, fun j ↦ by fin_cases j; simpa using hw⟩

/-- Counterexample for Eq. `\ref{eq:practical-steplength-rule}` (`main.tex:731, 852, 856`):
there exists a `1 × 1` convex `QPInstance` (`I.Q.PosSemidef`) and strictly interior `it` with
`μ = qpBarrierMu it` whose Newton direction `(dx, dy, dz, dw)` satisfies
`Set.Ici 8 ⊆ qpProductStepSet it dx dy dz dw` (so `\max` does not exist), and `α = 10` in
`qpProductStepSet` pushes `x + 0.99 α dx` and `z + 0.99 α dz` below `0`, whereas the repaired
step `qpIPMStepWithMu I (1 / 2) (it, μ)` stays strictly interior. -/
theorem erratum_steplength_unbounded_and_exits_interior :
    ∃ (I : QPInstance 1 1) (it : QPIterate 1 1),
      I.Q.PosSemidef ∧ it.IsInterior ∧
        let μ := qpBarrierMu it
        let dy := qpCGOutput I it μ
        let dx := qpDeltaX I it μ dy
        let dz := qpDeltaZ it μ dx
        let dw := qpDeltaW it μ dy
        Set.Ici (8 : ℝ) ⊆ qpProductStepSet it dx dy dz dw ∧
          ¬ BddAbove (qpProductStepSet it dx dy dz dw) ∧
          ((10 : ℝ) ∈ qpProductStepSet it dx dy dz dw ∧
            it.x 0 + (99 / 100 : ℝ) * 10 * dx 0 < 0 ∧
            it.z 0 + (99 / 100 : ℝ) * 10 * dz 0 < 0) ∧
          (qpIPMStepWithMu I (1 / 2) (it, μ)).1.IsInterior := by
  let I : QPInstance 1 1 := ⟨!![(1 : ℝ)], ![1 / 4], !![0], ![-3 / 2]⟩
  let it : QPIterate 1 1 := ⟨![2], ![1], ![2], ![1]⟩
  have hQ : I.Q.PosSemidef := posSemidef_singleton_one
  have hit : it.IsInterior := isInterior_singleton (by norm_num) one_pos (by norm_num) one_pos
  let μ := qpBarrierMu it
  have hμ : μ = 5 / 2 := by simp [μ, qpBarrierMu_apply, it, dotProduct]; norm_num
  let dy := qpCGOutput I it μ
  let dx := qpDeltaX I it μ dy
  let dz := qpDeltaZ it μ dx
  let dw := qpDeltaW it μ dy
  obtain ⟨hschur, hkkt⟩ := qpCGOutput_solves_reducedKKT hQ hit μ
  have hA0 : ∀ v : Fin 1 → ℝ, (I.A *ᵥ v) 0 = 0 := fun v ↦ by simp [I, finOne_mulVec_zero]
  have hAT0 : ∀ v : Fin 1 → ℝ, (I.Aᵀ *ᵥ v) 0 = 0 := fun v ↦ by simp [I, mulVec, dotProduct]
  have hdy0 : dy 0 = 1 := by
    have h0 := congrFun hschur 0
    rw [qpSchurMatrix_mulVec, Pi.add_apply, qpDualDiag_mulVec_apply, qpSchurRhs_apply] at h0
    simp only [hA0, zero_add, sub_zero, add_zero] at h0
    dsimp only [dy]; rw [hμ]; dsimp only [I, it]
    simp only [I, it, hμ, Matrix.cons_val_zero, div_one, one_mul] at h0
    linarith
  have hdx0 : dx 0 = -1 / 2 := by
    have h0 := congrFun (isQPReducedKKT_iff.mp hkkt).1 0
    simp only [Matrix.add_mulVec, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      ipmScalingInvDiag_def, Matrix.mulVec_diagonal, hAT0] at h0
    change -(it.z 0 / it.x 0 * dx 0 + (I.Q *ᵥ dx) 0) + 0 =
      I.c 0 - 0 - μ / it.x 0 + (I.Q *ᵥ it.x) 0 at h0
    simp only [finOne_mulVec_zero, I, it, hμ, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero] at h0
    linarith
  have hdz0 : dz 0 = -1 / 4 := by
    dsimp only [dz]; rw [qpDeltaZ_apply, hdx0]; simp [it, hμ]; norm_num
  have hdw0 : dw 0 = 1 / 2 := by
    dsimp only [dw]; rw [qpDeltaW_apply, hdy0]; simp [it, hμ]; norm_num
  have hsub : Set.Ici (8 : ℝ) ⊆ qpProductStepSet it dx dy dz dw := by
    intro α hα
    rw [Set.mem_Ici] at hα
    refine mem_qpProductStepSet_iff.mpr ⟨by linarith, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hdx0, hdz0]; simp only [it, Matrix.cons_val_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [hdy0, hdw0]; simp only [it, Matrix.cons_val_zero]
      exact mul_nonneg (by linarith) (by linarith)
  have hnb : ¬ BddAbove (qpProductStepSet it dx dy dz dw) := fun ⟨B, hB⟩ ↦ by
    have hmem : max 8 (B + 1) ∈ qpProductStepSet it dx dy dz dw := hsub (le_max_left 8 (B + 1))
    linarith [hB hmem, le_max_right 8 (B + 1)]
  refine ⟨I, it, hQ, hit, hsub, hnb, ⟨hsub (by norm_num), ?_, ?_⟩, ?_⟩
  · change it.x 0 + (99 / 100 : ℝ) * 10 * dx 0 < 0
    rw [hdx0]; simp [it]; norm_num
  · change it.z 0 + (99 / 100 : ℝ) * 10 * dz 0 < 0
    rw [hdz0]; simp [it]; norm_num
  · have hstep := (isInterior_qpIPMIter I (by norm_num : (0 : ℝ) < 1 / 2) hit 1).1
    simpa [qpIPMIter_succ, qpIPMIter_zero] using hstep

private lemma hyperedgeNeighborhood_empty_of_zero_con {n m : ℕ} (I : QPInstance n m)
    (k : Fin m) (hAk : ∀ i, I.A k i = 0) :
    hyperedgeNeighborhood (varRelHypergraph I.toQCQP) (.constraint k) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_hyperedgeNeighborhood_iff, varRelHypergraph_edgeSet, Set.mem_union] at he
  rcases he.1 with hvo | hvc
  · rw [mem_voHyperedges_iff] at hvo
    rcases hvo with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, j, _, _, rfl⟩ <;> simp at he
  · rw [mem_vcHyperedges_iff] at hvc
    rcases hvc with (⟨k', i, hne, rfl⟩ | ⟨k', i, hne, rfl⟩) | ⟨k', i, j, _, hne, rfl⟩
    · have hk' : k' = k := by simpa [eq_comm] using he.2
      subst hk'; exact hne (by simp [hAk i])
    · simp at hne
    · simp at hne

/-- Counterexample for Theorem `\ref{theorem:UniEGNN_IPM}` and Lemma `\ref{lemma:CG}` on sparse
`varRelHypergraph` (`main.tex:207-215, 261, 266, 808-871`): on `1 × 1` convex QPs whose
constraint row vanishes (`A = 0`), `.constraint 0` has empty `hyperedgeNeighborhood` in
`varRelHypergraph I.toQCQP`, so any `UniEGNNNet` maps two QPs differing only in `I.c` to the same
output vector at `.constraint 0`, whereas `qpIPMStepWithMu` produces distinct `y'` values via the
global boundary steplength `qpPositivityStep`. Also records that `main.tex:261` mismatches `.var`
nodes against `.constraint` nodes (`main.tex:808`). -/
theorem erratum_sparse_vrh_no_uniform_uniEGNNNet_ipm :
    ∃ (I₁ I₂ : QPInstance 1 1) (it : QPIterate 1 1),
      I₁.Q.PosSemidef ∧ I₂.Q.PosSemidef ∧ it.IsInterior ∧
        hyperedgeNeighborhood (varRelHypergraph I₁.toQCQP) (.constraint 0) = ∅ ∧
        hyperedgeNeighborhood (varRelHypergraph I₂.toQCQP) (.constraint 0) = ∅ ∧
        (qpIPMStepWithMu I₁ (1 / 2) (it, qpBarrierMu it)).1.y 0 ≠
          (qpIPMStepWithMu I₂ (1 / 2) (it, qpBarrierMu it)).1.y 0 ∧
        ∀ {dInV dInE d dOut : ℕ} (net : UniEGNNNet dInV dInE d dOut)
          (xV₁ xV₂ : VRHVertex 1 1 → Fin dInV → ℝ)
          (xE₁ : E(varRelHypergraph I₁.toQCQP) → Fin dInE → ℝ)
          (xE₂ : E(varRelHypergraph I₂.toQCQP) → Fin dInE → ℝ),
          xV₁ (.constraint 0) = xV₂ (.constraint 0) →
          net.run (varRelHypergraph I₁.toQCQP) xV₁ xE₁ (.constraint 0) =
            net.run (varRelHypergraph I₂.toQCQP) xV₂ xE₂ (.constraint 0) := by
  let I₁ : QPInstance 1 1 := ⟨!![(1 : ℝ)], ![0], !![0], ![0]⟩
  let I₂ : QPInstance 1 1 := ⟨!![(1 : ℝ)], ![4], !![0], ![0]⟩
  let it : QPIterate 1 1 := ⟨![2], ![1], ![2], ![1]⟩
  have hQ₁ : I₁.Q.PosSemidef := posSemidef_singleton_one
  have hQ₂ : I₂.Q.PosSemidef := posSemidef_singleton_one
  have hit : it.IsInterior := isInterior_singleton (by norm_num) one_pos (by norm_num) one_pos
  have hE₁ : hyperedgeNeighborhood (varRelHypergraph I₁.toQCQP) (.constraint 0) = ∅ :=
    hyperedgeNeighborhood_empty_of_zero_con I₁ 0 fun i ↦ by fin_cases i; rfl
  have hE₂ : hyperedgeNeighborhood (varRelHypergraph I₂.toQCQP) (.constraint 0) = ∅ :=
    hyperedgeNeighborhood_empty_of_zero_con I₂ 0 fun i ↦ by fin_cases i; rfl
  let μ := qpBarrierMu it
  have hμ : μ = 5 / 2 := by simp [μ, qpBarrierMu_apply, it, dotProduct]; norm_num
  have solve_one : ∀ (cVal : ℝ) (I : QPInstance 1 1),
      I = ⟨!![(1 : ℝ)], ![cVal], !![0], ![0]⟩ → I.Q.PosSemidef →
      let dy := qpCGOutput I it μ
      let dx := qpDeltaX I it μ dy
      let dz := qpDeltaZ it μ dx
      let dw := qpDeltaW it μ dy
      dy 0 = 5 / 2 ∧ dw 0 = -1 ∧ dx 0 = (cVal + 3 / 4) / (-2) ∧
        dz 0 = (-3 / 4 - (cVal + 3 / 4) / (-2)) := by
    intro cVal I hI hQI
    subst hI
    obtain ⟨hschur, hkkt⟩ := qpCGOutput_solves_reducedKKT hQI hit μ
    have hA0 : ∀ v : Fin 1 → ℝ, ((!![(0 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) 0 = 0 :=
      fun v ↦ by simp [finOne_mulVec_zero]
    have hAT0 : ∀ v : Fin 1 → ℝ, ((!![(0 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ v) 0 = 0 :=
      fun v ↦ by simp [mulVec, dotProduct]
    have hdy0 : qpCGOutput ⟨!![(1 : ℝ)], ![cVal], !![0], ![0]⟩ it μ 0 = 5 / 2 := by
      have h0 := congrFun hschur 0
      rw [qpSchurMatrix_mulVec, Pi.add_apply, qpDualDiag_mulVec_apply, qpSchurRhs_apply] at h0
      simp only [hA0, zero_add, add_zero] at h0
      simp only [it, hμ, Matrix.cons_val_zero, div_one, one_mul, zero_sub] at h0
      rw [hμ]; dsimp only [it]; linarith
    have hdx0 : qpDeltaX ⟨!![(1 : ℝ)], ![cVal], !![0], ![0]⟩ it μ
        (qpCGOutput ⟨!![(1 : ℝ)], ![cVal], !![0], ![0]⟩ it μ) 0 = (cVal + 3 / 4) / (-2) := by
      have h0 := congrFun (isQPReducedKKT_iff.mp hkkt).1 0
      simp only [Matrix.add_mulVec, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
        ipmScalingInvDiag_def, Matrix.mulVec_diagonal, hAT0] at h0
      simp only [finOne_mulVec_zero, it, hμ, Matrix.cons_val_zero, Matrix.of_apply,
        Matrix.cons_val', one_mul, add_zero] at h0
      rw [hμ]; dsimp only [it]; linarith
    have hdz0 : qpDeltaZ it μ (qpDeltaX ⟨!![(1 : ℝ)], ![cVal], !![0], ![0]⟩ it μ
        (qpCGOutput ⟨!![(1 : ℝ)], ![cVal], !![0], ![0]⟩ it μ)) 0 =
        -3 / 4 - (cVal + 3 / 4) / (-2) := by
      rw [qpDeltaZ_apply, hdx0]; simp [it, hμ]; ring
    have hdw0 : qpDeltaW it μ (qpCGOutput ⟨!![(1 : ℝ)], ![cVal], !![0], ![0]⟩ it μ) 0 = -1 := by
      rw [qpDeltaW_apply, hdy0]; simp [it, hμ]
    exact ⟨hdy0, hdw0, hdx0, hdz0⟩
  obtain ⟨hdy₁, hdw₁, hdx₁, hdz₁⟩ := solve_one 0 I₁ rfl hQ₁
  obtain ⟨hdy₂, hdw₂, hdx₂, hdz₂⟩ := solve_one 4 I₂ rfl hQ₂
  have hy₁ : (qpIPMStepWithMu I₁ (1 / 2) (it, μ)).1.y 0 = 1 + (99 / 100 : ℝ) * (5 / 2) := by
    have hstep1 : qpPositivityStep it (qpDeltaX I₁ it μ (qpCGOutput I₁ it μ)) (qpCGOutput I₁ it μ)
        (qpDeltaZ it μ (qpDeltaX I₁ it μ (qpCGOutput I₁ it μ)))
        (qpDeltaW it μ (qpCGOutput I₁ it μ)) = 1 := by
      rw [qpPositivityStep_eq_min_inf' Finset.univ_nonempty Finset.univ_nonempty]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.inf'_singleton,
        varNodeStep_apply, conNodeStep_apply, it, hdx₁, hdz₁, hdy₁, hdw₁, Matrix.cons_val_zero,
        coordBoundaryStep_def]
      norm_num
    simp only [qpIPMStepWithMu_fst_y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstep1, hdy₁, it,
      Matrix.cons_val_zero, mul_one]
  have hy₂ : (qpIPMStepWithMu I₂ (1 / 2) (it, μ)).1.y 0 =
      1 + (99 / 100 : ℝ) * (16 / 19) * (5 / 2) := by
    have hstep2 : qpPositivityStep it (qpDeltaX I₂ it μ (qpCGOutput I₂ it μ)) (qpCGOutput I₂ it μ)
        (qpDeltaZ it μ (qpDeltaX I₂ it μ (qpCGOutput I₂ it μ)))
        (qpDeltaW it μ (qpCGOutput I₂ it μ)) = 16 / 19 := by
      rw [qpPositivityStep_eq_min_inf' Finset.univ_nonempty Finset.univ_nonempty]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.inf'_singleton,
        varNodeStep_apply, conNodeStep_apply, it, hdx₂, hdz₂, hdy₂, hdw₂, Matrix.cons_val_zero,
        coordBoundaryStep_def]
      norm_num
    simp only [qpIPMStepWithMu_fst_y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstep2, hdy₂, it,
      Matrix.cons_val_zero]
  refine ⟨I₁, I₂, it, hQ₁, hQ₂, hit, hE₁, hE₂, ?_, fun net xV₁ xV₂ xE₁ xE₂ hx ↦
    net.run_eq_of_hyperedgeNeighborhood_eq_empty xE₁ xE₂ hE₁ hE₂ hx⟩
  rw [hy₁, hy₂]; norm_num

/-- Counterexample for `main.tex:814, 820` (proof of Lemma `\ref{lemma:CG}`): replacing
`(X⁻¹ Z + Q)⁻¹` by `X⁻¹ Z + Q`, `μ X⁻¹ e` by `μ X e`, and `+ μ Y⁻¹ e` by `- μ Y⁻¹ e` gives
wrong `h₆`, `p`, and `(X⁻¹ Z + Q)⁻¹ Aᵀ p` values on a `1 × 1` convex QP. -/
theorem erratum_innerCG_missing_inv_main_tex_814_820 :
    ∃ (I : QPInstance 1 1) (it : QPIterate 1 1) (p : Fin 1 → ℝ),
      I.Q.PosSemidef ∧ it.IsInterior ∧
        let h6Lit := -it.x + qpPrimalMatrix I it *ᵥ
          (I.c - I.Aᵀ *ᵥ it.y + I.Q *ᵥ it.x - fun i ↦ (1 : ℝ) * it.x i)
        let h6Fix := -it.x + (qpPrimalMatrix I it)⁻¹ *ᵥ
          (I.c - I.Aᵀ *ᵥ it.y + I.Q *ᵥ it.x - fun i ↦ (1 : ℝ) / it.x i)
        let pLit := I.b + I.A *ᵥ h6Lit - fun j ↦ (1 : ℝ) / it.y j
        let pFix := I.b + I.A *ᵥ h6Fix + fun j ↦ (1 : ℝ) / it.y j
        h6Lit 0 ≠ h6Fix 0 ∧ pLit 0 ≠ qpSchurRhs I it 1 0 ∧ pFix = qpSchurRhs I it 1 ∧
          (qpPrimalMatrix I it *ᵥ (I.Aᵀ *ᵥ p)) 0 ≠
            ((qpPrimalMatrix I it)⁻¹ *ᵥ (I.Aᵀ *ᵥ p)) 0 := by
  let I : QPInstance 1 1 := ⟨!![(1 : ℝ)], ![0], !![1], ![0]⟩
  let it : QPIterate 1 1 := ⟨![2], ![1], ![2], ![1]⟩
  let p : Fin 1 → ℝ := ![1]
  have hQ : I.Q.PosSemidef := posSemidef_singleton_one
  have hit : it.IsInterior := isInterior_singleton (by norm_num) one_pos (by norm_num) one_pos
  have hP : qpPrimalMatrix I it = !![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [qpPrimalMatrix_apply, I, it]; norm_num
  have hPinv : (qpPrimalMatrix I it)⁻¹ = !![(1 / 2 : ℝ)] := by
    rw [hP]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hA1 : ∀ v : Fin 1 → ℝ, (I.A *ᵥ v) 0 = v 0 := fun v ↦ by simp [I, finOne_mulVec_zero]
  have hAT : ∀ v : Fin 1 → ℝ, (I.Aᵀ *ᵥ v) 0 = v 0 := fun v ↦ by simp [I, mulVec, dotProduct]
  refine ⟨I, it, p, hQ, hit, ?_, ?_, ?_, ?_⟩
  · rw [hPinv, hP]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, finOne_mulVec_zero, hAT]
    simp only [I, it, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    norm_num
  · rw [qpSchurRhs_apply, hPinv, hP]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, hA1, finOne_mulVec_zero, hAT]
    simp only [I, it, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    norm_num
  · ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Pi.add_apply, Pi.neg_apply, mulVec_add, mulVec_neg, qpSchurRhs_apply, one_div]
    have hsub : (fun i ↦ I.c i - (I.Aᵀ *ᵥ it.y) i + (I.Q *ᵥ it.x) i - (it.x i)⁻¹) =
        I.c - I.Aᵀ *ᵥ it.y + I.Q *ᵥ it.x - fun i ↦ (it.x i)⁻¹ := rfl
    rw [hsub]; ring
  · rw [hPinv, hP]
    simp only [finOne_mulVec_zero, hAT]
    simp only [p, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    norm_num

/-- Counterexample for `main.tex:577`: in the symmetrized nonlinear Newton system
(`main.tex:554, 585, 594`), `Δw = W⁻¹ Y (γ - Δy)` fails `IsNLPSymNewtonSystem` while the repaired
`Δw = W Y⁻¹ (γ - Δy)` holds (`isNLPSymNewtonSystem_iff_isNLPReducedKKT`). -/
theorem erratum_symNewton_slack_recovery_main_tex_577 :
    let H : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let jacH : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let gradF : Fin 1 → ℝ := ![1]
    let hx : Fin 1 → ℝ := ![4]
    let w : Fin 1 → ℝ := ![2]
    let y : Fin 1 → ℝ := ![1]
    let μ : ℝ := 4
    let γ : Fin 1 → ℝ := fun i ↦ μ / w i - y i
    let dx : Fin 1 → ℝ := ![0]
    let dy : Fin 1 → ℝ := ![0]
    let dwLit : Fin 1 → ℝ := fun i ↦ (y i / w i) * (γ i - dy i)
    let dwFix : Fin 1 → ℝ := fun i ↦ (w i / y i) * (γ i - dy i)
    ¬ IsNLPSymNewtonSystem H jacH gradF hx w y μ dx dwLit dy ∧
      IsNLPSymNewtonSystem H jacH gradF hx w y μ dx dwFix dy := by
  dsimp only
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h2 := (isNLPSymNewtonSystem_iff.mp h).2.1 0
    norm_num at h2
  · rw [isNLPSymNewtonSystem_iff]
    refine ⟨?_, fun i ↦ by fin_cases i; norm_num, ?_⟩
    · ext i; fin_cases i; simp
    · ext i; fin_cases i; simp; norm_num

/-- Counterexample for `main.tex:627`: `A_j x ≤ b_j` reverses the canonical inequality `A x ≥ b`
of `main.tex:617, 641`. -/
theorem erratum_qp_constraint_sign_main_tex_627 :
    let I : QPInstance 1 1 := ⟨0, 0, !![1], ![1]⟩
    let x : Fin 1 → ℝ := ![0]
    (∀ j, (I.A *ᵥ x) j ≤ I.b j) ∧ ¬ I.IsFeasible x ∧ ¬ I.toQCQP.IsContFeasible x ∧
      I.IsFeasible ![1] ∧ I.toQCQP.IsContFeasible ![1] := by
  let I : QPInstance 1 1 := ⟨0, 0, !![1], ![1]⟩
  have h1 : I.IsFeasible ![1] := QPInstance.isFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j; simp [I, finOne_mulVec_zero], fun i ↦ by fin_cases i; norm_num⟩
  refine ⟨fun j ↦ by fin_cases j; simp, fun h ↦ ?_, fun h ↦ ?_, h1,
    (QPInstance.isContFeasible_toQCQP_iff I ![1]).mpr h1⟩
  · have h0 := (QPInstance.isFeasible_iff.mp h).1 0
    simp [finOne_mulVec_zero] at h0
    norm_num at h0
  · have h0 := (QCQP.isContFeasible_iff.mp h).1 0
    simp [QCQP.evalCon_apply, Matrix.mulVec, dotProduct] at h0
    norm_num at h0

/-- Counterexample for Eq. (24) (`main.tex:719`): replacing `-Aᵀ y` with `-Qᵀ y` gives the wrong
primal RHS and fails `IsQPReducedKKT`. -/
theorem erratum_altPrimalRhs_main_tex_719 :
    let I : QPInstance 1 1 := ⟨0, 0, !![1], ![0]⟩
    let it : QPIterate 1 1 := ⟨![1], ![1], ![1], ![1]⟩
    let μ : ℝ := 1
    let rhsLit : Fin 1 → ℝ :=
      I.c - I.Qᵀ *ᵥ it.y + I.Q *ᵥ it.x - (fun i ↦ μ / it.x i) -
        I.Aᵀ *ᵥ (ipmScalingDiag it.y it.w *ᵥ (I.b - I.A *ᵥ it.x + fun j ↦ μ / it.y j))
    rhsLit ≠ qpAltPrimalRhs I it μ ∧
      ∃ dx : Fin 1 → ℝ, qpAltPrimalMatrix I it *ᵥ dx = rhsLit ∧
        ¬ IsQPReducedKKT I it μ dx (qpAltDualStep I it μ dx) := by
  let I : QPInstance 1 1 := ⟨0, 0, !![1], ![0]⟩
  let it : QPIterate 1 1 := ⟨![1], ![1], ![1], ![1]⟩
  let μ : ℝ := 1
  let rhsLit : Fin 1 → ℝ :=
    I.c - I.Qᵀ *ᵥ it.y + I.Q *ᵥ it.x - (fun i ↦ μ / it.x i) -
      I.Aᵀ *ᵥ (ipmScalingDiag it.y it.w *ᵥ (I.b - I.A *ᵥ it.x + fun j ↦ μ / it.y j))
  have hit : it.IsInterior := isInterior_singleton one_pos one_pos one_pos one_pos
  have hD : ipmScalingDiag it.y it.w = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [it]
  have hP : qpPrimalMatrix I it = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [qpPrimalMatrix_apply, I, it]
  have hAT1 : ∀ v : Fin 1 → ℝ, (I.Aᵀ *ᵥ v) 0 = v 0 := fun v ↦ by simp [I, mulVec, dotProduct]
  have hrhsLit0 : rhsLit 0 = -1 := by
    dsimp only [rhsLit]; simp only [Pi.sub_apply, Pi.add_apply, hAT1, hD, Matrix.one_mulVec]
    simp [I, it, μ, finOne_mulVec_zero]
  have hrhsTrue0 : qpAltPrimalRhs I it μ 0 = -2 := by
    rw [qpAltPrimalRhs_def]
    simp only [Pi.sub_apply, Pi.add_apply, hAT1, hD, Matrix.one_mulVec]
    simp [I, it, μ, finOne_mulVec_zero]; norm_num
  have hAltM : qpAltPrimalMatrix I it = !![(-2 : ℝ)] := by
    rw [qpAltPrimalMatrix_def, hP, hD, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp [I, Matrix.mul_apply]; norm_num
  refine ⟨fun heq ↦ by have h0 := congrFun heq 0; linarith [hrhsLit0, hrhsTrue0], ![1 / 2], ?_,
    fun hkkt ↦ ?_⟩
  · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    change (qpAltPrimalMatrix I it *ᵥ ![1 / 2]) 0 = rhsLit 0
    rw [hAltM, finOne_mulVec_zero, hrhsLit0]
    simp
  · have halt := ((isQPReducedKKT_iff_altPrimal hit μ _ _).mp hkkt).1
    have h0 := congrFun halt 0
    rw [hAltM, finOne_mulVec_zero, hrhsTrue0] at h0
    norm_num at h0

/-- Counterexample for `main.tex:725, 738, 785`: applying the permuted direction tuple
`(Δx, Δy, Δz, Δw)` to `(x, w, y, z)` (`y + α Δz`) disagrees with `qpIPMStepWithMu` (`y + α Δy`)
even on `1 × 1` `QPInstance` (`n = m = 1`) whenever `α ≠ 0`. -/
theorem erratum_ipm_permuted_direction_main_tex_725 :
    ∃ (I : QPInstance 1 1) (it : QPIterate 1 1),
      I.Q.PosSemidef ∧ it.IsInterior ∧
        let dy := qpCGOutput I it (qpBarrierMu it)
        let dx := qpDeltaX I it (qpBarrierMu it) dy
        let dz := qpDeltaZ it (qpBarrierMu it) dx
        ∀ α : ℝ, α ≠ 0 → it.y 0 + α * dz 0 ≠ it.y 0 + α * dy 0 := by
  let I : QPInstance 1 1 := ⟨0, ![1], !![1], ![2]⟩
  let it : QPIterate 1 1 := ⟨![1], ![1], ![1], ![1]⟩
  have hQ : I.Q.PosSemidef := Matrix.PosSemidef.zero
  have hit : it.IsInterior := isInterior_singleton one_pos one_pos one_pos one_pos
  have hμ : qpBarrierMu it = 1 := by simp [qpBarrierMu_apply, it, dotProduct]
  have hP : qpPrimalMatrix I it = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [qpPrimalMatrix_apply, I, it]
  have hPinv : (qpPrimalMatrix I it)⁻¹ = 1 := by
    rw [hP]; exact Matrix.inv_eq_left_inv (by simp)
  have hA1 : ∀ v : Fin 1 → ℝ, (I.A *ᵥ v) 0 = v 0 := fun v ↦ by simp [I, finOne_mulVec_zero]
  have hAT1 : ∀ v : Fin 1 → ℝ, (I.Aᵀ *ᵥ v) 0 = v 0 := fun v ↦ by simp [I, mulVec, dotProduct]
  obtain ⟨hschur, hkkt⟩ := qpCGOutput_solves_reducedKKT hQ hit (qpBarrierMu it)
  have hdy0 : qpCGOutput I it (qpBarrierMu it) 0 = 1 / 2 := by
    have h0 := congrFun hschur 0
    rw [qpSchurMatrix_mulVec, Pi.add_apply, qpDualDiag_mulVec_apply, qpSchurRhs_apply] at h0
    simp only [hPinv, Matrix.one_mulVec, hA1, hAT1] at h0
    simp only [I, it, hμ, Matrix.zero_mulVec, Pi.zero_apply, Matrix.cons_val_zero, div_one,
      one_mul, add_zero] at h0
    rw [hμ]; dsimp only [it]; linarith
  have hdx0 : qpDeltaX I it (qpBarrierMu it) (qpCGOutput I it (qpBarrierMu it)) 0 = 3 / 2 := by
    have h0 := congrFun (isQPReducedKKT_iff.mp hkkt).1 0
    simp only [Matrix.add_mulVec, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      ipmScalingInvDiag_def, Matrix.mulVec_diagonal, hAT1, hdy0] at h0
    simp only [I, it, hμ, Matrix.zero_mulVec, Pi.zero_apply, Matrix.cons_val_zero, div_one,
      one_mul, add_zero] at h0
    rw [hμ]; dsimp only [it]; linarith
  have hdz0 : qpDeltaZ it (qpBarrierMu it)
      (qpDeltaX I it (qpBarrierMu it) (qpCGOutput I it (qpBarrierMu it))) 0 = -3 / 2 := by
    rw [qpDeltaZ_apply, hdx0, hμ]; simp [it]; norm_num
  refine ⟨I, it, hQ, hit, fun α hα heq ↦ hα ?_⟩
  rw [hdy0, hdz0] at heq; linarith

/-- Counterexample for `main.tex:891` (Appendix `\ref{appendix:QMKP}`): omitting `∑_{i ∈ N}` makes
`a_i^k x_i ≤ b^k` strictly weaker than the balanced QMKP knapsack constraint `∑_i a_i^k x_i ≤ b^k`.
-/
theorem erratum_qmkp_unsummmed_constraint_main_tex_891 :
    let a : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 3 / 4
    let b := qmkpBalancedRhs a
    let I := qmkpQCQP (0 : Fin 2 → ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) a b
    let x : Fin 2 → ℝ := ![1, 1]
    (∀ k i, a k i * x i ≤ b k) ∧ ¬ I.IsContFeasible x := by
  dsimp only
  refine ⟨fun k i ↦ by fin_cases k; fin_cases i <;> simp [qmkpBalancedRhs_apply], fun hc ↦ ?_⟩
  have h0 := (QCQP.isContFeasible_iff.mp hc).1 0
  simp only [qmkpQCQP_def, QCQP.evalCon_apply, Matrix.zero_mulVec, dotProduct, Fin.sum_univ_two,
    qmkpBalancedRhs_apply] at h0
  norm_num at h0

/-- Counterexample for Algorithm `\ref{alg:neighborhood_partition}` (`main.tex:1258, 1264, 1271,
1277`): floor division `I.totalVarIncidences / sMax` vanishes whenever
`0 < I.totalVarIncidences < sMax`, whereas `QCQP.acpPartition` yields a nonempty neighborhood
containing variable `0` (with ceiling `(I.totalVarIncidences + sMax - 1) / sMax = 1`) and indexes
decision variable `j` cleanly even when `i > n` (`1 < 2`). -/
theorem erratum_acp_nat_floor_div_zero_main_tex_1264 :
    let I : QCQP 1 2 :=
      ⟨.min, 0, 0, fun _ ↦ 0, fun _ _ ↦ 1, 0, fun _ ↦ ((0 : ℝ) : WithBot ℝ),
        fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩
    I.totalVarIncidences = 2 ∧
      I.totalVarIncidences / 5 = 0 ∧ (I.totalVarIncidences + 5 - 1) / 5 = 1 ∧
      (∃ B ∈ I.acpPartition [0, 1] 5, (0 : Fin 1) ∈ B ∧ B.card ≤ 5) ∧
      1 ≤ (I.acpPartition [0, 1] 5).length := by
  let I : QCQP 1 2 :=
    ⟨.min, 0, 0, fun _ ↦ 0, fun _ _ ↦ 1, 0, fun _ ↦ ((0 : ℝ) : WithBot ℝ),
      fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩
  have hcv : ∀ k : Fin 2, I.constraintVars k = Finset.univ := fun k ↦
    Finset.eq_univ_iff_forall.mpr fun j ↦ QCQP.mem_constraintVars_iff.mpr (Or.inl (by simp [I]))
  have htot : I.totalVarIncidences = 2 := by rw [QCQP.totalVarIncidences_apply]; simp [hcv]
  have hmem : (0 : Fin 1) ∈ I.constraintVars 1 := by
    rw [QCQP.mem_constraintVars_iff]; left; simp [I]
  obtain ⟨B, hB, h0B⟩ := QCQP.exists_mem_acpPartition_of_mem_constraintVars
    (by decide : (0 : ℕ) < 5) (by decide : (1 : Fin 2) ∈ [0, 1]) hmem
  exact ⟨htot, by rw [htot], by rw [htot],
    ⟨B, hB, h0B, QCQP.card_le_of_mem_acpPartition (by decide : (0 : ℕ) < 5) hB⟩,
    Nat.succ_le_of_lt (List.length_pos_of_mem hB)⟩

/-- Counterexamples demonstrating necessity of the three hypotheses omitted from Lemma
`\ref{lemma:CG}` and Theorem `\ref{theorem:UniEGNN_IPM}` (`main.tex:261, 266`):
1. `I.Q.PosSemidef`: symmetric indefinite `Q = !![-2]` on `1 × 1` QP yields `qpSchurMatrix = 0`
   (singular, not `PosDef`) and inconsistent `IsQPReducedKKT`.
2. `I.Q.IsSymm`: two skew-symmetric `2 × 1` QPs `I₁`, `I₂` have identical `varRelHypergraph`,
   `vrhInitVertexFeat`, and `vrhEdgeWeight` (so every `UniEGNNNet` maps them identically), yet
   distinct `qpCGOutput` (`1 / 3 ≠ -1`) and `Q *ᵥ ![1, 1]`.
3. `it₀.IsInterior`: on a boundary iterate (`x₀ = 0`), `IsQPLinearizedNewton` holds while
   `IsQPReducedKKT` and `qpDeltaZ` fail due to `0⁻¹` collapse. -/
theorem erratum_lemmaCG_thmIPM_omitted_hypotheses_main_tex_261_266 :
    (∃ (I : QPInstance 1 1) (it : QPIterate 1 1),
      I.Q.IsSymm ∧ ¬ I.Q.PosSemidef ∧ it.IsInterior ∧
        qpSchurMatrix I it = 0 ∧ ¬ (qpSchurMatrix I it).PosDef ∧
        ∀ dx dy, ¬ IsQPReducedKKT I it 1 dx dy) ∧
    (∃ (I₁ I₂ : QPInstance 2 1) (it : QPIterate 2 1),
      ¬ I₁.Q.IsSymm ∧ ¬ I₂.Q.IsSymm ∧ it.IsInterior ∧
        varRelHypergraph I₁.toQCQP = varRelHypergraph I₂.toQCQP ∧
        vrhInitVertexFeat I₁.toQCQP = vrhInitVertexFeat I₂.toQCQP ∧
        vrhEdgeWeight I₁.toQCQP = vrhEdgeWeight I₂.toQCQP ∧
        I₁.Q *ᵥ ![1, 1] ≠ I₂.Q *ᵥ ![1, 1] ∧
        qpCGOutput I₁ it 1 0 ≠ qpCGOutput I₂ it 1 0) ∧
    (∃ (I : QPInstance 1 1) (it₀ : QPIterate 1 1),
      I.Q.PosSemidef ∧ ¬ it₀.IsInterior ∧
        IsQPLinearizedNewton I it₀ 1 ![1] ![0] ![0] ![1] ∧
        ¬ IsQPReducedKKT I it₀ 1 ![1] ![0] ∧ (![1] : Fin 1 → ℝ) ≠ qpDeltaZ it₀ 1 ![1]) := by
  refine ⟨?_, ?_, ?_⟩
  · let I : QPInstance 1 1 := ⟨!![-2], ![0], !![1], ![0]⟩
    let it : QPIterate 1 1 := ⟨![1], ![1], ![1], ![1]⟩
    have hSymm : I.Q.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
    have hNoPSD : ¬ I.Q.PosSemidef := fun h ↦ by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 ![1]
      simp [I, dotProduct, mulVec] at hv; norm_num at hv
    have hit : it.IsInterior := isInterior_singleton one_pos one_pos one_pos one_pos
    have hP : qpPrimalMatrix I it = !![(-1 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j; simp [qpPrimalMatrix_apply, I, it]; norm_num
    have hPinv : (qpPrimalMatrix I it)⁻¹ = !![(-1 : ℝ)] := by
      rw [hP]; refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    have hS : qpSchurMatrix I it = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [qpSchurMatrix_apply, hPinv, I, it, Matrix.mul_apply]
    have hNoPD : ¬ (qpSchurMatrix I it).PosDef := fun h ↦ by
      have hv := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 (x := ![1])
        (fun h0 ↦ by have h00 := congrFun h0 0; simp at h00)
      rw [hS] at hv; simp at hv
    have hNoKKT : ∀ dx dy, ¬ IsQPReducedKKT I it 1 dx dy := fun dx dy hkkt ↦ by
      have h1 := congrFun (isQPReducedKKT_iff.mp hkkt).1 0
      have h2 := congrFun (isQPReducedKKT_iff.mp hkkt).2 0
      simp only [Matrix.add_mulVec, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
        ipmScalingInvDiag_def, mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, I, it,
        Matrix.diagonal_apply_eq, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero] at h1 h2
      linarith
    exact ⟨I, it, hSymm, hNoPSD, hit, hS, hNoPD, hNoKKT⟩
  · let I₁ : QPInstance 2 1 := ⟨!![0, 1; -1, 0], ![0, 0], !![1, 0], ![0]⟩
    let I₂ : QPInstance 2 1 := ⟨!![0, -1; 1, 0], ![0, 0], !![1, 0], ![0]⟩
    let it : QPIterate 2 1 := ⟨![1, 1], ![1], ![1, 1], ![1]⟩
    have hns₁ : ¬ I₁.Q.IsSymm := fun h ↦ by
      have h01 := h.apply 0 1; simp [I₁] at h01; norm_num at h01
    have hns₂ : ¬ I₂.Q.IsSymm := fun h ↦ by
      have h01 := h.apply 0 1; simp [I₂] at h01; norm_num at h01
    have hit : it.IsInterior := QPIterate.isInterior_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [it], fun j ↦ by fin_cases j; simp [it],
       fun i ↦ by fin_cases i <;> simp [it], fun j ↦ by fin_cases j; simp [it]⟩
    have hH : varRelHypergraph I₁.toQCQP = varRelHypergraph I₂.toQCQP := by
      rw [varRelHypergraph_def, varRelHypergraph_def]; congr 1
      ext e; simp only [Set.mem_union, mem_voHyperedges_iff, mem_vcHyperedges_iff,
        QPInstance.toQCQP_r0, QPInstance.toQCQP_Q0, QPInstance.toQCQP_Q, QPInstance.toQCQP_r,
        Matrix.smul_apply, smul_eq_mul, ne_eq, I₁, I₂]
      constructor <;> rintro (((⟨i, hnz, rfl⟩ | ⟨i, hnz, rfl⟩) | ⟨i, j, hij, hnz, rfl⟩) |
          ((⟨k, i, hnz, rfl⟩ | ⟨k, i, hnz, rfl⟩) | ⟨k, i, j, hij, hnz, rfl⟩))
      all_goals try exact Or.inl (Or.inl (Or.inl ⟨i, hnz, rfl⟩))
      all_goals try exact Or.inl (Or.inr ⟨i, j, hij, by
        fin_cases i <;> fin_cases j <;> simp_all, rfl⟩)
      all_goals try exact Or.inr (Or.inl (Or.inl ⟨k, i, hnz, rfl⟩))
      all_goals try exact Or.inr (Or.inl (Or.inr ⟨k, i, hnz, rfl⟩))
      all_goals try exact Or.inr (Or.inr ⟨k, i, j, hij, hnz, rfl⟩)
      all_goals (exfalso; fin_cases i <;> simp at hnz)
    have hV : vrhInitVertexFeat I₁.toQCQP = vrhInitVertexFeat I₂.toQCQP := by
      ext v r; cases v <;> simp [I₁, I₂]
    have hE : vrhEdgeWeight I₁.toQCQP = vrhEdgeWeight I₂.toQCQP := by
      ext e
      by_cases he : e ∈ E(varRelHypergraph I₁.toQCQP)
      · have he' := he; rw [varRelHypergraph_edgeSet, Set.mem_union] at he'
        rcases he' with hvo | hvc
        · rw [mem_voHyperedges_iff] at hvo
          rcases hvo with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, j, hij, _, rfl⟩
          · simp [I₁, I₂]
          · fin_cases i <;> simp [I₁, I₂]
          · simp only [vrhEdgeWeight_vo_bilinear _ hij, QPInstance.toQCQP_Q0,
              Matrix.smul_apply, smul_eq_mul, I₁, I₂]
            fin_cases i <;> fin_cases j <;> simp
        · rw [mem_vcHyperedges_iff] at hvc
          rcases hvc with (⟨k, i, _, rfl⟩ | ⟨k, i, _, rfl⟩) | ⟨k, i, j, hij, _, rfl⟩
          · simp [I₁, I₂]
          · simp
          · simp [vrhEdgeWeight_vc_bilinear _ k hij]
      · rw [vrhEdgeWeight_eq_zero_of_notMem he, vrhEdgeWeight_eq_zero_of_notMem (hH ▸ he)]
    have hQv : I₁.Q *ᵥ ![1, 1] ≠ I₂.Q *ᵥ ![1, 1] := fun h ↦ by
      have h0 := congrFun h 0; simp [I₁, I₂, mulVec, dotProduct] at h0; norm_num at h0
    have hP₁ : qpPrimalMatrix I₁ it = !![(1 : ℝ), 1; -1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qpPrimalMatrix_apply, I₁, it]
    have hP₁inv : (qpPrimalMatrix I₁ it)⁻¹ = !![(1 / 2 : ℝ), -(1 / 2); 1 / 2, 1 / 2] := by
      rw [hP₁]; refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      all_goals norm_num
    have hS₁ : qpSchurMatrix I₁ it = !![(3 / 2 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      simp [qpSchurMatrix_apply, hP₁inv, I₁, it, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hP₂ : qpPrimalMatrix I₂ it = !![(1 : ℝ), -1; 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qpPrimalMatrix_apply, I₂, it]
    have hP₂inv : (qpPrimalMatrix I₂ it)⁻¹ = !![(1 / 2 : ℝ), 1 / 2; -(1 / 2), 1 / 2] := by
      rw [hP₂]; refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      all_goals norm_num
    have hS₂ : qpSchurMatrix I₂ it = !![(3 / 2 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      simp [qpSchurMatrix_apply, hP₂inv, I₂, it, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hPD₃₂ : (!![(3 / 2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Fin.isValue, star_trivial,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
      nlinarith [mul_self_pos.mpr hv0]
    have hSinv : (!![(3 / 2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![(2 / 3 : ℝ)] := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    have hsolve₁ := congrFun (Matrix.mulVec_hestenesStiefelIter_x_of_card_le (hS₁ ▸ hPD₃₂)
      (qpSchurRhs I₁ it 1) 0 (by simp : Fintype.card (Fin 1) ≤ 1)).1 0
    have hsolve₂ := congrFun (Matrix.mulVec_hestenesStiefelIter_x_of_card_le (hS₂ ▸ hPD₃₂)
      (qpSchurRhs I₂ it 1) 0 (by simp : Fintype.card (Fin 1) ≤ 1)).1 0
    have hcg₁ : qpCGOutput I₁ it 1 0 = 1 / 3 := by
      rw [qpCGOutput_apply, qpCGIter_def, Matrix.hestenesStiefelNegResIter_x,
        ← WithLp.toLp_zero, hsolve₁, hS₁, hSinv]
      simp only [qpSchurRhs_apply, hP₁inv, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.isValue, I₁, it, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hcg₂ : qpCGOutput I₂ it 1 0 = -1 := by
      rw [qpCGOutput_apply, qpCGIter_def, Matrix.hestenesStiefelNegResIter_x,
        ← WithLp.toLp_zero, hsolve₂, hS₂, hSinv]
      simp only [qpSchurRhs_apply, hP₂inv, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.isValue, I₂, it, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    refine ⟨I₁, I₂, it, hns₁, hns₂, hit, hH, hV, hE, hQv, ?_⟩
    rw [hcg₁, hcg₂]; norm_num
  · let I₀ : QPInstance 1 1 := ⟨!![1], ![2], !![1], ![0]⟩
    let it₀ : QPIterate 1 1 := ⟨![0], ![1], ![1], ![1]⟩
    have hQ₀ : I₀.Q.PosSemidef := posSemidef_singleton_one
    have hnoInt : ¬ it₀.IsInterior := fun h ↦ by have hx := h.x_pos 0; simp [it₀] at hx
    have hAT1 : I₀.Aᵀ *ᵥ ![1] = ![1] := by
      ext i; fin_cases i; simp [I₀, mulVec, dotProduct]
    have hAT0 : I₀.Aᵀ *ᵥ ![0] = ![0] := by
      ext i; fin_cases i; simp [I₀, mulVec, dotProduct]
    have hNewt : IsQPLinearizedNewton I₀ it₀ 1 ![1] ![0] ![0] ![1] := by
      rw [isQPLinearizedNewton_iff]
      refine ⟨?_, ?_, fun i ↦ by fin_cases i; simp [it₀], fun j ↦ by fin_cases j; simp [it₀]⟩
      · ext i; fin_cases i; dsimp only [it₀]; rw [hAT0, hAT1]; simp [I₀]; norm_num
      · ext j; fin_cases j; simp [I₀, it₀]
    have hNoKKT : ¬ IsQPReducedKKT I₀ it₀ 1 ![1] ![0] := fun h ↦ by
      have h1 := congrFun (isQPReducedKKT_iff.mp h).1 0
      dsimp only [it₀] at h1
      rw [hAT0, hAT1] at h1
      simp [I₀, ipmScalingInvDiag_def] at h1
      norm_num at h1
    have hNoDz : (![1] : Fin 1 → ℝ) ≠ qpDeltaZ it₀ 1 ![1] := fun h ↦ by
      have h0 := congrFun h 0; simp [qpDeltaZ_apply, it₀] at h0
    exact ⟨I₀, it₀, hQ₀, hnoInt, hNewt, hNoKKT, hNoDz⟩

end Papers.arxiv_2410_03720
