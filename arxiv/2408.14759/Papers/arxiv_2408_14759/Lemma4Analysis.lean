module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14759.OnlineOptimization

/-!
# Constructive Lemma 4 Analysis and Rule-Dependent Counterexample (Section 4.1)

This module formalizes the constructive **OP2** → **OP3** feasibility analysis of Lemma 4 in
Section 4.1 of Bin Zhang (2024), `arXiv:2408.14759v1`, under standard Lean
axioms:
1. The converse Schur-complement step `eq47LMI_neg_posDef_of_ruleAttractingCond`.
2. `lemma4_exists_op3_feasible_of_common_W`: whenever **OP2** is feasible with mode-dependent
   (rule-independent) terminal matrices $W_{\imath,\hbar} = W_\imath > 0$, there explicitly exists
   a feasible solution of **OP3** with $L_{\imath,\upsilon} = W_\imath$,
   $M_{\imath,\upsilon} = (1 - \varepsilon) W_\imath$, $X = 0$, $Y = 0$, achieving
   $\Sigma_{x,\imath} \subseteq \Sigma_{x\xi,\imath}$ for every mode and all fuzzy membership
   weights.
3. `lemma4_rule_dependent_W_counterexample`: an explicit $N = 1, t = 2, v = 1, n_x = 2, n_u = 1$
   counterexample showing that for rule-dependent terminal matrices $W_{\imath,\hbar}$ under
   imperfect premise matching, **OP2** feasibility does not guarantee existence of an **OP3**
   feasible solution satisfying $\Sigma_{x,\imath} \subseteq \Sigma_{x\xi,\imath}$ uniformly in
   $\theta, \vartheta$.

## Main declarations

* `eq47LMI_neg_posDef_of_ruleAttractingCond`: Converse Schur-complement step from
  `ruleAttractingCond` to strict negative definiteness of `eq47LMI`.
* `lemma4_exists_op3_feasible_of_common_W`: Constructive **OP3** feasibility from **OP2** for
  rule-independent terminal matrices $W_{\imath,\hbar} = W_\imath$.
* `lemma4_rule_dependent_W_counterexample`: Sharp $2 \times 2$ counterexample to Lemma 4 for
  rule-dependent $W_{\imath,\hbar}$ under imperfect premise matching.

## Source correspondence

* Section 4.1, Lemma 4 (`\label{adlm:1}`, lines 513–517) and **OP3** (lines 520–524):
  `eq47LMI_neg_posDef_of_ruleAttractingCond`, `lemma4_exists_op3_feasible_of_common_W`,
  `lemma4_rule_dependent_W_counterexample`.

## Formalization notes

* In Lemma 4, feasibility of **OP2** implies feasibility of **OP3** with
  $\Sigma_{x,\imath} \subseteq \Sigma_{x\xi,\imath}$ when the terminal matrices are
  rule-independent ($W_{\imath,\hbar} = W_\imath$), as proved constructively in
  `lemma4_exists_op3_feasible_of_common_W`, but fails in general for rule-dependent
  $W_{\imath,\hbar}$ under imperfect premise matching (`lemma4_rule_dependent_W_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators

private theorem dotProduct_mulVec_symm_l4 {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : Aᵀ = A)
    (u v : m → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← hA, vecMul_transpose, hA, dotProduct_comm]

/-- Converse Schur-complement step: `ruleAttractingCond` together with positive definiteness of
every $\mathcal{P}_{\jmath,\omega}$ implies negative definiteness of `eq47LMI`. -/
theorem eq47LMI_neg_posDef_of_ruleAttractingCond {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {ctrl : DPOController N v n_x n_u} {calP_fam : Fin N → Fin v → AugMat n_x}
    {i : Fin N} {ħ : Fin t} {υ ω : Fin v}
    (hP_pos : ∀ j υ', (calP_fam j υ').PosDef)
    (h_attr : ruleAttractingCond sys ctrl calP_fam i ħ υ ω) :
    (-eq47LMI sys ctrl calP_fam i ħ υ ω).PosDef := by
  let B := modeBlockCol (fun j =>
    Real.sqrt (sys.P i j) • (calP_fam j ω * augRuleXi sys ctrl i ħ υ))
  let D := modeBlockDiag (fun j => calP_fam j ω)
  have hP_symm : ∀ j υ', (calP_fam j υ')ᵀ = calP_fam j υ' := fun j υ' => by
    have h := (hP_pos j υ').isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have h_neg47 : -eq47LMI sys ctrl calP_fam i ħ υ ω =
      Matrix.fromBlocks (calP_fam i υ) (-Bᵀ) (-B) D := by
    change -(Matrix.fromBlocks (-calP_fam i υ) Bᵀ B (modeBlockDiag (fun j => -calP_fam j ω))) = _
    simp [D, fromBlocks_neg, modeBlockDiag_neg]
  have h_herm : (-eq47LMI sys ctrl calP_fam i ħ υ ω).IsHermitian := by
    rw [h_neg47, IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      hP_symm i υ, transpose_neg, transpose_neg, transpose_transpose]
    congr 1
    rw [modeBlockDiag_transpose]
    exact congr_arg modeBlockDiag (funext fun j => hP_symm j ω)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun v hv => ?_⟩
  let ξ : AugVec n_x := v ∘ Sum.inl
  let y_fam : Fin N → AugVec n_x := fun j r => v (Sum.inr (j, r))
  let y : ModeAugIdx N n_x → ℝ := fun p => y_fam p.1 p.2
  have hv_eq : v = Sum.elim ξ y := by
    ext (r | ⟨j, r⟩) <;> rfl
  let z_fam : Fin N → AugVec n_x := fun j =>
    Real.sqrt (sys.P i j) • (augRuleXi sys ctrl i ħ υ *ᵥ ξ)
  have h_By : y ⬝ᵥ (B *ᵥ ξ) = ∑ j : Fin N, y_fam j ⬝ᵥ (calP_fam j ω *ᵥ z_fam j) := by
    simp only [dotProduct, Fintype.sum_prod_type, modeBlockCol_mulVec, B, y, z_fam,
      smul_mulVec, mulVec_smul, mulVec_mulVec]
  have h_BTy : ξ ⬝ᵥ (Bᵀ *ᵥ y) = ∑ j : Fin N, y_fam j ⬝ᵥ (calP_fam j ω *ᵥ z_fam j) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h_By]
  have h_Dy : y ⬝ᵥ (D *ᵥ y) = ∑ j : Fin N, augQuadNormSq (calP_fam j ω) (y_fam j) :=
    dotProduct_modeBlockDiag_mulVec (fun j => calP_fam j ω) y_fam
  have h_sum_z : (∑ j : Fin N, augQuadNormSq (calP_fam j ω) (z_fam j)) =
      augQuadNormSq ((augRuleXi sys ctrl i ħ υ)ᵀ *
        (∑ j : Fin N, sys.P i j • calP_fam j ω) * augRuleXi sys ctrl i ħ υ) ξ := by
    rw [← augQuadNormSq_mulVec, augQuadNormSq_sum_matrix]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [augQuadNormSq_smul_matrix, augQuadNormSq_def, augQuadNormSq_def]
    dsimp only [z_fam]
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (sys.entry_nonneg i j)]
  have h_sq_diff : ∀ j : Fin N,
      augQuadNormSq (calP_fam j ω) (y_fam j - z_fam j) =
        augQuadNormSq (calP_fam j ω) (y_fam j) -
          2 * (y_fam j ⬝ᵥ (calP_fam j ω *ᵥ z_fam j)) +
          augQuadNormSq (calP_fam j ω) (z_fam j) := fun j => by
    have h_symm := dotProduct_mulVec_symm_l4 (hP_symm j ω) (z_fam j) (y_fam j)
    simp only [augQuadNormSq_def]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h_symm]
    ring
  have h_eval :
      star v ⬝ᵥ ((-eq47LMI sys ctrl calP_fam i ħ υ ω) *ᵥ v) =
        augQuadNormSq (-((augRuleXi sys ctrl i ħ υ)ᵀ *
          (∑ j : Fin N, sys.P i j • calP_fam j ω) * augRuleXi sys ctrl i ħ υ - calP_fam i υ)) ξ +
        ∑ j : Fin N, augQuadNormSq (calP_fam j ω) (y_fam j - z_fam j) := by
    rw [star_trivial, h_neg47, hv_eq, fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg,
      h_BTy, h_By, h_Dy]
    simp_rw [h_sq_diff, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h_sum_z]
    rw [augQuadNormSq_neg_matrix, augQuadNormSq_sub_matrix]
    change augQuadNormSq (calP_fam i υ) ξ + -(∑ j, y_fam j ⬝ᵥ (calP_fam j ω *ᵥ z_fam j)) +
      (-(∑ j, y_fam j ⬝ᵥ (calP_fam j ω *ᵥ z_fam j)) +
        ∑ j, augQuadNormSq (calP_fam j ω) (y_fam j)) = _
    ring
  rw [h_eval]
  by_cases hξ : ξ = 0
  · have hy_ne : ∃ j : Fin N, y_fam j ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hv
      ext (r | ⟨j, r⟩)
      · exact congr_fun hξ r
      · exact congr_fun (h_all j) r
    obtain ⟨j₀, hj₀⟩ := hy_ne
    have hz_zero : ∀ j, z_fam j = 0 := fun j => by simp [z_fam, hξ]
    have h_term_nonneg : ∀ j ∈ Finset.univ,
        0 ≤ augQuadNormSq (calP_fam j ω) (y_fam j - z_fam j) := fun j _ =>
      augQuadNormSq_nonneg (hP_pos j ω).posSemidef _
    have h_sum_pos : 0 < ∑ j : Fin N, augQuadNormSq (calP_fam j ω) (y_fam j - z_fam j) := by
      refine Finset.sum_pos' h_term_nonneg ⟨j₀, Finset.mem_univ j₀, ?_⟩
      rw [hz_zero j₀, sub_zero]
      exact augQuadNormSq_pos (hP_pos j₀ ω) hj₀
    rw [hξ, augQuadNormSq_zero, zero_add]
    exact h_sum_pos
  · have h1 : 0 < augQuadNormSq (-((augRuleXi sys ctrl i ħ υ)ᵀ *
        (∑ j : Fin N, sys.P i j • calP_fam j ω) * augRuleXi sys ctrl i ħ υ - calP_fam i υ)) ξ :=
      augQuadNormSq_pos h_attr hξ
    have h2 : 0 ≤ ∑ j : Fin N, augQuadNormSq (calP_fam j ω) (y_fam j - z_fam j) :=
      Finset.sum_nonneg fun j _ => augQuadNormSq_nonneg (hP_pos j ω).posSemidef _
    linarith

/-- Constructive Lemma 4: when **OP2** is feasible with mode-dependent (rule-independent) terminal
matrices $W_{\imath,\hbar} = W_\imath > 0$, there explicitly exists a feasible solution
$(M, L, X, Y, \mathbf{U}, \mathbf{X})$ of **OP3** (with $L_{\imath,\upsilon} = W_\imath$,
$M_{\imath,\upsilon} = (1-\varepsilon) W_\imath$, $X = 0$, $Y = 0$, $\mathbf{U} = \mathcal{U}$,
$\mathbf{X} = \mathcal{X}$, $E_{\imath,\upsilon} = -\varepsilon W_\imath$,
$F_{\imath,\upsilon} = I$) satisfying the strict dynamic LMI of Lemma 3 and achieving
$\Sigma_{x,\imath} \subseteq \Sigma_{x\xi,\imath}$ for every mode and fuzzy membership weights. -/
theorem lemma4_exists_op3_feasible_of_common_W {N t v n_x n_u : ℕ} [NeZero t]
    {sys : FMJS N t n_x n_u} {S : SqMat n_x} {R : SqMat n_u} {Φ : SqMat n_x}
    {u_max : Fin n_u → ℝ} {x_max : Fin n_x → ℝ} {σ : ℝ}
    {W₀ : Fin N → SqMat n_x} {G : Fin N → Fin v → SqMat n_x}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {U_mat : SqMat n_u} {X_mat : SqMat n_x}
    (hop2 : OP2Feasible sys S R Φ u_max x_max σ (fun i _ => W₀ i) G K_tilde U_mat X_mat) :
    let K := recoveredGain K_tilde G
    let P := fun i (_ : Fin t) => σ • (W₀ i)⁻¹
    ∃ (M L E F : Fin N → Fin v → SqMat n_x)
      (X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
      (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x),
      OP3Feasible sys K M L X Y U_mat u_max X_mat Φ x_max ∧
      (∀ i υ, L i υ = W₀ i) ∧
      (∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) ∧
      (∀ i υ, IsUnit (E i υ).det ∧ IsUnit (F i υ).det) ∧
      (∀ i θ ϑ, IsMembershipWeight θ → IsMembershipWeight ϑ →
        terminalConstraintSet P σ i θ ⊆ projectedFeasibleRegion L i ϑ) := by
  intro K P
  have hW₀ : ∀ i : Fin N, (W₀ i).PosDef := fun i => hop2.hW i 0
  have hW₀_symm : ∀ i : Fin N, (W₀ i)ᵀ = W₀ i := fun i => by
    have h := (hW₀ i).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hW₀_unit : ∀ i : Fin N, IsUnit (W₀ i).det := fun i =>
    isUnit_iff_ne_zero.mpr (ne_of_gt (hW₀ i).det_pos)
  let D : Fin N → Fin t → Fin v → SqMat n_x := fun i ħ υ =>
    (W₀ i)⁻¹ - (sys.tildePi K i ħ υ)ᵀ * (∑ j : Fin N, sys.P i j • (W₀ j)⁻¹) *
      (sys.tildePi K i ħ υ)
  have hD_pos : ∀ i ħ υ, (D i ħ υ).PosDef := by
    intro i ħ υ
    let θ : Fin t → ℝ := Pi.single ħ 1
    let ϑ : Fin v → ℝ := Pi.single υ 1
    have hθ : IsMembershipWeight θ := by
      refine ⟨fun k => ?_, by simp [θ]⟩
      by_cases hk : k = ħ <;> simp [θ, hk]
    have hϑ : IsMembershipWeight ϑ := by
      refine ⟨fun k => ?_, by simp [ϑ]⟩
      by_cases hk : k = υ <;> simp [ϑ, hk]
    have h_l1 := (lemma1_terminal_cost_condition sys hop2.hS hop2.hR hop2.hσ hop2.hW hop2.hG
      hop2.h_lemma1_lmi i hθ hθ hϑ).1
    have h_blendedP : ∀ j, blendedP P j θ = σ • (W₀ j)⁻¹ := fun j => by
      simp [blendedP_def, P, θ]
    have h_blendedA : sys.blendedTildeA K i θ ϑ = sys.tildePi K i ħ υ := by
      rw [FMJS.blendedTildeA_def]
      rw [Finset.sum_eq_single ħ]
      · rw [Finset.sum_eq_single υ]
        · simp [θ, ϑ]
        · intro υ' _ hυ'; simp [θ, ϑ, Pi.single_eq_of_ne hυ']
        · intro h; exact (h (Finset.mem_univ υ)).elim
      · intro ħ' _ hħ'
        exact Finset.sum_eq_zero fun υ' _ => by simp [θ, Pi.single_eq_of_ne hħ']
      · intro h; exact (h (Finset.mem_univ ħ)).elim
    have h_blendedK : (∑ k : Fin v, ϑ k • K i k) = K i υ := by
      simp [ϑ]
    have h_tdm : terminalDiffMatrix sys P K i θ θ ϑ = -(σ • D i ħ υ) := by
      rw [terminalDiffMatrix_def, h_blendedA, h_blendedP i]
      have h_sum :
          (∑ j : Fin N, sys.P i j • ((sys.tildePi K i ħ υ)ᵀ * blendedP P j θ *
              sys.tildePi K i ħ υ)) =
            σ • ((sys.tildePi K i ħ υ)ᵀ * (∑ j : Fin N, sys.P i j • (W₀ j)⁻¹) *
              sys.tildePi K i ħ υ) := by
        simp_rw [h_blendedP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
          Finset.smul_sum, smul_comm (sys.P i _) σ]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [h_sum, ← smul_sub, ← smul_neg, neg_sub]
    change (-(terminalDiffMatrix sys P K i θ θ ϑ + S +
      (∑ k : Fin v, ϑ k • K i k)ᵀ * R * (∑ k : Fin v, ϑ k • K i k))).PosDef at h_l1
    rw [h_tdm, h_blendedK] at h_l1
    have h_eq : σ • D i ħ υ =
        (-(-(σ • D i ħ υ) + S + (K i υ)ᵀ * R * K i υ)) + (S + (K i υ)ᵀ * R * K i υ) := by
      abel
    have h_SR_psd : (S + (K i υ)ᵀ * R * K i υ).PosSemidef := by
      refine hop2.hS.posSemidef.add ?_
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hop2.hR.posSemidef.conjTranspose_mul_mul_same (K i υ)
    have h_σD_pos : (σ • D i ħ υ).PosDef := by
      rw [h_eq]; exact h_l1.add_posSemidef h_SR_psd
    have h_D_eq : D i ħ υ = σ⁻¹ • (σ • D i ħ υ) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hop2.hσ), one_smul]
    rw [h_D_eq]
    exact h_σD_pos.smul (inv_pos.mpr hop2.hσ)
  let c_val : Fin N × Fin t × Fin v → ℝ := fun p =>
    Classical.choose (posDef_exists_coercivity (hD_pos p.1 p.2.1 p.2.2))
  have hc_spec : ∀ p : Fin N × Fin t × Fin v,
      0 < c_val p ∧ ∀ x : Fin n_x → ℝ, c_val p * (x ⬝ᵥ x) ≤ quadNormSq (D p.1 p.2.1 p.2.2) x := by
    intro p
    obtain ⟨hc_pos, hc_psd⟩ :=
      Classical.choose_spec (posDef_exists_coercivity (hD_pos p.1 p.2.1 p.2.2))
    refine ⟨hc_pos, fun x => ?_⟩
    have h1 := quadNormSq_nonneg hc_psd x
    rw [quadNormSq_sub_matrix, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self] at h1
    linarith
  let c_min : ℝ := Finset.univ.fold min (1 : ℝ) c_val
  have hc_min_pos : 0 < c_min := by
    change 0 < Finset.univ.fold min (1 : ℝ) c_val
    induction (Finset.univ : Finset (Fin N × Fin t × Fin v)) using Finset.induction_on with
    | empty => norm_num
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact lt_min (hc_spec a).1 ih
  have hc_min_le : ∀ p : Fin N × Fin t × Fin v, c_min ≤ c_val p := by
    have h_gen : ∀ (s : Finset (Fin N × Fin t × Fin v)) (p : Fin N × Fin t × Fin v),
        p ∈ s → s.fold min (1 : ℝ) c_val ≤ c_val p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro p hp; exact (Finset.notMem_empty p hp).elim
      | @insert a s ha ih =>
        intro p hp
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih p hp')
    exact fun p => h_gen Finset.univ p (Finset.mem_univ p)
  let C_max : ℝ := 1 + ∑ i : Fin N, ((W₀ i)⁻¹).trace
  have hC_max_pos : 0 < C_max := by
    have h_tr_nonneg : 0 ≤ ∑ i : Fin N, ((W₀ i)⁻¹).trace :=
      Finset.sum_nonneg fun i _ => (hW₀ i).inv.posSemidef.trace_nonneg
    linarith
  have hC_max_ge : ∀ (i : Fin N) (x : Fin n_x → ℝ),
      quadNormSq (W₀ i)⁻¹ x ≤ C_max * (x ⬝ᵥ x) := by
    intro i x
    have h1 : quadNormSq (W₀ i)⁻¹ x ≤ ((W₀ i)⁻¹).trace * (x ⬝ᵥ x) := by
      have hpsd := quadNormSq_nonneg (posSemidef_trace_smul_one_sub (hW₀ i).inv.posSemidef) x
      rw [quadNormSq_sub_matrix, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self] at hpsd
      linarith
    have h_le_sum : ((W₀ i)⁻¹).trace ≤ ∑ j : Fin N, ((W₀ j)⁻¹).trace :=
      Finset.single_le_sum (fun j _ => (hW₀ j).inv.posSemidef.trace_nonneg) (Finset.mem_univ i)
    have h_xx : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)
    nlinarith
  let ε : ℝ := min (1 / 2) (c_min / (2 * C_max))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hc_min_pos (by linarith))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hε_C_lt : ε * C_max < c_min := by
    have h1 : ε ≤ c_min / (2 * C_max) := min_le_right _ _
    have h2 : ε * (2 * C_max) ≤ c_min := (le_div_iff₀ (by linarith : 0 < 2 * C_max)).mp h1
    linarith
  let L : Fin N → Fin v → SqMat n_x := fun i _ => W₀ i
  let M : Fin N → Fin v → SqMat n_x := fun i _ => (1 - ε) • W₀ i
  let E : Fin N → Fin v → SqMat n_x := fun i _ => (-ε) • W₀ i
  let F : Fin N → Fin v → SqMat n_x := fun _ _ => 1
  let X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ := fun _ _ => 0
  let Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x := fun _ _ _ _ => 0
  have hM_pos : ∀ i υ, (M i υ).PosDef := fun i _ => (hW₀ i).smul h1mε_pos
  have hL_pos : ∀ i υ, (L i υ).PosDef := fun i _ => hW₀ i
  have hLM_pos : ∀ i υ, (L i υ - M i υ).PosDef := fun i υ => by
    have h_eq : L i υ - M i υ = ε • W₀ i := by
      dsimp [L, M]; rw [sub_smul, one_smul, sub_sub_cancel]
    rw [h_eq]; exact (hW₀ i).smul hε_pos
  have hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ := fun i _ => by
    dsimp [E, F, M, L]; rw [transpose_one, Matrix.mul_one, sub_smul, one_smul, neg_smul]; abel
  have hEF_unit : ∀ i υ, IsUnit (E i υ).det ∧ IsUnit (F i υ).det := fun i υ =>
    isUnit_det_of_factorization (hLM_pos i υ) (hEF i υ)
  have hM_symm : ∀ i υ, (M i υ)ᵀ = M i υ := fun i υ => by
    have h := (hM_pos i υ).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hL_symm : ∀ i υ, (L i υ)ᵀ = L i υ := fun i _ => hW₀_symm i
  have hM_unit : ∀ i υ, IsUnit (M i υ).det := fun i υ =>
    isUnit_iff_ne_zero.mpr (ne_of_gt (hM_pos i υ).det_pos)
  have hM_inv : ∀ i υ, (M i υ)⁻¹ = (1 - ε)⁻¹ • (W₀ i)⁻¹ := fun i _ => by
    dsimp [M]
    have h_mul : ((1 - ε) • W₀ i) * ((1 - ε)⁻¹ • (W₀ i)⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt h1mε_pos),
        one_smul, mul_nonsing_inv (W₀ i) (hW₀_unit i)]
    exact Matrix.inv_eq_right_inv h_mul
  let ctrl : DPOController N v n_x n_u := { K := K, C := fun _ _ => 0, A_eta := fun _ _ => 0 }
  let calP_fam : Fin N → Fin v → AugMat n_x :=
    fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
  have hcalP_pos : ∀ j υ, (calP_fam j υ).PosDef := fun j υ =>
    factorizedCalP_posDef (hM_pos j υ) (hLM_pos j υ) (hEF j υ) (hEF_unit j υ).2
  have h_dyn : ∀ i ħ υ ω, (-lemma3DynLMI sys K L M X Y i ħ υ ω).PosDef := by
    intro i ħ υ ω
    have h_attr : ruleAttractingCond sys ctrl calP_fam i ħ υ ω := by
      let Q_rule : AugMat n_x := ∑ j : Fin N, sys.P i j • calP_fam j ω
      change (-((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule * augRuleXi sys ctrl i ħ υ -
        calP_fam i υ)).PosDef
      have hQ_herm : Q_rule.IsHermitian := by
        rw [IsHermitian, conjTranspose_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [conjTranspose_smul, star_trivial, (hcalP_pos j ω).isHermitian.eq]
      have h_herm : (-((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule * augRuleXi sys ctrl i ħ υ -
          calP_fam i υ)).IsHermitian := by
        rw [neg_sub]
        refine (hcalP_pos i υ).isHermitian.sub ?_
        simpa [conjTranspose_eq_transpose_of_trivial] using
          isHermitian_conjTranspose_mul_mul (augRuleXi sys ctrl i ħ υ) hQ_herm
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨h_herm, fun ξ hξ => ?_⟩
      let x : Fin n_x → ℝ := ξ ∘ Sum.inl
      let η : Fin n_x → ℝ := ξ ∘ Sum.inr
      have hξ_eq : ξ = augState x η := by ext (r | r) <;> rfl
      have hXi_ξ : augRuleXi sys ctrl i ħ υ *ᵥ ξ = augState (sys.tildePi K i ħ υ *ᵥ x) 0 := by
        rw [hξ_eq, augRuleXi_def, augState_def, augState_def, fromBlocks_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr]
        simp [ctrl, Matrix.mul_zero, zero_mulVec]
      have h_lhs : star ξ ⬝ᵥ ((-((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule *
          augRuleXi sys ctrl i ħ υ - calP_fam i υ)) *ᵥ ξ) =
          augQuadNormSq (calP_fam i υ) ξ -
          ∑ j : Fin N, sys.P i j *
            augQuadNormSq (calP_fam j ω) (augState (sys.tildePi K i ħ υ *ᵥ x) 0) := by
        rw [star_trivial]
        change augQuadNormSq (-((augRuleXi sys ctrl i ħ υ)ᵀ * Q_rule *
          augRuleXi sys ctrl i ħ υ - calP_fam i υ)) ξ = _
        rw [augQuadNormSq_neg_matrix, augQuadNormSq_sub_matrix, ← augQuadNormSq_mulVec, hXi_ξ]
        simp only [Q_rule, augQuadNormSq_sum_matrix, augQuadNormSq_smul_matrix]
        ring
      rw [h_lhs]
      by_cases hx : x = 0
      · have h_zero : augState (sys.tildePi K i ħ υ *ᵥ x) 0 = 0 := by
          rw [hx, mulVec_zero, augState_zero_zero]
        rw [h_zero]
        simp only [augQuadNormSq_zero, mul_zero, Finset.sum_const_zero, sub_zero]
        exact augQuadNormSq_pos (hcalP_pos i υ) hξ
      · have h_xx_pos : 0 < x ⬝ᵥ x := by
          have h_ne : ∃ k, x k ≠ 0 := by
            by_contra h_all; push Not at h_all; exact hx (funext h_all)
          obtain ⟨k₀, hk₀⟩ := h_ne
          refine Finset.sum_pos' (fun k _ => mul_self_nonneg (x k))
            ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
        have h_next_eval : ∀ j : Fin N,
            augQuadNormSq (calP_fam j ω) (augState (sys.tildePi K i ħ υ *ᵥ x) 0) =
              (1 - ε)⁻¹ * quadNormSq (W₀ j)⁻¹ (sys.tildePi K i ħ υ *ᵥ x) := fun j => by
          dsimp only [calP_fam]
          rw [factorizedCalP_def, augQuadNormSq_def, augState_def, fromBlocks_mulVec,
            dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl,
            Sum.elim_comp_inr, mulVec_zero, add_zero, zero_dotProduct, add_zero, hM_inv j ω,
            smul_mulVec, dotProduct_smul, smul_eq_mul, quadNormSq_def]
        have h_sum_rewrite :
            (∑ j : Fin N, sys.P i j *
              augQuadNormSq (calP_fam j ω) (augState (sys.tildePi K i ħ υ *ᵥ x) 0)) =
              (1 - ε)⁻¹ * ∑ j : Fin N, sys.P i j *
                quadNormSq (W₀ j)⁻¹ (sys.tildePi K i ħ υ *ᵥ x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [h_next_eval j]; ring
        rw [h_sum_rewrite]
        have h_sum_eq :
            (∑ j : Fin N, sys.P i j * quadNormSq (W₀ j)⁻¹ (sys.tildePi K i ħ υ *ᵥ x)) =
              quadNormSq (W₀ i)⁻¹ x - quadNormSq (D i ħ υ) x := by
          have h1 : quadNormSq (D i ħ υ) x = quadNormSq (W₀ i)⁻¹ x -
              quadNormSq ((sys.tildePi K i ħ υ)ᵀ *
                (∑ j : Fin N, sys.P i j • (W₀ j)⁻¹) * sys.tildePi K i ħ υ) x := by
            dsimp [D]; rw [quadNormSq_sub_matrix]
          have h2 : quadNormSq ((sys.tildePi K i ħ υ)ᵀ *
                (∑ j : Fin N, sys.P i j • (W₀ j)⁻¹) * sys.tildePi K i ħ υ) x =
              ∑ j : Fin N, sys.P i j * quadNormSq (W₀ j)⁻¹ (sys.tildePi K i ħ υ *ᵥ x) := by
            rw [quadNormSq_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
              vecMul_transpose, ← quadNormSq_def, quadNormSq_sum_matrix]
            simp_rw [quadNormSq_smul_matrix]
          linarith
        have h_lb_P : quadNormSq (W₀ i)⁻¹ x ≤ augQuadNormSq (calP_fam i υ) ξ := by
          rw [hξ_eq]
          exact quadNormSq_inv_le_augQuadNormSq_factorizedCalP (hM_pos i υ) (hLM_pos i υ)
            (hEF i υ) (hEF_unit i υ).2 x η
        have h_D_lb : c_min * (x ⬝ᵥ x) ≤ quadNormSq (D i ħ υ) x :=
          le_trans (mul_le_mul_of_nonneg_right (hc_min_le (i, ħ, υ)) (le_of_lt h_xx_pos))
            ((hc_spec (i, ħ, υ)).2 x)
        have h_W_ub : quadNormSq (W₀ i)⁻¹ x ≤ C_max * (x ⬝ᵥ x) := hC_max_ge i x
        have h_num_pos : 0 < quadNormSq (D i ħ υ) x - ε * quadNormSq (W₀ i)⁻¹ x := by
          have h1 : ε * quadNormSq (W₀ i)⁻¹ x ≤ (ε * C_max) * (x ⬝ᵥ x) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_W_ub (le_of_lt hε_pos)
          have h2 : (ε * C_max) * (x ⬝ᵥ x) < c_min * (x ⬝ᵥ x) :=
            mul_lt_mul_of_pos_right hε_C_lt h_xx_pos
          linarith
        have h_strict : (1 - ε)⁻¹ * (quadNormSq (W₀ i)⁻¹ x - quadNormSq (D i ħ υ) x) <
            quadNormSq (W₀ i)⁻¹ x := by
          rw [inv_mul_lt_iff₀ h1mε_pos]
          linarith
        rw [h_sum_eq]
        linarith
    have h47 := eq47LMI_neg_posDef_of_ruleAttractingCond hcalP_pos h_attr
    let T := lemma3DynCongMatrix L M F i υ ω
    let T_inv := lemma3DynCongMatrixInv M L F i υ ω
    have hT_mul : T * T_inv = 1 :=
      lemma3DynCongMatrix_mul_inv hM_unit (fun j υ' => (hEF_unit j υ').2) i υ ω
    have hT_unit : IsUnit T.det := by
      have hdet : T.det * T_inv.det = 1 := by
        rw [← Matrix.det_mul, hT_mul, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
    have hT_inj : Function.Injective T.mulVec := fun u w huw => by
      simpa [mulVec_mulVec, nonsing_inv_mul T hT_unit] using congr_arg T⁻¹.mulVec huw
    have h_cong := congruence_eq47LMI_eq_lemma3DynLMI sys ctrl M L E F X Y hM_symm hL_symm hEF
      hM_unit (fun j υ' => (hEF_unit j υ').2) (fun _ _ => by simp [X, ctrl])
      (fun _ _ _ _ => by simp [Y, ctrl]) i ħ υ ω
    have h_neg_eq : -lemma3DynLMI sys K L M X Y i ħ υ ω =
        Tᴴ * (-eq47LMI sys ctrl calP_fam i ħ υ ω) * T := by
      dsimp only [T, ctrl] at h_cong ⊢
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, h_cong]
    rw [h_neg_eq]
    exact h47.conjTranspose_mul_mul_same hT_inj
  have h_in : ∀ i υ, (-lemma3InputLMI U_mat (K i υ) (L i υ) (M i υ) (X i υ)).PosSemidef := by
    intro i υ
    let B_in := rowBlocks (K i υ * L i υ + X i υ) (K i υ * M i υ)
    have h_in_eq : -lemma3InputLMI U_mat (K i υ) (L i υ) (M i υ) (X i υ) =
        Matrix.fromBlocks U_mat (-B_in) (-B_inᵀ) (matrixDelta (L i υ) (M i υ)) := by
      change -(Matrix.fromBlocks (-U_mat) B_in B_inᵀ (-matrixDelta (L i υ) (M i υ))) = _
      rw [fromBlocks_neg, neg_neg, neg_neg]
    have h_herm : (-lemma3InputLMI U_mat (K i υ) (L i υ) (M i υ) (X i υ)).IsHermitian := by
      rw [h_in_eq, isHermitian_fromBlocks_iff]
      refine ⟨hop2.hU.isHermitian, ?_, ?_,
        (matrixDelta_posDef (hM_pos i υ) (hLM_pos i υ)).isHermitian⟩
      · simp [conjTranspose_eq_transpose_of_trivial]
      · simp [conjTranspose_eq_transpose_of_trivial]
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z => ?_⟩
    let u : Fin n_u → ℝ := z ∘ Sum.inl
    let x : Fin n_x → ℝ := fun r => z (Sum.inr (Sum.inl r))
    let y : Fin n_x → ℝ := fun r => z (Sum.inr (Sum.inr r))
    have hz_eq : z = Sum.elim u (augState x y) := by
      ext (e | (r | r)) <;> rfl
    let w : Fin n_x → ℝ := x + (1 - ε) • y
    have h_delta_decomp :
        augQuadNormSq (matrixDelta (L i υ) (M i υ)) (augState x y) =
          quadNormSq (W₀ i) w + (ε * (1 - ε)) * quadNormSq (W₀ i) y := by
      rw [augQuadNormSq_matrixDelta (hM_symm i υ)]
      have hLM_eq : L i υ - M i υ = ε • W₀ i := by
        dsimp [L, M]; rw [sub_smul, one_smul, sub_sub_cancel]
      rw [hLM_eq, quadNormSq_smul_matrix]
      dsimp only [M, w]
      rw [quadNormSq_smul_matrix]
      have h_symm_xy : y ⬝ᵥ (W₀ i *ᵥ x) = x ⬝ᵥ (W₀ i *ᵥ y) :=
        dotProduct_mulVec_symm_l4 (hW₀_symm i) y x
      simp only [quadNormSq_def, mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, h_symm_xy]
      ring
    have h_B_eval : B_in *ᵥ augState x y = (K i υ * W₀ i) *ᵥ w := by
      dsimp only [B_in, L, M, X, w]
      rw [add_zero, Matrix.mul_smul, rowBlocks_mulVec_augState, smul_mulVec, mulVec_add,
        mulVec_smul]
    have h_eval : star z ⬝ᵥ ((-lemma3InputLMI U_mat (K i υ) (L i υ) (M i υ) (X i υ)) *ᵥ z) =
        quadNormSq U_mat u - 2 * (u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w)) + quadNormSq (W₀ i) w +
        (ε * (1 - ε)) * quadNormSq (W₀ i) y := by
      rw [star_trivial, hz_eq, h_in_eq, fromBlocks_mulVec, dotProduct_block]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg]
      have h_cross : augState x y ⬝ᵥ (B_inᵀ *ᵥ u) = u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h_B_eval]
      rw [h_B_eval, h_cross]
      change quadNormSq U_mat u + -(u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w)) +
        (-(u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w)) +
          augQuadNormSq (matrixDelta (L i υ) (M i υ)) (augState x y)) = _
      rw [h_delta_decomp]; ring
    rw [h_eval]
    let v' : Fin n_x → ℝ := (G i υ)⁻¹ *ᵥ (W₀ i *ᵥ w)
    have h_l2 := (posSemidef_iff_dotProduct_mulVec.mp (hop2.h_input_lmi i 0 υ)).2 (Sum.elim u v')
    have hG_v' : G i υ *ᵥ v' = W₀ i *ᵥ w := by
      dsimp only [v']
      rw [mulVec_mulVec, mul_nonsing_inv (G i υ) (hop2.hG i υ), one_mulVec]
    have hK_v' : K_tilde i υ *ᵥ v' = (K i υ * W₀ i) *ᵥ w := by
      have hKG : K i υ * G i υ = K_tilde i υ := by
        dsimp only [K]; rw [recoveredGain_def, Matrix.mul_assoc,
          nonsing_inv_mul (G i υ) (hop2.hG i υ), Matrix.mul_one]
      rw [← hKG, ← mulVec_mulVec, hG_v', mulVec_mulVec]
    have h_matG_le : quadNormSq (matrixG (G i υ) (W₀ i)) v' ≤ quadNormSq (W₀ i) w := by
      have h_cong_psd := posSemidef_inv_sub_congruence_matrixG (hW₀ i) (hop2.hG i υ)
      have h_nonneg := quadNormSq_nonneg h_cong_psd (W₀ i *ᵥ w)
      rw [quadNormSq_sub_matrix] at h_nonneg
      have h1 : quadNormSq (W₀ i)⁻¹ (W₀ i *ᵥ w) = quadNormSq (W₀ i) w := by
        rw [quadNormSq_def, mulVec_mulVec, nonsing_inv_mul (W₀ i) (hW₀_unit i), one_mulVec,
          dotProduct_comm, quadNormSq_def]
      have h2 : quadNormSq (((G i υ)⁻¹)ᵀ * matrixG (G i υ) (W₀ i) * (G i υ)⁻¹) (W₀ i *ᵥ w) =
          quadNormSq (matrixG (G i υ) (W₀ i)) v' := by
        simp only [quadNormSq_def, v', ← mulVec_mulVec]
        rw [dotProduct_mulVec _ ((G i υ)⁻¹)ᵀ, vecMul_transpose]
      linarith
    have h_l2_eval :
        star (Sum.elim u v') ⬝ᵥ ((-lemma2InputLMI U_mat (K_tilde i υ) (G i υ) (W₀ i)) *ᵥ
            Sum.elim u v') =
          quadNormSq U_mat u - 2 * (u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w)) +
            quadNormSq (matrixG (G i υ) (W₀ i)) v' := by
      have h_l2_eq : -lemma2InputLMI U_mat (K_tilde i υ) (G i υ) (W₀ i) =
          Matrix.fromBlocks U_mat (-K_tilde i υ) (-(K_tilde i υ)ᵀ) (matrixG (G i υ) (W₀ i)) := by
        change -(Matrix.fromBlocks (-U_mat) (K_tilde i υ) (K_tilde i υ)ᵀ
          (-matrixG (G i υ) (W₀ i))) = _
        rw [fromBlocks_neg, neg_neg, neg_neg]
      rw [star_trivial, h_l2_eq, fromBlocks_mulVec, dotProduct_block]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg]
      have h_c : v' ⬝ᵥ ((K_tilde i υ)ᵀ *ᵥ u) = u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hK_v']
      rw [hK_v', h_c]; change quadNormSq U_mat u + -(u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w)) +
        (-(u ⬝ᵥ ((K i υ * W₀ i) *ᵥ w)) + quadNormSq (matrixG (G i υ) (W₀ i)) v') = _; ring
    rw [h_l2_eval] at h_l2
    have h_tail_nonneg : 0 ≤ (ε * (1 - ε)) * quadNormSq (W₀ i) y :=
      mul_nonneg (mul_nonneg (le_of_lt hε_pos) (le_of_lt h1mε_pos))
        (quadNormSq_nonneg (hW₀ i).posSemidef y)
    linarith
  have h_st : ∀ i υ, (-lemma3StateLMI X_mat Φ (L i υ) (M i υ)).PosSemidef := by
    intro i υ
    let B_st := rowBlocks (Φ * L i υ) (Φ * M i υ)
    have h_st_eq : -lemma3StateLMI X_mat Φ (L i υ) (M i υ) =
        Matrix.fromBlocks X_mat (-B_st) (-B_stᵀ) (matrixDelta (L i υ) (M i υ)) := by
      change -(Matrix.fromBlocks (-X_mat) B_st B_stᵀ (-matrixDelta (L i υ) (M i υ))) = _
      rw [fromBlocks_neg, neg_neg, neg_neg]
    have h_herm : (-lemma3StateLMI X_mat Φ (L i υ) (M i υ)).IsHermitian := by
      rw [h_st_eq, isHermitian_fromBlocks_iff]
      refine ⟨hop2.hX.isHermitian, ?_, ?_,
        (matrixDelta_posDef (hM_pos i υ) (hLM_pos i υ)).isHermitian⟩
      · simp [conjTranspose_eq_transpose_of_trivial]
      · simp [conjTranspose_eq_transpose_of_trivial]
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_herm, fun z => ?_⟩
    let u : Fin n_x → ℝ := z ∘ Sum.inl
    let x : Fin n_x → ℝ := fun r => z (Sum.inr (Sum.inl r))
    let y : Fin n_x → ℝ := fun r => z (Sum.inr (Sum.inr r))
    have hz_eq : z = Sum.elim u (augState x y) := by
      ext (e | (r | r)) <;> rfl
    let w : Fin n_x → ℝ := x + (1 - ε) • y
    have h_delta_decomp :
        augQuadNormSq (matrixDelta (L i υ) (M i υ)) (augState x y) =
          quadNormSq (W₀ i) w + (ε * (1 - ε)) * quadNormSq (W₀ i) y := by
      rw [augQuadNormSq_matrixDelta (hM_symm i υ)]
      have hLM_eq : L i υ - M i υ = ε • W₀ i := by
        dsimp [L, M]; rw [sub_smul, one_smul, sub_sub_cancel]
      rw [hLM_eq, quadNormSq_smul_matrix]
      dsimp only [M, w]
      rw [quadNormSq_smul_matrix]
      have h_symm_xy : y ⬝ᵥ (W₀ i *ᵥ x) = x ⬝ᵥ (W₀ i *ᵥ y) :=
        dotProduct_mulVec_symm_l4 (hW₀_symm i) y x
      simp only [quadNormSq_def, mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, h_symm_xy]
      ring
    have h_B_eval : B_st *ᵥ augState x y = (Φ * W₀ i) *ᵥ w := by
      dsimp only [B_st, L, M, w]
      rw [Matrix.mul_smul, rowBlocks_mulVec_augState, smul_mulVec, mulVec_add, mulVec_smul]
    have h_eval : star z ⬝ᵥ ((-lemma3StateLMI X_mat Φ (L i υ) (M i υ)) *ᵥ z) =
        quadNormSq X_mat u - 2 * (u ⬝ᵥ ((Φ * W₀ i) *ᵥ w)) + quadNormSq (W₀ i) w +
        (ε * (1 - ε)) * quadNormSq (W₀ i) y := by
      rw [star_trivial, hz_eq, h_st_eq, fromBlocks_mulVec, dotProduct_block]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg]
      have h_cross : augState x y ⬝ᵥ (B_stᵀ *ᵥ u) = u ⬝ᵥ ((Φ * W₀ i) *ᵥ w) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h_B_eval]
      rw [h_B_eval, h_cross]
      change quadNormSq X_mat u + -(u ⬝ᵥ ((Φ * W₀ i) *ᵥ w)) +
        (-(u ⬝ᵥ ((Φ * W₀ i) *ᵥ w)) +
          augQuadNormSq (matrixDelta (L i υ) (M i υ)) (augState x y)) = _
      rw [h_delta_decomp]; ring
    rw [h_eval]
    have h_l2 := (posSemidef_iff_dotProduct_mulVec.mp (hop2.h_state_lmi i 0)).2 (Sum.elim u w)
    have h_l2_eval :
        star (Sum.elim u w) ⬝ᵥ ((-lemma2StateLMI X_mat Φ (W₀ i)) *ᵥ Sum.elim u w) =
          quadNormSq X_mat u - 2 * (u ⬝ᵥ ((Φ * W₀ i) *ᵥ w)) + quadNormSq (W₀ i) w := by
      have h_l2_eq : -lemma2StateLMI X_mat Φ (W₀ i) =
          Matrix.fromBlocks X_mat (-(Φ * W₀ i)) (-(Φ * W₀ i)ᵀ) (W₀ i) := by
        change -(Matrix.fromBlocks (-X_mat) (Φ * W₀ i) (Φ * W₀ i)ᵀ (-W₀ i)) = _
        rw [fromBlocks_neg, neg_neg, neg_neg]
      rw [star_trivial, h_l2_eq, fromBlocks_mulVec, dotProduct_block]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg]
      have h_c : w ⬝ᵥ ((Φ * W₀ i)ᵀ *ᵥ u) = u ⬝ᵥ ((Φ * W₀ i) *ᵥ w) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      rw [h_c]; change quadNormSq X_mat u + -(u ⬝ᵥ ((Φ * W₀ i) *ᵥ w)) +
        (-(u ⬝ᵥ ((Φ * W₀ i) *ᵥ w)) + quadNormSq (W₀ i) w) = _; ring
    rw [h_l2_eval] at h_l2
    have h_tail_nonneg : 0 ≤ (ε * (1 - ε)) * quadNormSq (W₀ i) y :=
      mul_nonneg (mul_nonneg (le_of_lt hε_pos) (le_of_lt h1mε_pos))
        (quadNormSq_nonneg (hW₀ i).posSemidef y)
    linarith
  refine ⟨M, L, E, F, X, Y, ?_, fun _ _ => rfl, hEF, hEF_unit, ?_⟩
  · exact ⟨hM_pos, hL_pos, hop2.hU, hop2.hX, h_dyn, h_in, hop2.h_input_diag, h_st,
      hop2.h_state_diag⟩
  · intro i θ ϑ hθ hϑ
    have hP_eq : blendedP P i θ = σ • (W₀ i)⁻¹ := by
      rw [blendedP_def]; simp only [P, ← Finset.sum_smul, hθ.sum_eq_one, one_smul]
    have hL_eq : blendedL L i ϑ = W₀ i := by
      rw [blendedL_def]; simp only [L, ← Finset.sum_smul, hϑ.sum_eq_one, one_smul]
    apply lemma4_terminal_subset_projectedFeasibleRegion hop2.hσ
    rw [hP_eq, hL_eq, sub_self]
    exact PosSemidef.zero

/-- Counterexample showing that feasibility of **OP2** with rule-dependent terminal matrices
$W_{\imath,\hbar}$ ($W_{0,0} \ne W_{0,1}$) under imperfect premise matching does not imply the
existence of any feasible solution of **OP3** achieving
$\Sigma_{x,\imath} \subseteq \Sigma_{x\xi,\imath}$ for all fuzzy membership weights
$\theta, \vartheta$. -/
theorem lemma4_rule_dependent_W_counterexample :
    ∃ (sys : FMJS 1 2 2 1) (S Φ : SqMat 2) (R : SqMat 1)
      (u_max : Fin 1 → ℝ) (x_max : Fin 2 → ℝ) (σ : ℝ)
      (W : Fin 1 → Fin 2 → SqMat 2) (G : Fin 1 → Fin 1 → SqMat 2)
      (K_tilde : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 2) ℝ)
      (U_mat : SqMat 1) (X_mat : SqMat 2),
      OP2Feasible sys S R Φ u_max x_max σ W G K_tilde U_mat X_mat ∧
      ¬ ∃ (M L : Fin 1 → Fin 1 → SqMat 2)
          (X : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 2) ℝ)
          (Y : Fin 1 → Fin 1 → Fin 1 → Fin 1 → SqMat 2)
          (U_bold : SqMat 1) (X_bold : SqMat 2),
          OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max ∧
          ∀ (i : Fin 1) (θ : Fin 2 → ℝ) (ϑ : Fin 1 → ℝ),
            IsMembershipWeight θ → IsMembershipWeight ϑ →
            terminalConstraintSet (fun j ħ => σ • (W j ħ)⁻¹) σ i θ ⊆
              projectedFeasibleRegion L i ϑ := by
  let A₀ : SqMat 2 := Matrix.of fun r c => if r = 0 ∧ c = 1 then (3 / 2 : ℝ) else 0
  let sys : FMJS 1 2 2 1 :=
    { A := fun _ ħ => if ħ = 0 then A₀ else 0
      B := fun _ _ => 0, P := 1, isTransition := OneMemClass.one_mem _ }
  let S : SqMat 2 := (1 / 10 : ℝ) • 1
  let Φ : SqMat 2 := 1
  let R : SqMat 1 := 1
  let u_max : Fin 1 → ℝ := fun _ => 1
  let x_max : Fin 2 → ℝ := fun _ => 1
  let σ : ℝ := 1
  let W : Fin 1 → Fin 2 → SqMat 2 := fun _ ħ =>
    if ħ = 0 then Matrix.diagonal ![1, (1 / 100 : ℝ)] else 1
  let G : Fin 1 → Fin 1 → SqMat 2 := fun _ _ => Matrix.diagonal ![1, (3 / 5 : ℝ)]
  let K_tilde : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => 0
  let U_mat : SqMat 1 := 1
  let X_mat : SqMat 2 := 1
  have hS : S.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hW : ∀ i ħ, (W i ħ).PosDef := fun i ħ => by
    by_cases hħ : ħ = 0
    · simp only [W, hħ, ↓reduceIte, posDef_diagonal_iff]; intro r; fin_cases r <;> norm_num
    · simp only [W, hħ, ↓reduceIte]; exact Matrix.PosDef.one
  have hG : ∀ i υ, IsUnit (G i υ).det := fun i υ => by
    have hdet : (G i υ).det = 3 / 5 := by simp [G, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hmatG : ∀ ħ, matrixG (G 0 0) (W 0 ħ) =
      Matrix.diagonal ![1, if ħ = 0 then (119 / 100 : ℝ) else 1 / 5] := fun ħ => by
    by_cases hħ : ħ = 0 <;> (ext r c; fin_cases r <;> fin_cases c <;>
      simp [matrixG_def, G, W, hħ]; norm_num)
  have h_op2 : OP2Feasible sys S R Φ u_max x_max σ W G K_tilde U_mat X_mat := by
    refine ⟨hS, Matrix.PosDef.one, by norm_num, hW, hG, Matrix.PosDef.one, Matrix.PosDef.one,
      fun _ => by norm_num, fun _ => by norm_num, ?_, ?_,
      fun e => by fin_cases e; simp [U_mat, u_max], ?_,
      fun f => by fin_cases f <;> simp [X_mat, x_max]⟩
    · intro i ħ υ lam
      rw [Subsingleton.elim i 0, Subsingleton.elim υ 0]
      have h_matG_herm : (matrixG (G 0 0) (W 0 ħ)).IsHermitian := by
        rw [hmatG]; exact isHermitian_diagonal_of_self_adjoint _ (by ext r; simp)
      have h_diag_herm : (terminalLMIDiagBlock W S R σ lam).IsHermitian := by
        change (Matrix.fromBlocks (modeDiagBlock W lam) 0 0
          (Matrix.fromBlocks (σ • S) 0 0 (σ • R))).IsHermitian
        rw [isHermitian_fromBlocks_iff]
        refine ⟨?_, by simp, by simp, ?_⟩
        · ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
          rw [Subsingleton.elim j₁ 0, Subsingleton.elim j₂ 0]
          have hW_symm := (hW 0 lam).isHermitian.eq
          rw [conjTranspose_eq_transpose_of_trivial] at hW_symm
          change (if (0 : Fin 1) = 0 then W 0 lam r₂ r₁ else 0) =
            (if (0 : Fin 1) = 0 then W 0 lam r₁ r₂ else 0)
          simp only [↓reduceIte]
          exact congr_fun (congr_fun hW_symm r₁) r₂
        · rw [isHermitian_fromBlocks_iff]
          exact ⟨by simpa [σ] using hS.isHermitian, by simp, by simp, by simp [σ, R]⟩
      have h_herm : (-lemma1RepairedLMI sys W S R σ G K_tilde 0 ħ 0 lam).IsHermitian := by
        change (-Matrix.fromBlocks (-matrixG (G 0 0) (W 0 ħ))
          (lemma1RepairedBottomLeft sys G K_tilde S R 0 ħ 0)ᵀ
          (lemma1RepairedBottomLeft sys G K_tilde S R 0 ħ 0)
          (-terminalLMIDiagBlock W S R σ lam)).IsHermitian
        rw [fromBlocks_neg, neg_neg, neg_neg, isHermitian_fromBlocks_iff]
        exact ⟨h_matG_herm, by simp [conjTranspose_eq_transpose_of_trivial],
          by simp [conjTranspose_eq_transpose_of_trivial], h_diag_herm⟩
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨h_herm, fun z hz => ?_⟩
      let x : Fin 2 → ℝ := z ∘ Sum.inl
      let y1 : Fin 1 × Fin 2 → ℝ := fun p => z (Sum.inr (Sum.inl p))
      let y2 : Fin 2 → ℝ := fun r => z (Sum.inr (Sum.inr (Sum.inl r)))
      let y3 : Fin 1 → ℝ := fun e => z (Sum.inr (Sum.inr (Sum.inr e)))
      have hz_eq : z = Sum.elim x (Sum.elim y1 (Sum.elim y2 y3)) := by
        ext (r | (⟨j, r⟩ | (r | e))) <;> rfl
      rw [star_trivial, hz_eq]
      change 0 < Sum.elim x (Sum.elim y1 (Sum.elim y2 y3)) ⬝ᵥ
        ((-Matrix.fromBlocks (-matrixG (G 0 0) (W 0 ħ))
          (lemma1RepairedBottomLeft sys G K_tilde S R 0 ħ 0)ᵀ
          (lemma1RepairedBottomLeft sys G K_tilde S R 0 ħ 0)
          (-terminalLMIDiagBlock W S R σ lam)) *ᵥ
          Sum.elim x (Sum.elim y1 (Sum.elim y2 y3)))
      rw [dotProduct_neg_fromBlocks_mulVec, dotProduct_terminalLMIDiagBlock_mulVec]
      have h_xG : x ⬝ᵥ (matrixG (G 0 0) (W 0 ħ) *ᵥ x) =
          x 0 ^ 2 + (if ħ = 0 then (119 / 100 : ℝ) else 1 / 5) * x 1 ^ 2 := by
        rw [hmatG]
        by_cases hħ : ħ = 0 <;>
          simp [hħ, dotProduct, mulVec, Fin.sum_univ_two, Matrix.diagonal] <;> ring
      have h_y2 : y2 ⬝ᵥ (S *ᵥ y2) = (1 / 10 : ℝ) * (y2 0 ^ 2 + y2 1 ^ 2) := by
        simp [S, smul_mulVec, dotProduct, Fin.sum_univ_two]; ring
      have h_y3 : y3 ⬝ᵥ (R *ᵥ y3) = y3 0 ^ 2 := by simp [R, dotProduct]; ring
      have h_y1 : (∑ j : Fin 1, (fun r => y1 (j, r)) ⬝ᵥ (W j lam *ᵥ fun r => y1 (j, r))) =
          y1 (0, 0) ^ 2 + (if lam = 0 then (1 / 100 : ℝ) else 1) * y1 (0, 1) ^ 2 := by
        by_cases hlam : lam = 0 <;>
          simp [W, hlam, dotProduct, mulVec, Fin.sum_univ_two, Matrix.diagonal] <;> ring
      have h_cross :
          Sum.elim y1 (Sum.elim y2 y3) ⬝ᵥ
              (lemma1RepairedBottomLeft sys G K_tilde S R 0 ħ 0 *ᵥ x) =
            (if ħ = 0 then y1 (0, 0) * ((9 / 10 : ℝ) * x 1) else 0) +
              y2 0 * ((1 / 10 : ℝ) * x 0) + y2 1 * ((3 / 50 : ℝ) * x 1) := by
        have h_pi0 : (Real.sqrt (sys.P 0 0) • sys.matrixPi G K_tilde 0 ħ 0) *ᵥ x =
            ![if ħ = 0 then (9 / 10 : ℝ) * x 1 else 0, 0] := by
          ext r
          rw [FMJS.matrixPi_def]
          fin_cases r <;> by_cases hħ : ħ = 0 <;>
            simp [sys, A₀, G, K_tilde, hħ, mulVec, dotProduct, Matrix.mul_apply,
              Matrix.diagonal]; norm_num
        have h_sg : (S * G 0 0) *ᵥ x = ![(1 / 10 : ℝ) * x 0, (3 / 50 : ℝ) * x 1] := by
          ext r; fin_cases r <;>
            simp [S, G, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
              Matrix.diagonal]; norm_num
        have h_rk : (R * K_tilde 0 0) *ᵥ x = 0 := by simp [K_tilde]
        have h_mv : lemma1RepairedBottomLeft sys G K_tilde S R 0 ħ 0 *ᵥ x =
            Sum.elim
              (fun p : Fin 1 × Fin 2 =>
                ((Real.sqrt (sys.P 0 p.1) • sys.matrixPi G K_tilde 0 ħ 0) *ᵥ x) p.2)
              (Sum.elim ((S * G 0 0) *ᵥ x) ((R * K_tilde 0 0) *ᵥ x)) := by
          ext idx
          rcases idx with ⟨j, r⟩ | (r | e) <;> rfl
        rw [h_mv, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, h_sg, h_rk,
          dotProduct_zero, add_zero]
        have h_fst :
            y1 ⬝ᵥ (fun p : Fin 1 × Fin 2 =>
              ((Real.sqrt (sys.P 0 p.1) • sys.matrixPi G K_tilde 0 ħ 0) *ᵥ x) p.2) =
              if ħ = 0 then y1 (0, 0) * ((9 / 10 : ℝ) * x 1) else 0 := by
          simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton]
          have h_eval :
              (∑ r : Fin 2,
                y1 (0, r) * ((Real.sqrt (sys.P 0 0) • sys.matrixPi G K_tilde 0 ħ 0) *ᵥ x) r) =
                ∑ r : Fin 2, y1 (0, r) * (![if ħ = 0 then (9 / 10 : ℝ) * x 1 else 0, 0] r) := by
            simp only [h_pi0]
          rw [h_eval]
          by_cases hħ : ħ = 0 <;> simp [hħ, Fin.sum_univ_two]
        rw [h_fst]
        simp [dotProduct, Fin.sum_univ_two]; ring
      rw [h_xG, h_cross, h_y1, h_y2, h_y3]
      let c : ℝ := if ħ = 0 then 9 / 10 else 0
      let a1 : ℝ := if ħ = 0 then 43 / 125 else 41 / 250
      let w1 : ℝ := if lam = 0 then 1 / 100 else 1
      have ha1_pos : 0 < a1 := by by_cases hħ : ħ = 0 <;> simp [a1, hħ]
      have hw1_pos : 0 < w1 := by by_cases hlam : lam = 0 <;> simp [w1, hlam]
      have h_sos :
          x 0 ^ 2 + (if ħ = 0 then (119 / 100 : ℝ) else 1 / 5) * x 1 ^ 2 -
              2 * ((if ħ = 0 then y1 (0, 0) * ((9 / 10 : ℝ) * x 1) else 0) +
                y2 0 * ((1 / 10 : ℝ) * x 0) + y2 1 * ((3 / 50 : ℝ) * x 1)) +
              (y1 (0, 0) ^ 2 + w1 * y1 (0, 1) ^ 2 +
                σ * ((1 / 10 : ℝ) * (y2 0 ^ 2 + y2 1 ^ 2)) + σ * y3 0 ^ 2) =
            (9 / 10 : ℝ) * x 0 ^ 2 + (1 / 10 : ℝ) * (x 0 - y2 0) ^ 2 +
              a1 * x 1 ^ 2 + (y1 (0, 0) - c * x 1) ^ 2 +
              (1 / 10 : ℝ) * (y2 1 - (3 / 5 : ℝ) * x 1) ^ 2 +
              w1 * y1 (0, 1) ^ 2 + y3 0 ^ 2 := by
        by_cases hħ : ħ = 0 <;> simp [c, a1, σ, hħ] <;> ring
      change 0 < x 0 ^ 2 + (if ħ = 0 then (119 / 100 : ℝ) else 1 / 5) * x 1 ^ 2 -
          2 * ((if ħ = 0 then y1 (0, 0) * ((9 / 10 : ℝ) * x 1) else 0) +
            y2 0 * ((1 / 10 : ℝ) * x 0) + y2 1 * ((3 / 50 : ℝ) * x 1)) +
          (y1 (0, 0) ^ 2 + w1 * y1 (0, 1) ^ 2 +
            σ * ((1 / 10 : ℝ) * (y2 0 ^ 2 + y2 1 ^ 2)) + σ * y3 0 ^ 2)
      rw [h_sos]
      have t0 : 0 ≤ (9 / 10 : ℝ) * x 0 ^ 2 := by positivity
      have t1 : 0 ≤ (1 / 10 : ℝ) * (x 0 - y2 0) ^ 2 := by positivity
      have t2 : 0 ≤ a1 * x 1 ^ 2 := mul_nonneg (le_of_lt ha1_pos) (sq_nonneg _)
      have t3 : 0 ≤ (y1 (0, 0) - c * x 1) ^ 2 := sq_nonneg _
      have t4 : 0 ≤ (1 / 10 : ℝ) * (y2 1 - (3 / 5 : ℝ) * x 1) ^ 2 := by positivity
      have t5 : 0 ≤ w1 * y1 (0, 1) ^ 2 := mul_nonneg (le_of_lt hw1_pos) (sq_nonneg _)
      have t6 : 0 ≤ y3 0 ^ 2 := sq_nonneg _
      have h_nn : 0 ≤ (9 / 10 : ℝ) * x 0 ^ 2 + (1 / 10 : ℝ) * (x 0 - y2 0) ^ 2 +
          a1 * x 1 ^ 2 + (y1 (0, 0) - c * x 1) ^ 2 +
          (1 / 10 : ℝ) * (y2 1 - (3 / 5 : ℝ) * x 1) ^ 2 +
          w1 * y1 (0, 1) ^ 2 + y3 0 ^ 2 := by linarith
      refine lt_of_le_of_ne h_nn (fun heq => hz ?_)
      have hx0_sq : x 0 ^ 2 = 0 := by linarith
      have h0 : x 0 = 0 := sq_eq_zero_iff.mp hx0_sq
      have hax : a1 * x 1 ^ 2 = 0 := by linarith
      have h1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hax).resolve_left (ne_of_gt ha1_pos))
      have hb0_sq : (x 0 - y2 0) ^ 2 = 0 := by linarith
      have hb0 : y2 0 = 0 := by linarith [sq_eq_zero_iff.mp hb0_sq]
      have ha0_sq : (y1 (0, 0) - c * x 1) ^ 2 = 0 := by linarith
      have ha0 : y1 (0, 0) = 0 := by
        have h := sq_eq_zero_iff.mp ha0_sq; rw [h1, mul_zero, sub_zero] at h; exact h
      have hb1_sq : (y2 1 - (3 / 5 : ℝ) * x 1) ^ 2 = 0 := by linarith
      have hb1 : y2 1 = 0 := by
        have h := sq_eq_zero_iff.mp hb1_sq; rw [h1, mul_zero, sub_zero] at h; exact h
      have hwa : w1 * y1 (0, 1) ^ 2 = 0 := by linarith
      have ha1 : y1 (0, 1) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hwa).resolve_left (ne_of_gt hw1_pos))
      have hc0 : y3 0 = 0 := sq_eq_zero_iff.mp (by linarith : y3 0 ^ 2 = 0)
      ext idx
      rcases idx with r | (⟨j, r⟩ | (r | e))
      · fin_cases r <;> assumption
      · rw [Subsingleton.elim j 0]; fin_cases r <;> assumption
      · fin_cases r <;> assumption
      · rw [Subsingleton.elim e 0]; exact hc0
    · intro i ħ υ
      rw [Subsingleton.elim i 0, Subsingleton.elim υ 0]
      have h_eq : -lemma2InputLMI U_mat (K_tilde 0 0) (G 0 0) (W 0 ħ) =
          Matrix.fromBlocks (1 : SqMat 1) 0 0 (matrixG (G 0 0) (W 0 ħ)) := by
        change -(Matrix.fromBlocks (-U_mat) (K_tilde 0 0) (K_tilde 0 0)ᵀ
          (-matrixG (G 0 0) (W 0 ħ))) = _
        simp [U_mat, K_tilde, fromBlocks_neg]
      rw [h_eq]
      have h_matG_psd : (matrixG (G 0 0) (W 0 ħ)).PosSemidef := by
        rw [hmatG, posSemidef_diagonal_iff]
        intro r; by_cases hħ : ħ = 0 <;> fin_cases r <;> simp [hħ]; norm_num
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_fromBlocks_iff.mpr
        ⟨isHermitian_one, by simp, by simp, h_matG_psd.isHermitian⟩, fun z => ?_⟩
      rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
      simp only [zero_mulVec, add_zero, zero_add]
      exact add_nonneg
        ((posSemidef_iff_dotProduct_mulVec.mp Matrix.PosDef.one.posSemidef).2 (z ∘ Sum.inl))
        ((posSemidef_iff_dotProduct_mulVec.mp h_matG_psd).2 (z ∘ Sum.inr))
    · intro i ħ
      rw [Subsingleton.elim i 0]
      have hW_symm : (W 0 ħ)ᵀ = W 0 ħ := by
        have h := (hW 0 ħ).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
      have h_eq : -lemma2StateLMI X_mat Φ (W 0 ħ) =
          -Matrix.fromBlocks (-(1 : SqMat 2)) (W 0 ħ)ᵀ (W 0 ħ) (-W 0 ħ) := by
        change -(Matrix.fromBlocks (-X_mat) (Φ * W 0 ħ) (Φ * W 0 ħ)ᵀ (-W 0 ħ)) = _
        simp [X_mat, Φ, hW_symm]
      have h_herm : (-lemma2StateLMI X_mat Φ (W 0 ħ)).IsHermitian := by
        rw [h_eq, fromBlocks_neg, neg_neg, neg_neg, isHermitian_fromBlocks_iff]
        exact ⟨isHermitian_one, by simp [conjTranspose_eq_transpose_of_trivial],
          by simp [conjTranspose_eq_transpose_of_trivial], (hW 0 ħ).isHermitian⟩
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨h_herm, fun z => ?_⟩
      let u : Fin 2 → ℝ := z ∘ Sum.inl
      let x : Fin 2 → ℝ := z ∘ Sum.inr
      have hz_eq : z = Sum.elim u x := by ext (r | r) <;> rfl
      rw [star_trivial, hz_eq, h_eq, dotProduct_neg_fromBlocks_mulVec]
      by_cases hħ : ħ = 0
      · have h_ev : u ⬝ᵥ ((1 : SqMat 2) *ᵥ u) - 2 * (x ⬝ᵥ (W 0 ħ *ᵥ u)) + x ⬝ᵥ (W 0 ħ *ᵥ x) =
            (u 0 - x 0) ^ 2 + (1 / 100 : ℝ) * (u 1 - x 1) ^ 2 + (99 / 100 : ℝ) * u 1 ^ 2 := by
          simp [W, hħ, dotProduct, mulVec, Fin.sum_univ_two, Matrix.diagonal]; ring
        rw [h_ev]; positivity
      · have h_ev : u ⬝ᵥ ((1 : SqMat 2) *ᵥ u) - 2 * (x ⬝ᵥ (W 0 ħ *ᵥ u)) + x ⬝ᵥ (W 0 ħ *ᵥ x) =
            (u 0 - x 0) ^ 2 + (u 1 - x 1) ^ 2 := by
          simp [W, hħ, dotProduct, mulVec, Fin.sum_univ_two]; ring
        rw [h_ev]; positivity
  refine ⟨sys, S, Φ, R, u_max, x_max, σ, W, G, K_tilde, U_mat, X_mat, h_op2, ?_⟩
  rintro ⟨M, L, X, Y, U_bold, X_bold, h_op3, h_sub⟩
  rcases h_op3 with ⟨_, hL_pos, _, hX_pos, h_dyn, _, _, h_st, h_st_diag⟩
  let L₀ : SqMat 2 := L 0 0
  let M₀ : SqMat 2 := M 0 0
  have hL₀_pos : L₀.PosDef := hL_pos 0 0
  have hL₀_symm : L₀ᵀ = L₀ := by
    have h := hL₀_pos.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hL₀_unit : IsUnit L₀.det := isUnit_iff_ne_zero.mpr (ne_of_gt hL₀_pos.det_pos)
  have hL₀_diag_le : ∀ f : Fin 2, L₀ f f ≤ 1 := fun f => by
    let e : Fin 2 → ℝ := Pi.single f 1
    let a : ℝ := L₀ f f
    let b : ℝ := X_bold f f
    let z : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → ℝ := Sum.elim (a • e) (augState (b • e) 0)
    have h_psd := (posSemidef_iff_dotProduct_mulVec.mp (h_st 0 0)).2 z
    rw [star_trivial] at h_psd
    have h_st_eq : -lemma3StateLMI X_bold Φ L₀ M₀ =
        Matrix.fromBlocks X_bold (-(rowBlocks (Φ * L₀) (Φ * M₀)))
          (-(rowBlocks (Φ * L₀) (Φ * M₀))ᵀ) (matrixDelta L₀ M₀) := by
      change -(Matrix.fromBlocks (-X_bold) (rowBlocks (Φ * L₀) (Φ * M₀))
        (rowBlocks (Φ * L₀) (Φ * M₀))ᵀ (-matrixDelta L₀ M₀)) = _
      rw [fromBlocks_neg, neg_neg, neg_neg]
    rw [h_st_eq] at h_psd
    dsimp only [z] at h_psd
    rw [fromBlocks_mulVec, dotProduct_block] at h_psd
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg]
      at h_psd
    have h1 : (a • e) ⬝ᵥ (X_bold *ᵥ (a • e)) = a ^ 2 * b := by
      simp [e, b, smul_dotProduct, mulVec_smul, single_dotProduct, mulVec_single]; ring
    have h2 : (a • e) ⬝ᵥ (rowBlocks (Φ * L₀) (Φ * M₀) *ᵥ augState (b • e) 0) = a ^ 2 * b := by
      rw [rowBlocks_mulVec_augState, mulVec_zero, add_zero]
      simp [Φ, e, a, smul_dotProduct, mulVec_smul, single_dotProduct, mulVec_single]; ring
    have h3 : augState (b • e) 0 ⬝ᵥ ((rowBlocks (Φ * L₀) (Φ * M₀))ᵀ *ᵥ (a • e)) = a ^ 2 * b := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h2]
    have h4 : augState (b • e) 0 ⬝ᵥ (matrixDelta L₀ M₀ *ᵥ augState (b • e) 0) = b ^ 2 * a := by
      rw [matrixDelta_def, augState_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [e, a, smul_dotProduct, mulVec_smul, single_dotProduct, mulVec_single]; ring
    rw [h1, h2, h3, h4] at h_psd
    have ha_pos : 0 < a := hL₀_pos.diag_pos (i := f)
    have hb_pos : 0 < b := hX_pos.diag_pos (i := f)
    have hle : a ≤ b := by nlinarith [mul_pos ha_pos hb_pos]
    exact hle.trans (by simpa [b, x_max] using h_st_diag f)
  have hL₀_inv_diag_le : ∀ f : Fin 2, (L₀⁻¹) f f ≤ 1 := fun f => by
    let θ₁ : Fin 2 → ℝ := ![0, 1]
    let ϑ₁ : Fin 1 → ℝ := fun _ => 1
    have hθ₁ : IsMembershipWeight θ₁ :=
      ⟨fun k => by fin_cases k <;> norm_num [θ₁], by simp [θ₁, Fin.sum_univ_two]⟩
    have hϑ₁ : IsMembershipWeight ϑ₁ := ⟨fun _ => by norm_num [ϑ₁], by simp [ϑ₁]⟩
    have h_blP : blendedP (fun j ħ => σ • (W j ħ)⁻¹) 0 θ₁ = 1 := by
      rw [blendedP_def, Fin.sum_univ_two]; simp [θ₁, σ, W]
    have h_blL : blendedL L 0 ϑ₁ = L₀ := by simp [blendedL_def, ϑ₁, L₀]
    let e : Fin 2 → ℝ := Pi.single f 1
    have he_mem : e ∈ terminalConstraintSet (fun j ħ => σ • (W j ħ)⁻¹) σ 0 θ₁ := by
      rw [mem_terminalConstraintSet_iff, h_blP, quadNormSq_one_eq_dotProduct_self]; simp [e, σ]
    have he_proj := h_sub 0 θ₁ ϑ₁ hθ₁ hϑ₁ he_mem
    rw [mem_projectedFeasibleRegion_iff, h_blL] at he_proj
    simpa [quadNormSq_def, e] using he_proj
  have hL₀_eq_one : L₀ = 1 := by
    have h_col : ∀ f : Fin 2, L₀ *ᵥ Pi.single f (1 : ℝ) = Pi.single f 1 := fun f => by
      let e : Fin 2 → ℝ := Pi.single f 1
      let d : Fin 2 → ℝ := L₀ *ᵥ e - e
      have h_linv_d : L₀⁻¹ *ᵥ d = e - L₀⁻¹ *ᵥ e := by
        simp only [d, mulVec_sub, mulVec_mulVec, nonsing_inv_mul L₀ hL₀_unit, one_mulVec]
      have h_cross : (L₀ *ᵥ e) ⬝ᵥ (L₀⁻¹ *ᵥ e) = 1 := by
        rw [dotProduct_comm, dotProduct_mulVec_symm_l4 hL₀_symm, mulVec_mulVec,
          mul_nonsing_inv L₀ hL₀_unit, one_mulVec]; simp [e]
      have h_quad : quadNormSq L₀⁻¹ d = L₀ f f - 2 + (L₀⁻¹) f f := by
        rw [quadNormSq_def, h_linv_d]; dsimp only [d]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h_cross]
        have h1 : (L₀ *ᵥ e) ⬝ᵥ e = L₀ f f := by rw [dotProduct_comm]; simp [e]
        have h2 : e ⬝ᵥ e = 1 := by simp [e]
        have h3 : e ⬝ᵥ (L₀⁻¹ *ᵥ e) = (L₀⁻¹) f f := by simp [e]
        rw [h1, h2, h3]; ring
      exact sub_eq_zero.mp (by_contra fun hd_ne => by
        have hpos : 0 < quadNormSq L₀⁻¹ d := quadNormSq_pos hL₀_pos.inv hd_ne
        linarith [hL₀_diag_le f, hL₀_inv_diag_le f])
    ext r c
    simpa [mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using congr_fun (h_col c) r
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  let w : Fin 2 → ℝ := ![3 / 2, 0]
  let u_vec : AugVec 2 := augState e₁ 0
  let v_vec : ModeAugIdx 1 2 → ℝ := fun p => augState w 0 p.2
  let z : (Fin 2 ⊕ Fin 2) ⊕ ModeAugIdx 1 2 → ℝ := Sum.elim u_vec v_vec
  have hz_ne : z ≠ 0 := fun hz => by
    have h1 := congr_fun hz (Sum.inl (Sum.inl 1)); simp [z, u_vec, augState_def, e₁] at h1
  have h_dyn_pos := (posDef_iff_dotProduct_mulVec.mp (h_dyn 0 0 0 0)).2 hz_ne
  rw [star_trivial] at h_dyn_pos
  let B_dyn := modeBlockCol (fun j => Real.sqrt (sys.P 0 j) •
    matrixGamma (sys.tildePi (recoveredGain K_tilde G) 0 0 0) (sys.B 0 0) L₀ M₀ (X 0 0)
      (Y 0 j 0 0))
  have h_dyn_eq : -lemma3DynLMI sys (recoveredGain K_tilde G) L M X Y 0 0 0 0 =
      -Matrix.fromBlocks (-matrixDelta L₀ M₀) B_dynᵀ B_dyn
        (-modeBlockDiag (fun j => matrixDelta (L j 0) (M j 0))) := by
    change -(Matrix.fromBlocks (-matrixDelta L₀ M₀) B_dynᵀ B_dyn
      (modeBlockDiag (fun j => -matrixDelta (L j 0) (M j 0)))) = _
    simp [modeBlockDiag_neg]
  rw [h_dyn_eq] at h_dyn_pos
  dsimp only [z] at h_dyn_pos
  rw [dotProduct_neg_fromBlocks_mulVec] at h_dyn_pos
  have h_uAu : u_vec ⬝ᵥ (matrixDelta L₀ M₀ *ᵥ u_vec) = 1 := by
    rw [hL₀_eq_one, matrixDelta_def]
    simp [u_vec, augState_def, e₁]
  have h_vDv : v_vec ⬝ᵥ (modeBlockDiag (fun j => matrixDelta (L j 0) (M j 0)) *ᵥ v_vec) =
      9 / 4 := by
    have h_mb := dotProduct_modeBlockDiag_mulVec (fun j : Fin 1 => matrixDelta (L j 0) (M j 0))
      (fun _ => augState w 0)
    change (fun q : ModeAugIdx 1 2 => augState w 0 q.2) ⬝ᵥ
      (modeBlockDiag (fun j => matrixDelta (L j 0) (M j 0)) *ᵥ fun q => augState w 0 q.2) = _
    rw [h_mb, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, augQuadNormSq_def]
    change augState w 0 ⬝ᵥ (matrixDelta L₀ M₀ *ᵥ augState w 0) = _
    rw [hL₀_eq_one, matrixDelta_def, augState_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp [w, dotProduct, Fin.sum_univ_two]; norm_num
  have h_vBu : v_vec ⬝ᵥ (B_dyn *ᵥ u_vec) = 9 / 4 := by
    have h_tp : sys.tildePi (recoveredGain K_tilde G) 0 0 0 = sys.A 0 0 := by
      simp [FMJS.tildePi_def, sys]
    have h_Ae1 : sys.A 0 0 *ᵥ e₁ = w := by
      ext r; fin_cases r <;> simp [sys, A₀, e₁, w, mulVec, dotProduct]
    have hB0 : sys.B 0 0 = 0 := rfl
    simp only [v_vec, dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, modeBlockCol_mulVec, B_dyn]
    change augState w 0 ⬝ᵥ
      ((Real.sqrt (sys.P 0 0) • matrixGamma (sys.tildePi (recoveredGain K_tilde G) 0 0 0)
        (sys.B 0 0) L₀ M₀ (X 0 0) (Y 0 0 0 0)) *ᵥ augState e₁ 0) = 9 / 4
    have hP00 : Real.sqrt (sys.P 0 0) = 1 := by simp [sys]
    rw [hP00, one_smul, h_tp, hB0, hL₀_eq_one, matrixGamma_def, augState_def, augState_def,
      fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_dotProduct, add_zero, mulVec_zero,
      Matrix.mul_one, Matrix.zero_mul, add_zero]
    rw [h_Ae1]; simp [w, dotProduct, Fin.sum_univ_two]; norm_num
  rw [h_uAu, h_vDv, h_vBu] at h_dyn_pos
  norm_num at h_dyn_pos

end Papers.arxiv_2408_14759
