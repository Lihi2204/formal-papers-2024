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

public import Papers.arxiv_2408_14759.MovingHorizon

/-!
# Counterexample for Pathwise Recursive OP5 Feasibility in Theorem 1

This module proves `theorem1_pathwise_op5_feasibility_counterexample`, showing in a non-degenerate
$N = 2, t = 1, v = 1, n_x = 1, n_u = 1$ T–S fuzzy Markovian jump system ($p_{00} = p_{01} = 1/2$)
that offline synthesis `syn : DPOMPCSynthesis sys 1` (**OP2**–**OP4**) and initial **OP5**
feasibility at $(s = 0, \zeta_0 = 0, x_0, \eta_0)$ do not imply **OP5** feasibility at $s = 1$
along the positive-probability jump $\zeta_0 = 0 \to \zeta_1 = 1$ when `h_path_contract` is omitted
(giving `op5FeasibleSet (blendedCalP syn.calP (ζ 1) (ϑ_fn x₁)) x₁ = ∅`).
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

private theorem pos_sum_mul_sq {k : ℕ} {w v : Fin k → ℝ}
    (hw : ∀ m, 0 < w m) (hv : ∃ m, v m ≠ 0) :
    0 < ∑ m : Fin k, w m * v m ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := hv
  exact lt_of_lt_of_le (mul_pos (hw m₀) (sq_pos_of_ne_zero hm₀))
    (Finset.single_le_sum (fun m _ => mul_nonneg (le_of_lt (hw m)) (sq_nonneg (v m)))
      (Finset.mem_univ m₀))

private theorem inv_smul_one_sqMat1 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : SqMat 1))⁻¹ = c⁻¹ • (1 : SqMat 1) :=
  inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, one_mul])

private noncomputable def pathwiseCESys : FMJS 2 1 1 1 where
  A := fun _ _ => (1 / 2 : ℝ) • (1 : SqMat 1)
  B := fun _ _ => (1 : SqMat 1)
  P := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  isTransition := ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
    by ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]⟩

private theorem pathwiseCESys_P_pos (a b : Fin 2) : 0 < pathwiseCESys.P a b := by
  fin_cases a <;> fin_cases b <;> norm_num [pathwiseCESys]

private theorem pathwiseCE_op2 :
    OP2Feasible (v := 1) pathwiseCESys ((1 / 2 : ℝ) • 1) 1 1 (fun _ => 1) (fun _ => 10) 1
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0) 1 ((10 : ℝ) • 1) := by
  have hG1 : matrixG (1 : SqMat 1) 1 = 1 := by
    rw [matrixG_def]; ext r c; obtain rfl := Subsingleton.elim r 0
    obtain rfl := Subsingleton.elim c 0; simp
  refine ⟨PosDef.one.smul (by norm_num), PosDef.one, by norm_num, fun _ _ => PosDef.one,
    fun _ _ => by simp, PosDef.one, PosDef.one.smul (by norm_num), fun _ => by norm_num,
    fun _ => by norm_num, ?_, ?_, fun e => by obtain rfl := Subsingleton.elim e 0; norm_num,
    ?_, fun f => by obtain rfl := Subsingleton.elim f 0; simp; norm_num⟩
  · intro i ħ υ lam
    obtain rfl := Subsingleton.elim ħ 0; obtain rfl := Subsingleton.elim υ 0
    obtain rfl := Subsingleton.elim lam 0
    have hD1 : (modeDiagBlock (fun (_ : Fin 2) (_ : Fin 1) => (1 : SqMat 1)) 0 :
        Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) = 1 := by
      ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
      obtain rfl := Subsingleton.elim r₁ 0; obtain rfl := Subsingleton.elim r₂ 0
      fin_cases j₁ <;> fin_cases j₂ <;> simp [modeDiagBlock_apply]
    have h_herm : (-lemma1RepairedLMI (v := 1) pathwiseCESys (fun _ _ => 1)
        ((1 / 2 : ℝ) • 1) 1 1 (fun _ _ => 1) (fun _ _ => 0) i 0 0 0).IsHermitian := by
      rw [lemma1RepairedLMI_def, isHermitian_neg_iff, isHermitian_fromBlocks_iff]
      refine ⟨(matrixG_isHermitian _ isHermitian_one).neg,
        by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
      rw [isHermitian_neg_iff]
      change (Matrix.fromBlocks
        (modeDiagBlock (fun (_ : Fin 2) (_ : Fin 1) => (1 : SqMat 1)) 0) 0 0
        (Matrix.fromBlocks ((1 : ℝ) • ((1 / 2 : ℝ) • 1)) 0 0 ((1 : ℝ) • 1))).IsHermitian
      rw [hD1]; simp only [one_smul]; rw [isHermitian_fromBlocks_iff]
      exact ⟨isHermitian_one, by simp, by simp, isHermitian_fromBlocks_iff.mpr
        ⟨(PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)).isHermitian,
          by simp, by simp, isHermitian_one⟩⟩
    rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z hz => ?_⟩
    let x := z ∘ Sum.inl; let y₁ := fun p => z (Sum.inr (Sum.inl p))
    let y₂ := fun r => z (Sum.inr (Sum.inr (Sum.inl r)))
    let y₃ := fun e => z (Sum.inr (Sum.inr (Sum.inr e)))
    have hB_mv : lemma1RepairedBottomLeft (v := 1) pathwiseCESys (fun _ _ => 1) (fun _ _ => 0)
        ((1 / 2 : ℝ) • 1) 1 i 0 0 *ᵥ x =
        Sum.elim (fun _ : Fin 2 × Fin 1 => Real.sqrt (1 / 2) * (1 / 2) * x 0)
          (Sum.elim ((1 / 2 : ℝ) • x) 0) := by
      ext (⟨j, r⟩ | (r | e)) <;> simp only [Fin.eq_zero]
      · change ((Real.sqrt (pathwiseCESys.P i j) •
            pathwiseCESys.matrixPi _ _ i 0 0) *ᵥ x) 0 = _
        have hPij : pathwiseCESys.P i j = 1 / 2 := by
          fin_cases i <;> fin_cases j <;> norm_num [pathwiseCESys]
        rw [FMJS.matrixPi_def, hPij]; simp [pathwiseCESys, mulVec, dotProduct]
      · change ((((1 / 2 : ℝ) • (1 : SqMat 1)) * 1) *ᵥ x) 0 = _; simp [smul_mulVec]
      · change (((1 : SqMat 1) * 0) *ᵥ x) 0 = 0; simp
    rw [star_trivial, show z = Sum.elim x (Sum.elim y₁ (Sum.elim y₂ y₃)) from by
        ext (r | (⟨j, r⟩ | (r | e))) <;> rfl,
      lemma1RepairedLMI_def, dotProduct_neg_fromBlocks_mulVec,
      dotProduct_terminalLMIDiagBlock_mulVec, hB_mv, sumElim_dotProduct_sumElim,
      sumElim_dotProduct_sumElim, hG1]
    simp only [one_mulVec, smul_mulVec, one_mul, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.zero_apply, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    let w : Fin 5 → ℝ := ![1, 1, 1 / 2, 1, 1 / 4]
    let v : Fin 5 → ℝ := ![y₁ (0, 0) - Real.sqrt (1 / 2) / 2 * x 0,
      y₁ (1, 0) - Real.sqrt (1 / 2) / 2 * x 0, y₂ 0 - x 0, y₃ 0, x 0]
    have h_id : x 0 * x 0 - 2 * ((y₁ (0, 0) * (Real.sqrt (1 / 2) * (1 / 2) * x 0) +
        y₁ (1, 0) * (Real.sqrt (1 / 2) * (1 / 2) * x 0)) + y₂ 0 * ((1 / 2 : ℝ) * x 0)) +
        ((y₁ (0, 0) * y₁ (0, 0) + y₁ (1, 0) * y₁ (1, 0)) +
        y₂ 0 * ((1 / 2 : ℝ) * y₂ 0) + y₃ 0 * y₃ 0) = ∑ m : Fin 5, w m * v m ^ 2 := by
      simp only [Fin.sum_univ_five, w, v]
      dsimp
      ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    rw [h_id]
    refine pos_sum_mul_sq (fun m => by fin_cases m <;> norm_num [w]) ?_
    by_contra h0; simp only [not_exists, not_not, Fin.forall_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, v] at h0
    apply hz; ext (r | (⟨j, r⟩ | (r | r))) <;> obtain rfl := Subsingleton.elim r 0 <;>
      dsimp [x, y₁, y₂, y₃] at h0 ⊢
    · exact h0.2.2.2.2
    · fin_cases j
      · change z (Sum.inr (Sum.inl (0, 0))) = 0
        linear_combination h0.1 + Real.sqrt (1 / 2) / 2 * h0.2.2.2.2
      · change z (Sum.inr (Sum.inl (1, 0))) = 0
        linear_combination h0.2.1 + Real.sqrt (1 / 2) / 2 * h0.2.2.2.2
    · linear_combination h0.2.2.1 + h0.2.2.2.2
    · exact h0.2.2.2.1
  · intro _ _ _
    exact (show -lemma2InputLMI (1 : SqMat 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 1 by
      rw [lemma2InputLMI_def, hG1, transpose_zero, fromBlocks_neg, neg_neg, neg_zero,
        fromBlocks_one]) ▸ PosDef.one.posSemidef
  · intro _ _
    have h_st : -lemma2StateLMI ((10 : ℝ) • (1 : SqMat 1)) 1 1 =
        Matrix.fromBlocks ((10 : ℝ) • 1) (-1) (-1) 1 := by
      rw [lemma2StateLMI_def, mul_one, transpose_one, fromBlocks_neg, neg_neg, neg_neg]
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨h_st ▸ isHermitian_fromBlocks_iff.mpr
      ⟨(PosDef.one.smul (by norm_num : (0 : ℝ) < 10)).isHermitian,
        by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], isHermitian_one⟩, fun z => ?_⟩
    rw [h_st, star_trivial, show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from by
        ext (r | r) <;> rfl,
      fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, neg_mulVec, one_mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    dsimp
    nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inl 0) - z (Sum.inr 0))]

private theorem pathwiseCE_dynLMI
    (M_ce L_ce : Fin 2 → Fin 1 → SqMat 1)
    (hM : M_ce = fun i _ => (if i = 0 then (4 : ℝ) else 7 / 4) • 1)
    (hL : L_ce = fun i _ => (if i = 0 then (9 : ℝ) else 2) • 1)
    (i : Fin 2) (ħ υ ω : Fin 1) :
    (-lemma3DynLMI pathwiseCESys 0 L_ce M_ce 0 0 i ħ υ ω).PosDef := by
  subst hM hL
  obtain rfl := Subsingleton.elim ħ 0; obtain rfl := Subsingleton.elim υ 0
  obtain rfl := Subsingleton.elim ω 0
  have h_herm : (-lemma3DynLMI pathwiseCESys 0
      (fun i (_ : Fin 1) => (if i = 0 then (9 : ℝ) else 2) • (1 : SqMat 1))
      (fun i (_ : Fin 1) => (if i = 0 then (4 : ℝ) else 7 / 4) • (1 : SqMat 1))
      0 0 i 0 0 0).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, lemma3DynLMI_def]
    simp_rw [matrixDelta_def, matrixGamma_def, FMJS.tildePi_def]
    ext (r | ⟨j₁, r⟩) (c | ⟨j₂, c⟩)
    · fin_cases r <;> fin_cases c <;> simp [pathwiseCESys]
    · fin_cases r <;> fin_cases c <;> fin_cases j₂ <;> simp [modeBlockCol_apply, pathwiseCESys]
    · fin_cases r <;> fin_cases c <;> fin_cases j₁ <;> simp [modeBlockCol_apply, pathwiseCESys]
    · fin_cases r <;> fin_cases c <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [modeBlockDiag_apply, pathwiseCESys]
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z hz => ?_⟩
  let ξ := z ∘ Sum.inl; let y : Fin 2 → AugVec 1 := fun j r => z (Sum.inr (j, r))
  let x₀ := ξ (Sum.inl 0); let η₀ := ξ (Sum.inr 0)
  let x₁₀ := y 0 (Sum.inl 0); let η₁₀ := y 0 (Sum.inr 0)
  let x₁₁ := y 1 (Sum.inl 0); let η₁₁ := y 1 (Sum.inr 0)
  rw [star_trivial, show z = Sum.elim ξ (fun q : ModeAugIdx 2 1 => y q.1 q.2) from by
      ext (r | ⟨j, r⟩) <;> rfl,
    lemma3DynLMI_def, ← modeBlockDiag_neg, dotProduct_neg_fromBlocks_mulVec,
    dotProduct_modeBlockDiag_mulVec]
  have hB : (fun q : ModeAugIdx 2 1 => y q.1 q.2) ⬝ᵥ
      (modeBlockCol (fun j => Real.sqrt (pathwiseCESys.P i j) •
        matrixGamma (pathwiseCESys.tildePi (v := 1) 0 i 0 0) (pathwiseCESys.B i 0)
          ((if i = 0 then (9 : ℝ) else 2) • 1)
          ((if i = 0 then (4 : ℝ) else 7 / 4) • 1)
          ((0 : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) i 0)
          ((0 : Fin 2 → Fin 2 → Fin 1 → Fin 1 → SqMat 1) i j 0 0)) *ᵥ ξ) =
      Real.sqrt (1 / 2) * (1 / 2) * (x₁₀ + η₁₀ + (x₁₁ + η₁₁)) *
        ((if i = 0 then (9 : ℝ) else 2) * x₀ + (if i = 0 then (4 : ℝ) else 7 / 4) * η₀) := by
    have hPi : pathwiseCESys.tildePi (v := 1) 0 i 0 0 = (1 / 2 : ℝ) • (1 : SqMat 1) := by
      ext r c; obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim c 0
      simp [FMJS.tildePi_def, pathwiseCESys]
    have hP (j : Fin 2) : pathwiseCESys.P i j = 1 / 2 := by
      fin_cases i <;> fin_cases j <;> simp [pathwiseCESys]
    have hB1 : pathwiseCESys.B i 0 = 1 := by simp [pathwiseCESys]
    rw [hPi, hB1]; simp_rw [hP]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, modeBlockCol_apply,
      mulVec, matrixGamma_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    dsimp [x₀, η₀, x₁₀, η₁₀, x₁₁, η₁₁]; ring
  have hD : (∑ j : Fin 2, augQuadNormSq (matrixDelta
      ((if j = 0 then (9 : ℝ) else 2) • 1)
      ((if j = 0 then (4 : ℝ) else 7 / 4) • 1)) (y j)) =
      (5 * x₁₀ ^ 2 + 4 * (x₁₀ + η₁₀) ^ 2) +
        ((1 / 4 : ℝ) * x₁₁ ^ 2 + (7 / 4 : ℝ) * (x₁₁ + η₁₁) ^ 2) := by
    rw [Fin.sum_univ_two]
    simp only [augQuadNormSq_def, matrixDelta_def, dotProduct, mulVec, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    dsimp [x₁₀, η₁₀, x₁₁, η₁₁]; norm_num; ring
  have hTop : ξ ⬝ᵥ (matrixDelta ((if i = 0 then (9 : ℝ) else 2) • 1)
      ((if i = 0 then (4 : ℝ) else 7 / 4) • 1) *ᵥ ξ) =
      (if i = 0 then (9 : ℝ) else 2) * x₀ ^ 2 +
        2 * (if i = 0 then (4 : ℝ) else 7 / 4) * x₀ * η₀ +
        (if i = 0 then (4 : ℝ) else 7 / 4) * η₀ ^ 2 := by
    simp only [dotProduct, mulVec, matrixDelta_def, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul]
    dsimp [x₀, η₀]; ring
  rw [hTop, hB, hD]
  let l : ℝ := if i = 0 then 9 else 2
  let m : ℝ := if i = 0 then 4 else 7 / 4
  let c₅ : ℝ := if i = 0 then 33 / 224 else 15 / 32
  let c₆ : ℝ := if i = 0 then 85 / 132 else 178 / 735
  let r₅ : ℝ := if i = 0 then 280 / 33 else 32 / 105
  let u : ℝ := l * x₀ + m * η₀
  let w : Fin 6 → ℝ := ![5, 1 / 4, 4, 7 / 4, c₅, c₆]
  let v : Fin 6 → ℝ := ![x₁₀, x₁₁, x₁₀ + η₁₀ - Real.sqrt (1 / 2) / 8 * u,
    x₁₁ + η₁₁ - Real.sqrt (1 / 2) / (7 / 2) * u, u - r₅ * x₀, x₀]
  have h_id : (l * x₀ ^ 2 + 2 * m * x₀ * η₀ + m * η₀ ^ 2) -
      2 * (Real.sqrt (1 / 2) * (1 / 2) * (x₁₀ + η₁₀ + (x₁₁ + η₁₁)) * (l * x₀ + m * η₀)) +
      ((5 * x₁₀ ^ 2 + 4 * (x₁₀ + η₁₀) ^ 2) +
        ((1 / 4 : ℝ) * x₁₁ ^ 2 + (7 / 4 : ℝ) * (x₁₁ + η₁₁) ^ 2)) =
      ∑ k : Fin 6, w k * v k ^ 2 := by
    simp only [Fin.sum_univ_six, w, v]
    dsimp
    fin_cases i <;> dsimp [l, m, c₅, c₆, r₅, u] <;>
      (ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring)
  rw [h_id]
  refine pos_sum_mul_sq (fun k => by fin_cases k <;> fin_cases i <;> norm_num [w, c₅, c₆]) ?_
  by_contra h0; simp only [not_exists, not_not, Fin.forall_fin_succ, Fin.isValue,
    IsEmpty.forall_iff, and_true, v, Matrix.cons_val_zero, Matrix.cons_val_succ] at h0
  dsimp [x₀, η₀, x₁₀, η₁₀, x₁₁, η₁₁, ξ, y] at h0
  have hx0 : z (Sum.inl (Sum.inl 0)) = 0 := h0.2.2.2.2.2
  have hu0 : l * z (Sum.inl (Sum.inl 0)) + m * z (Sum.inl (Sum.inr 0)) = 0 := by
    dsimp [u, x₀, η₀, ξ] at h0
    linear_combination h0.2.2.2.2.1 + r₅ * hx0
  have hm_ne : m ≠ 0 := by fin_cases i <;> norm_num [m]
  have hη0 : z (Sum.inl (Sum.inr 0)) = 0 := by
    have : m * z (Sum.inl (Sum.inr 0)) = 0 := by linear_combination hu0 - l * hx0
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  apply hz; ext ((r | r) | ⟨j, r | r⟩) <;> obtain rfl := Subsingleton.elim r 0 <;>
    simp only [Pi.zero_apply]
  · exact hx0
  · exact hη0
  · fin_cases j
    · exact h0.1
    · exact h0.2.1
  · fin_cases j
    · change z (Sum.inr (0, Sum.inr 0)) = 0
      dsimp [u, x₀, η₀, ξ] at h0
      linear_combination h0.2.2.1 - h0.1 + Real.sqrt (1 / 2) / 8 * hu0
    · change z (Sum.inr (1, Sum.inr 0)) = 0
      dsimp [u, x₀, η₀, ξ] at h0
      linear_combination h0.2.2.2.1 - h0.2.1 + Real.sqrt (1 / 2) / (7 / 2) * hu0

private noncomputable def pathwiseCEM : Fin 2 → Fin 1 → SqMat 1 :=
  fun i _ => (if i = 0 then (4 : ℝ) else 7 / 4) • 1

private noncomputable def pathwiseCEL : Fin 2 → Fin 1 → SqMat 1 :=
  fun i _ => (if i = 0 then (9 : ℝ) else 2) • 1

private noncomputable def pathwiseCECtrl : DPOController 2 1 1 1 :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

private theorem pathwiseCE_op3 :
    OP3Feasible pathwiseCESys (recoveredGain (fun _ _ => 0) (fun _ _ => 1))
      pathwiseCEM pathwiseCEL 0 0 1 (fun _ => 1) ((10 : ℝ) • 1) 1 (fun _ => 10) := by
  have hK0 : recoveredGain (fun (_ : Fin 2) (_ : Fin 1) => (0 : SqMat 1))
      (fun _ _ => (1 : SqMat 1)) = 0 := by ext i υ r c; simp [recoveredGain_def]
  rw [hK0]
  refine ⟨fun i _ => by fin_cases i <;> exact PosDef.one.smul (by norm_num),
    fun i _ => by fin_cases i <;> exact PosDef.one.smul (by norm_num),
    PosDef.one, PosDef.one.smul (by norm_num),
    pathwiseCE_dynLMI pathwiseCEM pathwiseCEL rfl rfl,
    fun i _ => ?_, fun e => by obtain rfl := Subsingleton.elim e 0; norm_num,
    fun i _ => ?_, fun f => by obtain rfl := Subsingleton.elim f 0; simp; norm_num⟩
  · have h_herm : (-lemma3InputLMI (1 : SqMat 1) 0
        (pathwiseCEL i 0) (pathwiseCEM i 0) 0).IsHermitian := by
      rw [lemma3InputLMI_def, isHermitian_neg_iff, isHermitian_fromBlocks_iff]
      refine ⟨isHermitian_one.neg, by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
      rw [isHermitian_neg_iff, matrixDelta_def, isHermitian_fromBlocks_iff]
      fin_cases i <;> refine ⟨(PosDef.one.smul (by norm_num)).isHermitian,
        by ext r c; obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim c 0; simp,
        by ext r c; obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim c 0; simp,
        (PosDef.one.smul (by norm_num)).isHermitian⟩
    rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z => ?_⟩
    simp only [star_trivial, dotProduct, mulVec, lemma3InputLMI_def, matrixDelta_def,
      rowBlocks_apply_inl, rowBlocks_apply_inr, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.neg_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, pathwiseCEL, pathwiseCEM]
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inr (Sum.inl 0))),
        sq_nonneg (z (Sum.inr (Sum.inl 0)) + z (Sum.inr (Sum.inr 0)))]
  · have h_herm : (-lemma3StateLMI ((10 : ℝ) • (1 : SqMat 1)) 1
        (pathwiseCEL i 0) (pathwiseCEM i 0)).IsHermitian := by
      rw [lemma3StateLMI_def, isHermitian_neg_iff, isHermitian_fromBlocks_iff]
      refine ⟨(PosDef.one.smul (by norm_num : (0 : ℝ) < 10)).isHermitian.neg,
        by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
      rw [isHermitian_neg_iff, matrixDelta_def, isHermitian_fromBlocks_iff]
      fin_cases i <;> refine ⟨(PosDef.one.smul (by norm_num)).isHermitian,
        by ext r c; obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim c 0; simp,
        by ext r c; obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim c 0; simp,
        (PosDef.one.smul (by norm_num)).isHermitian⟩
    rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨h_herm, fun z => ?_⟩
    simp only [star_trivial, dotProduct, mulVec, lemma3StateLMI_def, matrixDelta_def,
      rowBlocks_apply_inl, rowBlocks_apply_inr, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.neg_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.one_mul, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      pathwiseCEL, pathwiseCEM]
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (z (Sum.inl 0)),
        sq_nonneg (z (Sum.inl 0) - z (Sum.inr (Sum.inl 0))),
        sq_nonneg (z (Sum.inl 0) - z (Sum.inr (Sum.inl 0)) - z (Sum.inr (Sum.inr 0)))]

private theorem pathwiseCE_op4 :
    OP4Feasible pathwiseCESys pathwiseCECtrl (fun _ _ => 1) (fun _ _ => 1)
      ((1 / 2 : ℝ) • 1) 1 := by
  refine ⟨fun _ _ => PosDef.one, fun _ _ => PosDef.one, fun i ħ υ ω => ?_⟩
  obtain rfl := Subsingleton.elim ħ 0; obtain rfl := Subsingleton.elim υ 0
  obtain rfl := Subsingleton.elim ω 0
  have h_mat : -lemma5Matrix pathwiseCESys pathwiseCECtrl (fun _ _ => 1) (fun _ _ => 1)
      ((1 / 2 : ℝ) • 1) 1 i 0 0 0 = Matrix.fromBlocks ((1 / 4 : ℝ) • 1) 0 0 1 := by
    ext (r | r) (c | c) <;>
      obtain rfl := Subsingleton.elim r 0 <;> obtain rfl := Subsingleton.elim c 0 <;>
      fin_cases i <;>
      simp [lemma5Matrix_def, augRuleXi_def, augPsi_def, augStateProj_def, augControlGain_def,
        FMJS.tildePi_def, pathwiseCESys, pathwiseCECtrl, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_mat ▸ isHermitian_fromBlocks_iff.mpr
    ⟨(PosDef.one.smul (by norm_num)).isHermitian, by simp, by simp, isHermitian_one⟩,
    fun z hz => ?_⟩
  rw [h_mat, star_trivial, show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from by
      ext (r | r) <;> rfl,
    fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    smul_mulVec, one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
  have hz_ne : z (Sum.inl 0) ≠ 0 ∨ z (Sum.inr 0) ≠ 0 := by
    by_contra h0; push Not at h0; apply hz
    ext (r | r) <;> obtain rfl := Subsingleton.elim r 0
    · exact h0.1
    · exact h0.2
  dsimp
  rcases hz_ne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (z (Sum.inl 0)),
    sq_nonneg (z (Sum.inr 0))]

private noncomputable def pathwiseCESyn : DPOMPCSynthesis pathwiseCESys 1 where
  S := (1 / 2 : ℝ) • 1
  R := 1
  Φ := 1
  u_max := fun _ => 1
  x_max := fun _ => 10
  σ := 1
  W := fun _ _ => 1
  G := fun _ _ => 1
  K_tilde := fun _ _ => 0
  U_mat := 1
  X_mat := (10 : ℝ) • 1
  h_op2 := pathwiseCE_op2
  M := pathwiseCEM
  L := pathwiseCEL
  E := fun i _ => (if i = 0 then (-5 : ℝ) else -1 / 4) • 1
  F := fun _ _ => (1 : SqMat 1)
  X := 0
  Y := 0
  U_bold := 1
  X_bold := (10 : ℝ) • 1
  h_op3 := pathwiseCE_op3
  hEF := fun i _ => by
    ext r c; obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim c 0
    fin_cases i <;> simp [pathwiseCEM, pathwiseCEL] <;> norm_num
  ctrl := pathwiseCECtrl
  hK := by ext i υ r c; simp [pathwiseCECtrl, recoveredGain_def]
  hX := fun _ _ => by simp [pathwiseCECtrl]
  hY := fun _ _ _ _ => by simp [pathwiseCECtrl]
  Psi_xx := fun _ _ => 1
  Psi_eta := fun _ _ => 1
  h_op4 := pathwiseCE_op4

/-- **Counterexample for Pathwise OP5 Recursive Feasibility in Theorem 1**:
In a non-degenerate $N = 2, t = 1, v = 1, n_x = 1, n_u = 1$ T–S fuzzy Markovian jump system
with $p_{00} = p_{01} = 1/2$, offline synthesis `syn : DPOMPCSynthesis sys 1` (**OP2**–**OP4**)
and initial **OP5** feasibility at $(s = 0, \zeta_0 = 0, x_0, \eta_0)$ hold, yet along the
positive-probability jump $\zeta_0 = 0 \to \zeta_1 = 1$, the **OP5** feasible set at $s = 1$ is
empty (`op5FeasibleSet (blendedCalP syn.calP (ζ 1) (ϑ_fn x₁)) x₁ = ∅`) when `h_path_contract`
is omitted. -/
theorem theorem1_pathwise_op5_feasibility_counterexample :
    ∃ (sys : FMJS 2 1 1 1) (syn : DPOMPCSynthesis sys 1)
      (θ_fn : (Fin 1 → ℝ) → Fin 1 → ℝ) (ϑ_fn : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (x₀ η₀ : Fin 1 → ℝ) (ζ : ℕ → Fin 2),
      (∀ x, IsMembershipWeight (θ_fn x)) ∧
      (∀ x, IsMembershipWeight (ϑ_fn x)) ∧
      (∀ s : ℕ, 0 < sys.P (ζ s) (ζ (s + 1))) ∧
      ζ 0 = 0 ∧ ζ 1 = 1 ∧
      (-op5LMI (blendedCalP syn.calP (ζ 0) (ϑ_fn x₀)) (augState x₀ η₀)).PosSemidef ∧
      let x₁ := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ 1
      op5FeasibleSet (blendedCalP syn.calP (ζ 1) (ϑ_fn x₁)) x₁ = ∅ ∧
      (∀ η₁ : Fin 1 → ℝ,
        ¬(-op5LMI (blendedCalP syn.calP (ζ 1) (ϑ_fn x₁)) (augState x₁ η₁)).PosSemidef) ∧
      dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ 1 ∉
        augmentedEllipsoid syn.calP (ζ 1) (ϑ_fn x₁) := by
  let θ_fn : (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ => 1
  let ϑ_fn : (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ => 1
  have hθ : ∀ x, IsMembershipWeight (θ_fn x) := fun _ => ⟨fun _ => zero_le_one, by simp [θ_fn]⟩
  have hϑ : ∀ x, IsMembershipWeight (ϑ_fn x) := fun _ => ⟨fun _ => zero_le_one, by simp [ϑ_fn]⟩
  let x₀ : Fin 1 → ℝ := fun _ => 3
  have hx₀ : quadNormSq (pathwiseCESyn.L 0 0)⁻¹ x₀ ≤ 1 := by
    have hL0 : (pathwiseCESyn.L 0 0)⁻¹ = (1 / 9 : ℝ) • (1 : SqMat 1) := by
      simpa [pathwiseCESyn, pathwiseCEL] using inv_smul_one_sqMat1 (by norm_num : (9 : ℝ) ≠ 0)
    rw [hL0, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self]
    simp [x₀, dotProduct]; norm_num
  let η₀ : Fin 1 → ℝ := ((pathwiseCESyn.F 0 0)ᵀ * (pathwiseCESyn.L 0 0)⁻¹) *ᵥ x₀
  have h_op5_0 := (theorem1_initial_op5_feasibility pathwiseCESyn 0 0 hx₀).2.2.1
  let ζ : ℕ → Fin 2 := fun s => if s = 0 then 0 else 1
  have h_reach : ∀ s : ℕ, 0 < pathwiseCESys.P (ζ s) (ζ (s + 1)) :=
    fun s => pathwiseCESys_P_pos _ _
  have h_op5_init :
      (-op5LMI (blendedCalP pathwiseCESyn.calP (ζ 0) (ϑ_fn x₀))
        (augState x₀ η₀)).PosSemidef := by
    have h_calP0 : blendedCalP pathwiseCESyn.calP (ζ 0) (ϑ_fn x₀) = pathwiseCESyn.calP 0 0 := by
      simp [blendedCalP_def, ζ, ϑ_fn]
    rwa [h_calP0]
  refine ⟨pathwiseCESys, pathwiseCESyn, θ_fn, ϑ_fn, x₀, η₀, ζ,
    hθ, hϑ, h_reach, rfl, rfl, h_op5_init, ?_⟩
  dsimp only
  let x₁ : Fin 1 → ℝ := dpoStateTrajectory pathwiseCESys pathwiseCESyn.ctrl θ_fn ϑ_fn x₀ η₀ ζ 1
  have hx₁ : x₁ = fun _ => 3 / 2 := by
    ext r; obtain rfl := Subsingleton.elim r 0
    dsimp only [x₁]
    rw [dpoStateTrajectory_def, dpoTrajectory_succ, dpoTrajectory_zero]
    simp [blendedAugXi_def, augRuleXi_def, FMJS.tildePi_def, fromBlocks_mulVec, augState_def,
      smul_mulVec, one_mulVec, pathwiseCESyn, pathwiseCECtrl, pathwiseCESys, x₀, θ_fn, ϑ_fn]
    norm_num
  have h_not_op5 : ∀ η₁ : Fin 1 → ℝ,
      ¬(-op5LMI (blendedCalP pathwiseCESyn.calP (ζ 1) (ϑ_fn x₁))
        (augState x₁ η₁)).PosSemidef := by
    intro η₁ h_op5
    have h_mem := (op5_lmi_iff_mem_augmentedEllipsoid
      (pathwiseCESyn.blendedCalP_posDef (ζ 1) (hϑ x₁)) (augState x₁ η₁)).mp h_op5
    have h_le := (quadNormSq_blendedL_inv_le_augQuadNormSq_blendedCalP
      (pathwiseCESyn.h_op3.1 (ζ 1)) (pathwiseCESyn.hLM (ζ 1))
      (pathwiseCESyn.hEF (ζ 1)) (pathwiseCESyn.hF_unit (ζ 1))
      (hϑ x₁) x₁ η₁).trans h_mem
    have h_blL : (blendedL pathwiseCESyn.L (ζ 1) (ϑ_fn x₁))⁻¹ =
        (1 / 2 : ℝ) • (1 : SqMat 1) := by
      have h_eq : blendedL pathwiseCESyn.L (ζ 1) (ϑ_fn x₁) = (2 : ℝ) • (1 : SqMat 1) := by
        simp [blendedL_def, pathwiseCESyn, pathwiseCEL, ζ, ϑ_fn]
      simpa [h_eq] using inv_smul_one_sqMat1 (by norm_num : (2 : ℝ) ≠ 0)
    rw [h_blL, hx₁, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self] at h_le
    simp [dotProduct] at h_le; norm_num at h_le
  have h_empty : op5FeasibleSet (blendedCalP pathwiseCESyn.calP (ζ 1) (ϑ_fn x₁)) x₁ = ∅ := by
    ext η₁; exact ⟨fun h => h_not_op5 η₁ h, False.elim⟩
  refine ⟨h_empty, h_not_op5, fun h_mem => ?_⟩
  have h_op5 := (op5_lmi_iff_mem_augmentedEllipsoid
    (pathwiseCESyn.blendedCalP_posDef (ζ 1) (hϑ x₁)) _).mpr h_mem
  have h_aug : dpoTrajectory pathwiseCESys pathwiseCESyn.ctrl θ_fn ϑ_fn x₀ η₀ ζ 1 =
      augState x₁ (dpoEtaTrajectory pathwiseCESys pathwiseCESyn.ctrl θ_fn ϑ_fn x₀ η₀ ζ 1) :=
    dpoTrajectory_eq_augState _ _ _ _ _ _ _ _
  rw [h_aug] at h_op5
  exact h_not_op5 _ h_op5

end Papers.arxiv_2408_14759
