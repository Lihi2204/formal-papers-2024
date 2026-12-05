module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v1), https://arxiv.org/abs/2407.19446v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19446.StepThreeBounds

/-!
# Induction Step (`arXiv:2407.19446v1`, Section 5)

Inductive step `rmc_induction_step` proving that the four-conjunct leave-one-out hypothesis
`RMCInductionHyp` advances from iteration $t \ge 1$ to $t + 1$ (`main.tex:661–1107`) under standard
Lean axioms:

* Step 1 (`main.tex:672–702`): $\ell_2$ error bound on $E^{t,i}$ and `centeredObsOp` on
  $L^{t,i} - L^\star$ (imported from `StepThreeBounds`).
* Step 2 (`main.tex:704–871`): coupled row-$\ell_2$ bound `\eqref{eq:De_induction}` on
  $\Delta^{t+1,i}$ via abstract row/transpose factorization (`rmcLooL_sub_decomp`).
* Step 3 (`main.tex:873–1095`): coupled Frobenius bound `\eqref{eq:D_induction}` on
  $D^{t+1,i,m}$ and $\widehat{E^{t,0} - E^{t,m}} F^{t+1,m}$, and simultaneous linear solve.

## Main declarations

* `rmc_induction_step`: Section 5 induction step (`main.tex:661–1107`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v1`):
* Section 5 (`\label{sec:induction}`, `\eqref{eq:induct_op}`, `\eqref{eq:De_induction}`,
  `\eqref{eq:WF_induction}`, `\eqref{eq:WF_induct_bound}`, `\eqref{eq:D_induction}`,
  `\eqref{eq:constants}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Row-Mask Helper -/

section Helpers

private lemma centeredObsOpLOO_row_mask {n : ℕ} (Ω' : Fin n → Fin n → Bool) (p : ℝ)
    {i' : Fin (2 * n + 1)} {m₀ : Fin n} (hi' : i' ≠ rowLOO m₀) :
    ∃ mask : Fin n → Bool,
      (mask = (fun _ ↦ true) ∨ ∃ k₀ : Fin n, mask = fun k ↦ k != k₀) ∧
      ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n),
        centeredObsOpLOO Ω' p i' M m₀ k =
          (if mask k then 1 - (if Ω' m₀ k then (1 : ℝ) else 0) / p else 0) * M m₀ k := by
  rcases looIdx_cases i' with rfl | ⟨j, rfl⟩ | ⟨k₀, rfl⟩
  · exact ⟨fun _ ↦ true, Or.inl rfl, fun M k ↦ by simp⟩
  · have hmj : m₀ ≠ j := fun h ↦ hi' (congrArg rowLOO h.symm)
    exact ⟨fun _ ↦ true, Or.inl rfl, fun M k ↦ by simp [hmj]⟩
  · refine ⟨fun k ↦ k != k₀, Or.inr ⟨k₀, rfl⟩, fun M k ↦ ?_⟩
    by_cases hk : k = k₀ <;> simp [hk]

end Helpers


/-! ### 3. Step 2: Abstract Row/Transpose Decomposition and $\Delta^{t+1,i}$ Bound -/

section Step2

private lemma step2_tilde2_abstract {n r : ℕ} (P : RMCProblem n r)
    (Ω' : Fin n → Fin n → Bool) {p γ μ c₅ C₁₀ C₀ Δmax : ℝ} {t : ℕ}
    (hn : 2 ≤ n) (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hΔ : 0 ≤ Δmax)
    (hp_b2 : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp_mb : 400 * C₁₀ ^ 2 * (μ * r * Real.log n / n) / γ ^ 2 ≤ p)
    {i' : Fin (2 * n + 1)} {m₀ : Fin n}
    (D₁ D₂ W_m W1_m Z_i : Matrix (Fin n) (Fin r) ℝ) (σ_m σ_i : Fin r → ℝ)
    (S_mi : Matrix (Fin r) (Fin r) ℝ) (mask : Fin n → Bool)
    (hM : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n),
      centeredObsOpLOO Ω' p i' M m₀ k =
        (if mask k then 1 - (if Ω' m₀ k then (1 : ℝ) else 0) / p else 0) * M m₀ k)
    (hbern : Matrix.spectralNorm (W_mᵀ * rowCenteredDiag Ω' p mask m₀ * W1_m) ≤
      C₁₀ * (Real.sqrt (Real.log n / p) * max W1_m.maxRowEuclideanNorm W_m.maxRowEuclideanNorm +
        (Real.log n / p) * W_m.maxRowEuclideanNorm * W1_m.maxRowEuclideanNorm))
    (hH1 : Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p))
    (hD₁ : frobNorm D₁ ≤ (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hD₂ : frobNorm D₂ ≤ (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hσm : Matrix.spectralNorm (Matrix.diagonal σ_m) ≤ (1 + 1 / C₀) * P.σ1)
    (hσi : Matrix.spectralNorm (Matrix.diagonal σ_i) ≤ (1 + 1 / C₀) * P.σ1)
    (hSmi : Matrix.spectralNorm S_mi ≤ (8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ t)
    (hWm : W_m.maxRowEuclideanNorm ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))
    (hZi : Z_i.maxRowEuclideanNorm ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))
    (hW1 : W1_m.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax)
    (hi' : i' ≠ rowLOO m₀) :
    (centeredObsOpLOO Ω' p i'
      (D₁ * Matrix.diagonal σ_m * W_mᵀ + Z_i * S_mi * W_mᵀ -
        Z_i * Matrix.diagonal σ_i * D₂ᵀ) * W1_m).rowL2Norm m₀ ≤
      ((C₁₀ + 3) / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
        (Real.sqrt (μ * r / n) + Δmax) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hμ1 := hinc.one_le
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hC₀_pos : 0 < C₀ := by linarith
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos; have hσ1_pos := P.σ1_pos
  have hκ_eq : P.σ1 = P.κ * P.σr := by rw [P.κ_def, div_mul_cancel₀ _ hσr_pos.ne']
  have hR_le : Matrix.spectralNorm (W_mᵀ * rowCenteredDiag Ω' p mask m₀ * W1_m) ≤
      (γ / 9) * Real.sqrt (n / (μ * r)) * (Real.sqrt (μ * r / n) + Δmax) := by
    have hmb := mat_bernstein_bound_of_p_ge Ω' hn hμ_pos P.hr_pos hp0 hγ0 hγ1 hC₁₀ hC₀
      (by norm_num : (20 : ℝ) ≤ 20) hΔ (by simpa [show (20 : ℝ) ^ 2 = 400 by norm_num] using hp_mb)
      W_m W1_m mask m₀ hbern hWm hW1
    simpa [show 20 * γ / (9 * 20) = γ / 9 by ring] using hmb
  have hR_nn : 0 ≤ Matrix.spectralNorm (W_mᵀ * rowCenteredDiag Ω' p mask m₀ * W1_m) :=
    Matrix.spectralNorm_nonneg _
  have hsqrt_id : Real.sqrt (μ * r / n) * Real.sqrt (n / (μ * r)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show μ * r / n * (n / (μ * r)) = 1 by field_simp [hn_pos.ne', hμ_pos.ne', hr_pos.ne'],
      Real.sqrt_one]
  have h1_C0 : (8 / 9 : ℝ) * (1 + 1 / C₀) ≤ 1 := by
    have : 1 / C₀ ≤ 1 / 100 := (div_le_iff₀ hC₀_pos).mpr (by linarith)
    linarith
  have h5_C0 : (8 / 9 : ℝ) * (1 + 5 * C₁₀ / C₀) ≤ 2 := by
    have : 5 * C₁₀ / C₀ ≤ 1 / 100 := (div_le_iff₀ hC₀_pos).mpr (by linarith)
    linarith
  have hT2a :
      (centeredObsOpLOO Ω' p i' ((D₁ * Matrix.diagonal σ_m) * W_mᵀ) * W1_m).rowL2Norm m₀ ≤
        (C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) := by
    have hrow := row_centeredObs_outer_le_masked Ω' p mask m₀ (D₁ * Matrix.diagonal σ_m) W_m W1_m
      (centeredObsOpLOO Ω' p i' ((D₁ * Matrix.diagonal σ_m) * W_mᵀ)) (fun k ↦ hM _ k)
    have hD_row : (D₁ * Matrix.diagonal σ_m).rowL2Norm m₀ ≤
        (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t *
          ((1 + 1 / C₀) * P.σ1) := by
      refine (rowL2Norm_mul_le D₁ (Matrix.diagonal σ_m) m₀).trans ?_
      exact mul_le_mul ((rowL2Norm_le_frobNorm D₁ m₀).trans hD₁) hσm
        (Matrix.spectralNorm_nonneg _) (by positivity)
    refine hrow.trans ((mul_le_mul hD_row hR_le hR_nn (by positivity)).trans ?_)
    calc (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t *
            ((1 + 1 / C₀) * P.σ1) *
            ((γ / 9) * Real.sqrt (n / (μ * r)) * (Real.sqrt (μ * r / n) + Δmax))
        = ((8 / 9 : ℝ) * (1 + 1 / C₀)) * (C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
            (Real.sqrt (μ * r / n) * Real.sqrt (n / (μ * r))) *
            (Real.sqrt (μ * r / n) + Δmax) := by
          rw [hκ_eq, pow_succ']
          field_simp [hC₀_pos.ne', hκ_pos.ne', hσr_pos.ne', hμ_pos.ne', hr_pos.ne']
      _ = ((8 / 9 : ℝ) * (1 + 1 / C₀)) *
            ((C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) + Δmax)) := by rw [hsqrt_id]; ring
      _ ≤ 1 * ((C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) + Δmax)) :=
          mul_le_mul_of_nonneg_right h1_C0 (by positivity)
      _ = (C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
            (Real.sqrt (μ * r / n) + Δmax) := one_mul _
  have hT2b :
      (centeredObsOpLOO Ω' p i' ((Z_i * S_mi) * W_mᵀ) * W1_m).rowL2Norm m₀ ≤
        (2 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) := by
    have hrow := row_centeredObs_outer_le_masked Ω' p mask m₀ (Z_i * S_mi) W_m W1_m
      (centeredObsOpLOO Ω' p i' ((Z_i * S_mi) * W_mᵀ)) (fun k ↦ hM _ k)
    have hZ_row : (Z_i * S_mi).rowL2Norm m₀ ≤
        (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) *
          ((8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ t) := by
      refine (rowL2Norm_mul_le Z_i S_mi m₀).trans ?_
      exact mul_le_mul ((Z_i.rowL2Norm_le_maxRowEuclideanNorm m₀).trans hZi) hSmi
        (Matrix.spectralNorm_nonneg _) (by positivity)
    refine hrow.trans ((mul_le_mul hZ_row hR_le hR_nn (by positivity)).trans ?_)
    calc (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) *
            ((8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ t) *
            ((γ / 9) * Real.sqrt (n / (μ * r)) * (Real.sqrt (μ * r / n) + Δmax))
        = ((8 / 9 : ℝ) * (1 + 5 * C₁₀ / C₀)) *
            ((1 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) * Real.sqrt (n / (μ * r))) *
              (Real.sqrt (μ * r / n) + Δmax)) := by
          rw [pow_succ']; ring
      _ = ((8 / 9 : ℝ) * (1 + 5 * C₁₀ / C₀)) *
            ((1 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) + Δmax)) := by rw [hsqrt_id]; ring
      _ ≤ 2 * ((1 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) + Δmax)) :=
          mul_le_mul_of_nonneg_right h5_C0 (by positivity)
      _ = (2 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
            (Real.sqrt (μ * r / n) + Δmax) := by ring
  have hT2c :
      (centeredObsOpLOO Ω' p i' ((Z_i * Matrix.diagonal σ_i) * D₂ᵀ) * W1_m).rowL2Norm m₀ ≤
        (1 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) := by
    have hb2 := row_centeredObsLOO_outer_bound2_le Ω' p hi' (Z_i * Matrix.diagonal σ_i) D₂ W1_m
    have hZD : (Z_i * Matrix.diagonal σ_i).maxRowEuclideanNorm ≤
        (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n) * ((1 + 1 / C₀) * P.σ1) :=
      (maxRowEuclideanNorm_mul_le _ _).trans (mul_le_mul hZi hσi (Matrix.spectralNorm_nonneg _)
        (by positivity))
    have hprod := bound2_scale_le P hn hμ1 hp0 hγ0 hc₅ hC₁₀ hC₀
      (by positivity : 0 ≤ Real.sqrt (μ * r / n) + Δmax) hp_b2 t
    have hκ_le : (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
        (Real.sqrt (μ * r / n) + Δmax) ≤
        (1 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) := by
      have h1 : (1 / (2 * C₀)) * (1 / (P.κ * μ * r)) ≤ (1 / C₀) * (1 / (μ * r)) := by
        rw [one_div_mul_one_div, one_div_mul_one_div,
          one_div_le_one_div (by positivity) (by positivity)]
        nlinarith [P.one_le_κ, mul_pos hC₀_pos (mul_pos hμ_pos hr_pos)]
      calc (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) + Δmax)
          = ((1 / (2 * C₀)) * (1 / (P.κ * μ * r))) *
              (P.σr * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax)) := by ring
        _ ≤ ((1 / C₀) * (1 / (μ * r))) *
              (P.σr * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax)) := by gcongr
        _ = (1 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) + Δmax) := by ring
    refine hb2.trans ?_
    refine (mul_le_mul (mul_le_mul (mul_le_mul hH1 hZD (maxRowEuclideanNorm_nonneg _)
      (by positivity)) hD₂ (frobNorm_nonneg _) (by positivity)) hW1
      (maxRowEuclideanNorm_nonneg _) (by positivity)).trans (hprod.trans hκ_le)
  have hsplit : centeredObsOpLOO Ω' p i'
      (D₁ * Matrix.diagonal σ_m * W_mᵀ + Z_i * S_mi * W_mᵀ - Z_i * Matrix.diagonal σ_i * D₂ᵀ) *
        W1_m =
      centeredObsOpLOO Ω' p i' ((D₁ * Matrix.diagonal σ_m) * W_mᵀ) * W1_m +
        centeredObsOpLOO Ω' p i' ((Z_i * S_mi) * W_mᵀ) * W1_m -
        centeredObsOpLOO Ω' p i' ((Z_i * Matrix.diagonal σ_i) * D₂ᵀ) * W1_m := by
    rw [centeredObsOpLOO_sub, centeredObsOpLOO_add, Matrix.sub_mul, Matrix.add_mul]
  rw [hsplit, sub_eq_add_neg]
  have htri : ((centeredObsOpLOO Ω' p i' ((D₁ * Matrix.diagonal σ_m) * W_mᵀ) * W1_m +
      centeredObsOpLOO Ω' p i' ((Z_i * S_mi) * W_mᵀ) * W1_m) +
      -(centeredObsOpLOO Ω' p i' ((Z_i * Matrix.diagonal σ_i) * D₂ᵀ) * W1_m)).rowL2Norm m₀ ≤
      (centeredObsOpLOO Ω' p i' ((D₁ * Matrix.diagonal σ_m) * W_mᵀ) * W1_m).rowL2Norm m₀ +
        (centeredObsOpLOO Ω' p i' ((Z_i * S_mi) * W_mᵀ) * W1_m).rowL2Norm m₀ +
        (centeredObsOpLOO Ω' p i' ((Z_i * Matrix.diagonal σ_i) * D₂ᵀ) * W1_m).rowL2Norm m₀ := by
    refine (rowL2Norm_add_le _ _ m₀).trans ?_
    rw [Matrix.rowL2Norm_neg]
    exact add_le_add (rowL2Norm_add_le _ _ m₀) le_rfl
  exact htri.trans ((add_le_add (add_le_add hT2a hT2b) hT2c).trans_eq (by ring))

private lemma step2_E2_split_abstract {n r : ℕ} (P : RMCProblem n r)
    (Ω' : Fin n → Fin n → Bool) {p γ μ c₅ C₁₀ C₀ Δmax Dmax : ℝ} {t : ℕ}
    (hn : 2 ≤ n) (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    (hΔ : 0 ≤ Δmax)
    (hp2 : 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) ≤ p)
    (hp_b2 : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp_mb : 400 * C₁₀ ^ 2 * (μ * r * Real.log n / n) / γ ^ 2 ≤ p)
    {i' : Fin (2 * n + 1)} {m₀ : Fin n} (hi' : i' ≠ rowLOO m₀)
    (Z_i_full Z_m Ldiff M_i : Matrix (Fin n) (Fin n) ℝ)
    (D₁ D₂ W_m W1_m W1_i D_W Z_i : Matrix (Fin n) (Fin r) ℝ) (σ_m σ_i : Fin r → ℝ)
    (S_mi : Matrix (Fin r) (Fin r) ℝ) (G : Matrix (Fin r) (Fin r) ℝ) (mask : Fin n → Bool)
    (hZ_eq : Z_i_full = Z_m - Ldiff)
    (hL_decomp : Ldiff = D₁ * Matrix.diagonal σ_m * W_mᵀ + Z_i * S_mi * W_mᵀ -
      Z_i * Matrix.diagonal σ_i * D₂ᵀ)
    (hW1_split : W1_i = W1_m * G + D_W)
    (hMi_eq : M_i = centeredObsOpLOO Ω' p i' Z_i_full)
    (hG : Matrix.spectralNorm G ≤ 1)
    (hvb : (centeredObsOpLOO Ω' p i' Z_m * W1_m).rowL2Norm m₀ ≤
      C₁₀ * (Real.sqrt (Real.log n / p) * Z_m.maxRowEuclideanNorm +
        (Real.log n / p) * maxAbsNorm Z_m) * W1_m.maxRowEuclideanNorm)
    (hZm : maxAbsNorm Z_m ≤ (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ t)
    (hMi : Matrix.spectralNorm M_i ≤ (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1))
    (hDW : frobNorm D_W ≤ Dmax)
    (hM : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n),
      centeredObsOpLOO Ω' p i' M m₀ k =
        (if mask k then 1 - (if Ω' m₀ k then (1 : ℝ) else 0) / p else 0) * M m₀ k)
    (hbern : Matrix.spectralNorm (W_mᵀ * rowCenteredDiag Ω' p mask m₀ * W1_m) ≤
      C₁₀ * (Real.sqrt (Real.log n / p) * max W1_m.maxRowEuclideanNorm W_m.maxRowEuclideanNorm +
        (Real.log n / p) * W_m.maxRowEuclideanNorm * W1_m.maxRowEuclideanNorm))
    (hH1 : Matrix.spectralNorm (centeredObsOp Ω' p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p))
    (hD₁ : frobNorm D₁ ≤ (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hD₂ : frobNorm D₂ ≤ (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)
    (hσm : Matrix.spectralNorm (Matrix.diagonal σ_m) ≤ (1 + 1 / C₀) * P.σ1)
    (hσi : Matrix.spectralNorm (Matrix.diagonal σ_i) ≤ (1 + 1 / C₀) * P.σ1)
    (hSmi : Matrix.spectralNorm S_mi ≤ (8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ t)
    (hWm : W_m.maxRowEuclideanNorm ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))
    (hZi : Z_i.maxRowEuclideanNorm ≤ (1 + 5 * C₁₀ / C₀) * Real.sqrt (μ * r / n))
    (hW1 : W1_m.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax) :
    (M_i * W1_i).rowL2Norm m₀ ≤
      ((3 + 2 * C₁₀) / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) +
        (1 / (2 * C₀)) * P.σr * Dmax := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hμ1 := hinc.one_le
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hC₀_pos : 0 < C₀ := by linarith
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos
  have hW1_nn := W1_m.maxRowEuclideanNorm_nonneg
  have hsplit : M_i * W1_i =
      (centeredObsOpLOO Ω' p i' Z_m * W1_m) * G -
        (centeredObsOpLOO Ω' p i' Ldiff * W1_m) * G + M_i * D_W := by
    rw [hMi_eq, hW1_split, Matrix.mul_add, hZ_eq, centeredObsOpLOO_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have hT1 : ((centeredObsOpLOO Ω' p i' Z_m * W1_m) * G).rowL2Norm m₀ ≤
      (C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) := by
    have hvb' := vec_bernstein_bound_of_p_ge P hn hμ1 hp0 hγ0 hγ1 hC₁₀ hC₀ hp2 Z_m
      (centeredObsOpLOO Ω' p i' Z_m) W1_m m₀ hvb hZm
    have hκ_le : (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
        W1_m.maxRowEuclideanNorm ≤
        (C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) := by
      have hdiv : (C₁₀ / (20 * C₀)) * (1 / (P.κ * μ * r)) ≤ (C₁₀ / C₀) * (1 / (μ * r)) := by
        have h1 : 1 / (20 * P.κ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [P.one_le_κ]
        calc (C₁₀ / (20 * C₀)) * (1 / (P.κ * μ * r))
            = (C₁₀ / C₀) * (1 / (μ * r)) * (1 / (20 * P.κ)) := by ring
          _ ≤ (C₁₀ / C₀) * (1 / (μ * r)) * 1 := by gcongr
          _ = (C₁₀ / C₀) * (1 / (μ * r)) := mul_one _
      calc (C₁₀ / (20 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
              W1_m.maxRowEuclideanNorm
          = ((C₁₀ / (20 * C₀)) * (1 / (P.κ * μ * r))) * (P.σr * γ ^ (t + 1)) *
              W1_m.maxRowEuclideanNorm := by ring
        _ ≤ ((C₁₀ / C₀) * (1 / (μ * r))) * (P.σr * γ ^ (t + 1)) *
              (Real.sqrt (μ * r / n) + Δmax) := by gcongr
        _ = (C₁₀ / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
              (Real.sqrt (μ * r / n) + Δmax) := by ring
    refine (rowL2Norm_mul_le _ G m₀).trans ?_
    exact (mul_le_of_le_one_right (rowL2Norm_nonneg _ _) hG).trans (hvb'.trans hκ_le)
  have hT2 : ((centeredObsOpLOO Ω' p i' Ldiff * W1_m) * G).rowL2Norm m₀ ≤
      ((C₁₀ + 3) / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
        (Real.sqrt (μ * r / n) + Δmax) := by
    refine (rowL2Norm_mul_le _ G m₀).trans ?_
    refine (mul_le_of_le_one_right (rowL2Norm_nonneg _ _) hG).trans ?_
    rw [hL_decomp]
    exact step2_tilde2_abstract P Ω' hn hinc hp0 hγ0 hγ1 hc₅ hC₁₀ hC₀ hΔ hp_b2 hp_mb
      D₁ D₂ W_m W1_m Z_i σ_m σ_i S_mi mask hM hbern hH1 hD₁ hD₂ hσm hσi hSmi hWm hZi hW1 hi'
  have hT3 : (M_i * D_W).rowL2Norm m₀ ≤ (1 / (2 * C₀)) * P.σr * Dmax := by
    have h1 : (M_i * D_W).rowL2Norm m₀ ≤ Matrix.spectralNorm M_i * frobNorm D_W :=
      (rowL2Norm_le_frobNorm (M_i * D_W) m₀).trans (frobNorm_mul_le_spectralNorm_mul M_i D_W)
    have hMi' : Matrix.spectralNorm M_i ≤ (1 / (2 * C₀)) * P.σr := by
      refine hMi.trans ?_
      have hκμr : 1 ≤ P.κ * μ * r :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le P.one_le_κ hμ1)
          (Nat.one_le_cast.mpr P.hr_pos)
      have hdiv : 1 / (P.κ * μ * r) ≤ 1 := div_le_one_of_le₀ hκμr (by positivity)
      have hγt : γ ^ (t + 1) ≤ 1 := pow_le_one₀ hγ0.le hγ1
      calc (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1)
          ≤ (1 / (2 * C₀)) * (1 * P.σr) * 1 := by gcongr
        _ = (1 / (2 * C₀)) * P.σr := by ring
    exact h1.trans (mul_le_mul hMi' hDW (frobNorm_nonneg _) (by positivity))
  rw [hsplit]
  have htri : ((centeredObsOpLOO Ω' p i' Z_m * W1_m) * G -
      (centeredObsOpLOO Ω' p i' Ldiff * W1_m) * G + M_i * D_W).rowL2Norm m₀ ≤
      ((centeredObsOpLOO Ω' p i' Z_m * W1_m) * G).rowL2Norm m₀ +
        ((centeredObsOpLOO Ω' p i' Ldiff * W1_m) * G).rowL2Norm m₀ +
        (M_i * D_W).rowL2Norm m₀ := by
    refine (rowL2Norm_add_le _ _ m₀).trans (add_le_add ?_ le_rfl)
    rw [sub_eq_add_neg]
    refine (rowL2Norm_add_le _ _ m₀).trans ?_
    rw [Matrix.rowL2Norm_neg]
  exact htri.trans ((add_le_add (add_le_add hT1 hT2) hT3).trans_eq (by ring))

private lemma step2_scale_prod {n r : ℕ} {P : RMCProblem n r}
    {γ μ C₁₀ C₀ Δmax Dmax : ℝ} {t : ℕ} (hμ1 : 1 ≤ μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hΔ : 0 ≤ Δmax) (hD : 0 ≤ Dmax) :
    (C₀ / ((C₀ - 1) * P.σr)) * (((7 / 2 + 2 * C₁₀) / C₀) *
        ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) +
        (1 / (2 * C₀)) * P.σr * Dmax) ≤
      ((4 + 3 * C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        ((4 + 3 * C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hμ_pos : 0 < μ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hC01_pos : 0 < C₀ - 1 := by linarith
  have hσr_pos := P.σr_pos
  have hc1 : (7 / 2 + 2 * C₁₀) / (C₀ - 1) ≤ (4 + 3 * C₁₀) / C₀ := by
    rw [div_le_div_iff₀ hC01_pos hC₀_pos]; nlinarith
  have hc2 : 1 / (2 * (C₀ - 1)) ≤ 1 / C₀ := by
    rw [one_div_le_one_div (by positivity) hC₀_pos]; linarith
  have hμr_γ : (1 / (μ * r)) * γ ^ (t + 1) ≤ 1 := by
    have hdiv : 1 / (μ * r) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hgt : γ ^ (t + 1) ≤ 1 := pow_le_one₀ hγ0.le hγ1
    calc (1 / (μ * r)) * γ ^ (t + 1) ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  calc (C₀ / ((C₀ - 1) * P.σr)) * (((7 / 2 + 2 * C₁₀) / C₀) *
          ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) * (Real.sqrt (μ * r / n) + Δmax) +
          (1 / (2 * C₀)) * P.σr * Dmax)
      = ((7 / 2 + 2 * C₁₀) / (C₀ - 1)) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) *
            γ ^ (t + 1) +
          ((7 / 2 + 2 * C₁₀) / (C₀ - 1)) * ((1 / (μ * r)) * γ ^ (t + 1)) * Δmax +
          (1 / (2 * (C₀ - 1))) * Dmax := by
        field_simp [hC₀_pos.ne', hC01_pos.ne', hσr_pos.ne', hμ_pos.ne', hr_pos.ne']
    _ ≤ ((4 + 3 * C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
          ((4 + 3 * C₁₀) / C₀) * 1 * Δmax + (1 / C₀) * Dmax := by gcongr
    _ = ((4 + 3 * C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
          ((4 + 3 * C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax := by ring

private lemma rmcLooUV_maxRowEuclideanNorm_le_add {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) {p β γ μ Δmax : ℝ} {t : ℕ}
    (hinc : P.IsIncoherent μ)
    (hΔ_max : ∀ idx : Fin (2 * n + 1),
      (rmcLooDelta P Ω T p β γ idx (t + 1)).maxRowEuclideanNorm ≤ Δmax)
    (idx : Fin (2 * n + 1)) :
    (rmcLooU P Ω T p β γ idx (t + 1)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax ∧
      (rmcLooV P Ω T p β γ idx (t + 1)).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) + Δmax := by
  have hF := (maxRowEuclideanNorm_rmcLooF_le P Ω T p β γ hinc idx (t + 1)).trans
    (add_le_add le_rfl (hΔ_max idx))
  exact ⟨(maxRowEuclideanNorm_rmcLooU_le_rmcLooF P Ω T p β γ idx (t + 1)).trans hF,
    (maxRowEuclideanNorm_rmcLooV_le_rmcLooF P Ω T p β γ idx (t + 1)).trans hF⟩

private lemma step2_delta_ineq {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ c₄ c₅ C₁₀ C₀ C_init Δmax Dmax : ℝ} {T_max t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht : t < T_max) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp1_step : 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp2 : 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) ≤ p)
    (hp3 : 640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) ≤ p)
    (hα_up1 : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t)
    (hΔ_nn : 0 ≤ Δmax) (hD_nn : 0 ≤ Dmax)
    (hΔ_max : ∀ idx : Fin (2 * n + 1),
      (rmcLooDelta P Ω T p β γ idx (t + 1)).maxRowEuclideanNorm ≤ Δmax)
    (hD_max : ∀ idx₁ idx₂ : Fin (2 * n + 1),
      frobNorm (rmcLooD P Ω T p β γ idx₁ idx₂ (t + 1)) ≤ Dmax) :
    ∀ i : Fin (2 * n + 1),
      (rmcLooDelta P Ω T p β γ i (t + 1)).maxRowEuclideanNorm ≤
        ((20 + 3 * C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
          ((4 + 3 * C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hμ1 := hinc.one_le
  have hμ_pos : 0 < μ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hp_b2 : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
      (Real.log n / n) ≤ p := by
    refine le_trans ?_ hp1_step
    have h400 : (400 : ℝ) ≤ 1152 := by norm_num
    have hk : P.κ ^ 2 ≤ P.κ ^ 4 := pow_le_pow_right₀ P.one_le_κ (by norm_num : 2 ≤ 4)
    have hr : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr1 (by norm_num : 2 ≤ 3)
    have hmul : 400 * P.κ ^ 2 * (r : ℝ) ^ 2 ≤ 1152 * P.κ ^ 4 * (r : ℝ) ^ 3 := by gcongr
    have hsub : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 ≤
        1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 := by
      calc 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2
          = (c₅ ^ 2 * C₁₀ ^ 2 * μ ^ 2) * (400 * P.κ ^ 2 * (r : ℝ) ^ 2) := by ring
        _ ≤ (c₅ ^ 2 * C₁₀ ^ 2 * μ ^ 2) * (1152 * P.κ ^ 4 * (r : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 := by ring
    gcongr
  have hp_mb : 400 * C₁₀ ^ 2 * (μ * r * Real.log n / n) / γ ^ 2 ≤ p := by
    refine le_trans ?_ hp3
    have hc1 : 1 ≤ P.κ ^ 2 := one_le_pow₀ P.one_le_κ
    have h400 : 400 ≤ 640000 * P.κ ^ 2 := by nlinarith
    calc 400 * C₁₀ ^ 2 * (μ * r * Real.log n / n) / γ ^ 2
        = (400 * (C₁₀ ^ 2 * μ * r / γ ^ 2)) * (Real.log n / n) := by ring
      _ ≤ (640000 * P.κ ^ 2 * (C₁₀ ^ 2 * μ * r / γ ^ 2)) * (Real.log n / n) := by gcongr
      _ = 640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) := by ring
  have hgood' := hgood
  rw [rmcGoodEvent_def] at hgood'
  have hH1_orig : Matrix.spectralNorm (centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p) := hgood'.2.1
  have hH1_tr : Matrix.spectralNorm
      (centeredObsOp (fun j k ↦ Ω k j) p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p) := by
    have heq : centeredObsOp (fun j k ↦ Ω k j) p (Matrix.of fun _ _ ↦ (1 : ℝ)) =
        (centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ)))ᵀ := by
      ext j k; simp
    rw [heq, Matrix.spectralNorm_transpose]
    exact hH1_orig
  have hW1_bound := rmcLooUV_maxRowEuclideanNorm_le_add P Ω T hinc hΔ_max
  have hrow_step (i : Fin (2 * n + 1)) (idx : Fin n ⊕ Fin n) :
      (rmcLooDelta P Ω T p β γ i (t + 1)).rowL2Norm idx ≤
        ((20 + 3 * C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
          ((4 + 3 * C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax := by
    have hEi := step1_rmcLooE_spectralNorm_le P Ω hT hn ht1 hinc hp0 hα0 hγ0 hγ1 hc₅ hC₁₀ hC₀
      hC_init hβ_low hβ_up hSstar hgood hp1_step hα_up1 hind i
    have hdelta := rmcLooDelta_rowL2Norm_step_le P Ω T hinc hγ0 hγ1 (by linarith) i t hEi idx
    have hL_μr_i := (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind i).2
    have hE1_row (W : Matrix (Fin n) (Fin r) ℝ) (m₀ : Fin n) :
        (rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i t * W).rowL2Norm m₀ ≤
            (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
              W.maxRowEuclideanNorm ∧
          ((rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i t)ᵀ * W).rowL2Norm m₀ ≤
            (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) *
              W.maxRowEuclideanNorm :=
      rmcLooE1_row_mul_le P Ω hT hp0 hα0 hμ1 hγ0 hC_init hC₀_pos hβ_low hβ_up hSstar hα_up1
        i t hL_μr_i W m₀
    have hBL_eq : (Matrix.blockDilation (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) *
        rmcLooF P Ω T p β γ i (t + 1)) =
        Matrix.fromRows (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t *
            rmcLooV P Ω T p β γ i (t + 1))
          ((rmcLooE P.Lstar P.Sstar Ω T p β γ r i t)ᵀ * rmcLooU P Ω T p β γ i (t + 1)) := by
      rw [rmcLooF_def, Matrix.blockDilation_def,
        show (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t)ᴴ =
            (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t)ᵀ by
          ext a b; simp [Matrix.conjTranspose_apply],
        Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero]
    have hScomm (m : Fin (2 * n + 1)) :
        Matrix.spectralNorm (rmcLooScomm P Ω T p β γ m i t) ≤
          (8 / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ t := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      rw [rmcInductionHyp_def] at hind
      have hEi_s := hind.1 i
      have hEm_s := hind.1 m
      simp only [Nat.add_sub_cancel] at hEi_s hEm_s
      exact spectralNorm_rmcLooScomm_step_le P Ω T hμ1 hγ0 hγ1 (by linarith) m i s hEi_s hEm_s
    have hE2_row_bound :
        (match idx with
          | Sum.inl m₀ => (rmcLooE2 P.Lstar P.Sstar Ω T p β γ r i t *
              rmcLooV P Ω T p β γ i (t + 1)).rowL2Norm m₀
          | Sum.inr m₀ => ((rmcLooE2 P.Lstar P.Sstar Ω T p β γ r i t)ᵀ *
              rmcLooU P Ω T p β γ i (t + 1)).rowL2Norm m₀) ≤
          ((3 + 2 * C₁₀) / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
            (Real.sqrt (μ * r / n) + Δmax) + (1 / (2 * C₀)) * P.σr * Dmax := by
      rcases idx with m₀ | m₀
      · dsimp only
        by_cases him : i = rowLOO m₀
        · subst him
          rw [rmcLooE2_def, rowL2Norm_centeredObsOpLOO_rowLOO_mul_self]
          positivity
        · let m := rowLOO m₀
          obtain ⟨mask, hmask, hM⟩ := centeredObsOpLOO_row_mask Ω p him
          have hbern := (hgood.mat_bernstein_loo_le ht1 ht hn hp0 hp1 hC₁₀ m₀ hmask).1
          have hvb := (hgood.vec_bernstein_loo_le ht hn hp0 hp1 hC₁₀ m₀).1 i him
          have hZm := (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind m).1
          have hDm := by
            rw [rmcInductionHyp_def] at hind; exact hind.2.2.1 m i
          have hDi := by
            rw [rmcInductionHyp_def] at hind; exact hind.2.2.1 i m
          have hMi := (spectralNorm_centeredObsOpLOO_le Ω p i _).trans
            (step1_centeredObsOp_L_sub_spectralNorm_le P Ω T hn ht1 hinc hp0 hγ0 hγ1 hc₅ hC₁₀ hC₀
              hgood hp1_step hind i)
          rw [rmcLooE2_def]
          exact step2_E2_split_abstract P Ω hn hinc hp0 hγ0 hγ1 hc₅ hC₁₀ hC₀ hΔ_nn hp2 hp_b2
            hp_mb him (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar)
            (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar)
            (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r i t)
            _ _ _ _ _ _ _ _ _ _ _ _ mask (by abel)
            (rmcLooL_sub_decomp P Ω T p β γ m i t ht1).1
            (by rw [rmcLooDV_def]; abel) rfl
            (spectralNorm_rmcLooGpair_le_one P Ω T p β γ i m (t + 1))
            hvb hZm hMi ((frobNorm_rmcLooDV_le P Ω T p β γ i m (t + 1)).trans (hD_max i m)) hM hbern
            hH1_orig ((frobNorm_rmcLooDU_le P Ω T p β γ m i t).trans hDm)
            ((frobNorm_rmcLooDV_le P Ω T p β γ i m t).trans hDi)
            (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind m)
            (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind i)
            (hScomm m)
            ((maxRowEuclideanNorm_rmcLooV_le_rmcLooF P Ω T p β γ m t).trans
              (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind m))
            ((maxRowEuclideanNorm_rmcLooU_le_rmcLooF P Ω T p β γ i t).trans
              (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind i))
            (hW1_bound m).2
      · dsimp only
        by_cases him : i = colLOO m₀
        · subst him
          rw [rmcLooE2_def, centeredObsOpLOO_transpose, swapLOO_colLOO,
            rowL2Norm_centeredObsOpLOO_rowLOO_mul_self]
          positivity
        · let m := colLOO m₀
          have hi' : swapLOO i ≠ rowLOO m₀ := by
            intro h; apply him
            have := congrArg swapLOO h
            rwa [swapLOO_swapLOO, swapLOO_rowLOO] at this
          obtain ⟨mask, hmask, hM⟩ := centeredObsOpLOO_row_mask (fun j k ↦ Ω k j) p hi'
          have hbern := (hgood.mat_bernstein_loo_le ht1 ht hn hp0 hp1 hC₁₀ m₀ hmask).2
          have hvb := (hgood.vec_bernstein_loo_le ht hn hp0 hp1 hC₁₀ m₀).2 i him
          rw [centeredObsOpLOO_transpose] at hvb
          have hZm : maxAbsNorm ((rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar)ᵀ) ≤
              (12 * C₁₀ / C₀) * (P.σ1 / n) * γ ^ t := by
            rw [maxAbsNorm_transpose]
            exact (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind m).1
          have hDm := by
            rw [rmcInductionHyp_def] at hind; exact hind.2.2.1 m i
          have hDi := by
            rw [rmcInductionHyp_def] at hind; exact hind.2.2.1 i m
          have hMi : Matrix.spectralNorm (centeredObsOpLOO (fun j k ↦ Ω k j) p (swapLOO i)
              (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar)ᵀ) ≤
              (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ (t + 1) := by
            rw [← centeredObsOpLOO_transpose, Matrix.spectralNorm_transpose]
            exact (spectralNorm_centeredObsOpLOO_le Ω p i _).trans
              (step1_centeredObsOp_L_sub_spectralNorm_le P Ω T hn ht1 hinc hp0 hγ0 hγ1 hc₅ hC₁₀ hC₀
                hgood hp1_step hind i)
          rw [rmcLooE2_def, centeredObsOpLOO_transpose]
          exact step2_E2_split_abstract P (fun j k ↦ Ω k j) hn hinc hp0 hγ0 hγ1 hc₅ hC₁₀ hC₀
            hΔ_nn hp2 hp_b2 hp_mb hi'
            (rmcLooL P.Lstar P.Sstar Ω T p β γ r i t - P.Lstar)ᵀ
            (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar)ᵀ
            (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r i t)ᵀ
            _ _ _ _ _ _ _ _ _ _ _ _ mask
            (by rw [← Matrix.transpose_sub]; congr 1; abel)
            (rmcLooL_sub_decomp P Ω T p β γ m i t ht1).2
            (by rw [rmcLooDU_def]; abel) rfl
            (spectralNorm_rmcLooGpair_le_one P Ω T p β γ i m (t + 1))
            hvb hZm hMi ((frobNorm_rmcLooDU_le P Ω T p β γ i m (t + 1)).trans (hD_max i m)) hM hbern
            hH1_tr ((frobNorm_rmcLooDV_le P Ω T p β γ m i t).trans hDm)
            ((frobNorm_rmcLooDU_le P Ω T p β γ i m t).trans hDi)
            (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind m)
            (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind i)
            (hScomm m)
            ((maxRowEuclideanNorm_rmcLooU_le_rmcLooF P Ω T p β γ m t).trans
              (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind m))
            ((maxRowEuclideanNorm_rmcLooV_le_rmcLooF P Ω T p β γ i t).trans
              (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind i))
            (hW1_bound m).1
    have hE_row : (Matrix.blockDilation (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) *
        rmcLooF P Ω T p β γ i (t + 1)).rowL2Norm idx ≤
        ((7 / 2 + 2 * C₁₀) / C₀) * ((1 / (μ * r)) * P.σr) * γ ^ (t + 1) *
          (Real.sqrt (μ * r / n) + Δmax) + (1 / (2 * C₀)) * P.σr * Dmax := by
      have hκ_div : (1 / (2 * C₀)) * ((1 / (P.κ * μ * r)) * P.σr) ≤
          (1 / (2 * C₀)) * ((1 / (μ * r)) * P.σr) := by
        have h1 : 1 / (P.κ * μ * r) ≤ 1 / (μ * r) := by
          rw [one_div_le_one_div (by positivity) (by positivity)]
          nlinarith [P.one_le_κ, mul_pos hμ_pos hr_pos]
        gcongr
      rw [hBL_eq]
      rcases idx with m₀ | m₀
      · rw [Matrix.rowL2Norm_def]; dsimp only [Matrix.fromRows_apply_inl]
        have hsplit_e : rmcLooE P.Lstar P.Sstar Ω T p β γ r i t * rmcLooV P Ω T p β γ i (t + 1) =
            rmcLooE2 P.Lstar P.Sstar Ω T p β γ r i t * rmcLooV P Ω T p β γ i (t + 1) -
              rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i t * rmcLooV P Ω T p β γ i (t + 1) := by
          rw [rmcLooE_def, Matrix.sub_mul]
        rw [← Matrix.rowL2Norm_def, hsplit_e, sub_eq_add_neg]
        refine ((rowL2Norm_add_le _ _ m₀).trans ?_)
        rw [Matrix.rowL2Norm_neg]
        have h1 := (hE1_row (rmcLooV P Ω T p β γ i (t + 1)) m₀).1.trans
          (mul_le_mul (mul_le_mul_of_nonneg_right hκ_div (by positivity)) (hW1_bound i).2
            (maxRowEuclideanNorm_nonneg _) (by positivity))
        dsimp only at hE2_row_bound
        exact (add_le_add hE2_row_bound h1).trans_eq (by ring)
      · rw [Matrix.rowL2Norm_def]; dsimp only [Matrix.fromRows_apply_inr]
        have hsplit_e : (rmcLooE P.Lstar P.Sstar Ω T p β γ r i t)ᵀ *
            rmcLooU P Ω T p β γ i (t + 1) =
            (rmcLooE2 P.Lstar P.Sstar Ω T p β γ r i t)ᵀ * rmcLooU P Ω T p β γ i (t + 1) -
              (rmcLooE1 P.Lstar P.Sstar Ω T p β γ r i t)ᵀ * rmcLooU P Ω T p β γ i (t + 1) := by
          rw [rmcLooE_def, Matrix.transpose_sub, Matrix.sub_mul]
        rw [← Matrix.rowL2Norm_def, hsplit_e, sub_eq_add_neg]
        refine ((rowL2Norm_add_le _ _ m₀).trans ?_)
        rw [Matrix.rowL2Norm_neg]
        have h1 := (hE1_row (rmcLooU P Ω T p β γ i (t + 1)) m₀).2.trans
          (mul_le_mul (mul_le_mul_of_nonneg_right hκ_div (by positivity)) (hW1_bound i).1
            (maxRowEuclideanNorm_nonneg _) (by positivity))
        dsimp only at hE2_row_bound
        exact (add_le_add hE2_row_bound h1).trans_eq (by ring)
    have hC01_pos : 0 < C₀ - 1 := by linarith
    have hc_prod := step2_scale_prod (P := P) (t := t) hμ1 hγ0 hγ1 hC₁₀ hC₀ hΔ_nn hD_nn
    refine hdelta.trans ((add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hE_row (by positivity)).trans hc_prod)).trans_eq ?_)
    ring
  intro i
  refine ((rmcLooDelta P Ω T p β γ i (t + 1)).maxRowEuclideanNorm_le_iff_rowL2Norm ?_).mpr
    (hrow_step i)
  positivity

end Step2

/-! ### 4. Step 3: Frobenius Proximity Bound and Coupled Induction Step -/

section Step3

private lemma step3_WF_B3_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ)
    {p β γ μ c₄ c₅ C₁₀ C₀ Δmax Dmax : ℝ} {T_max t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht : t < T_max) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp_b2 : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp3 : 640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) ≤ p)
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t)
    (hΔ_nn : 0 ≤ Δmax) (hD_nn : 0 ≤ Dmax)
    (hΔ_max : ∀ idx : Fin (2 * n + 1),
      (rmcLooDelta P Ω T p β γ idx (t + 1)).maxRowEuclideanNorm ≤ Δmax)
    (hD_max : ∀ idx₁ idx₂ : Fin (2 * n + 1),
      frobNorm (rmcLooD P Ω T p β γ idx₁ idx₂ (t + 1)) ≤ Dmax)
    (m : Fin (2 * n + 1)) :
    let H3 := centeredObsOp Ω p
      (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t)
    let Q := (1 / (P.κ * μ * r)) * P.σr
    let S0 := Real.sqrt (μ * r / n) + Δmax
    frobNorm (H3 * rmcLooV P Ω T p β γ m (t + 1)) ≤
        (C₁₀ / (10 * C₀) + 1 / (2 * C₀)) * Q * γ ^ (t + 1) * S0 + (P.σr / 16) * Dmax ∧
      frobNorm (H3ᵀ * rmcLooU P Ω T p β γ m (t + 1)) ≤
        (C₁₀ / (10 * C₀) + 1 / (2 * C₀)) * Q * γ ^ (t + 1) * S0 + (P.σr / 16) * Dmax := by
  have hW1_bound := rmcLooUV_maxRowEuclideanNorm_le_add P Ω T hinc hΔ_max
  have hgood' := hgood
  rw [rmcGoodEvent_def] at hgood'
  have hH1_orig : Matrix.spectralNorm (centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p) := hgood'.2.1
  have hH1_tr : Matrix.spectralNorm
      (centeredObsOp (fun j k ↦ Ω k j) p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p) := by
    have heq : centeredObsOp (fun j k ↦ Ω k j) p (Matrix.of fun _ _ ↦ (1 : ℝ)) =
        (centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ)))ᵀ := by ext j k; simp
    rw [heq, Matrix.spectralNorm_transpose]; exact hH1_orig
  have hind' := hind
  rw [rmcInductionHyp_def] at hind'
  refine ⟨?_, ?_⟩
  · rw [(rmcLooL_sub_decomp P Ω T p β γ m 0 t ht1).1]
    exact step3_B3_abstract P Ω hn ht1 hinc hp0 hp1 hγ0 hγ1 hc₅ hC₁₀ hC₀ hΔ_nn hD_nn hp_b2 hp3
      hgood'.2.2.1.1 _ _ _ _ _ _ _ _
      (fun j ↦ rmcLooDV P Ω T p β γ m (rowLOO j) t)
      (fun j ↦ rmcLooDV P Ω T p β γ m (rowLOO j) (t + 1))
      (fun j ↦ rmcLooV P Ω T p β γ (rowLOO j) t)
      (fun j ↦ rmcLooV P Ω T p β γ (rowLOO j) (t + 1))
      (fun j ↦ rmcLooGpair P Ω T p β γ m (rowLOO j) t)
      (fun j ↦ rmcLooGpair P Ω T p β γ m (rowLOO j) (t + 1))
      (fun j ↦ by rw [rmcLooDV_def]; abel)
      (fun j ↦ by rw [rmcLooDV_def]; abel)
      (fun j ↦ spectralNorm_rmcLooGpair_le_one P Ω T p β γ m (rowLOO j) t)
      (fun j ↦ spectralNorm_rmcLooGpair_le_one P Ω T p β γ m (rowLOO j) (t + 1))
      (fun j ↦ (hgood.mat_bernstein_loo_le ht1 ht hn hp0 hp1 hC₁₀ j (Or.inl rfl)).1)
      hH1_orig
      (fun j ↦ (frobNorm_rmcLooDV_le P Ω T p β γ m (rowLOO j) t).trans (hind'.2.2.1 m (rowLOO j)))
      (fun j ↦ (frobNorm_rmcLooDV_le P Ω T p β γ m (rowLOO j) (t + 1)).trans
        (hD_max m (rowLOO j)))
      (fun j ↦ (maxRowEuclideanNorm_rmcLooV_le_rmcLooF P Ω T p β γ (rowLOO j) t).trans
        (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind (rowLOO j)))
      (fun j ↦ (hW1_bound (rowLOO j)).2)
      ((frobNorm_rmcLooDU_le P Ω T p β γ m 0 t).trans (hind'.2.2.1 m 0))
      ((frobNorm_rmcLooDV_le P Ω T p β γ 0 m t).trans (hind'.2.2.1 0 m))
      (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind m)
      (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind 0)
      (frobNorm_rmcLooScomm_zero_t_le P Ω T ht1 hinc hγ0 hγ1 (by linarith) hind m)
      (spectralNorm_rmcLooU_le_one P Ω T p β γ 0 t)
      ((maxRowEuclideanNorm_rmcLooU_le_rmcLooF P Ω T p β γ 0 t).trans
        (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind 0))
      (hW1_bound m).2
  · have hH3T : (centeredObsOp Ω p
        (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t))ᵀ =
        centeredObsOp (fun j k ↦ Ω k j) p
          (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t -
            rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t)ᵀ := by
      ext j k; simp
    rw [hH3T, (rmcLooL_sub_decomp P Ω T p β γ m 0 t ht1).2]
    exact step3_B3_abstract P (fun j k ↦ Ω k j) hn ht1 hinc hp0 hp1 hγ0 hγ1 hc₅ hC₁₀ hC₀
      hΔ_nn hD_nn hp_b2 hp3 hgood'.2.2.1.2 _ _ _ _ _ _ _ _
      (fun j ↦ rmcLooDU P Ω T p β γ m (colLOO j) t)
      (fun j ↦ rmcLooDU P Ω T p β γ m (colLOO j) (t + 1))
      (fun j ↦ rmcLooU P Ω T p β γ (colLOO j) t)
      (fun j ↦ rmcLooU P Ω T p β γ (colLOO j) (t + 1))
      (fun j ↦ rmcLooGpair P Ω T p β γ m (colLOO j) t)
      (fun j ↦ rmcLooGpair P Ω T p β γ m (colLOO j) (t + 1))
      (fun j ↦ by rw [rmcLooDU_def]; abel)
      (fun j ↦ by rw [rmcLooDU_def]; abel)
      (fun j ↦ spectralNorm_rmcLooGpair_le_one P Ω T p β γ m (colLOO j) t)
      (fun j ↦ spectralNorm_rmcLooGpair_le_one P Ω T p β γ m (colLOO j) (t + 1))
      (fun j ↦ (hgood.mat_bernstein_loo_le ht1 ht hn hp0 hp1 hC₁₀ j (Or.inl rfl)).2)
      hH1_tr
      (fun j ↦ (frobNorm_rmcLooDU_le P Ω T p β γ m (colLOO j) t).trans (hind'.2.2.1 m (colLOO j)))
      (fun j ↦ (frobNorm_rmcLooDU_le P Ω T p β γ m (colLOO j) (t + 1)).trans
        (hD_max m (colLOO j)))
      (fun j ↦ (maxRowEuclideanNorm_rmcLooU_le_rmcLooF P Ω T p β γ (colLOO j) t).trans
        (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind (colLOO j)))
      (fun j ↦ (hW1_bound (colLOO j)).1)
      ((frobNorm_rmcLooDV_le P Ω T p β γ m 0 t).trans (hind'.2.2.1 m 0))
      ((frobNorm_rmcLooDU_le P Ω T p β γ 0 m t).trans (hind'.2.2.1 0 m))
      (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind m)
      (spectralNorm_rmcLoo_diagonal_le P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ ht1 hind 0)
      (frobNorm_rmcLooScomm_zero_t_le P Ω T ht1 hinc hγ0 hγ1 (by linarith) hind m)
      (spectralNorm_rmcLooV_le_one P Ω T p β γ 0 t)
      ((maxRowEuclideanNorm_rmcLooV_le_rmcLooF P Ω T p β γ 0 t).trans
        (maxRowEuclideanNorm_rmcLooF_le_t P Ω T hinc hγ0 hγ1 hC₀ hC₁₀ hind 0))
      (hW1_bound m).1

private lemma step3_WF_induct_le {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ c₄ c₅ C₁₀ C₀ C_init Δmax Dmax : ℝ} {T_max t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht : t < T_max) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc₅ : 0 < c₅) (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp1_step : 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp2 : 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) ≤ p)
    (hp3 : 640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) ≤ p)
    (hα_up1 : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (hα_up2 : α ≤ (1 / (P.κ * μ * (r : ℝ) * Real.sqrt r)) * (γ / (2000 * K)))
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t)
    (hΔ_nn : 0 ≤ Δmax) (hD_nn : 0 ≤ Dmax)
    (hΔ_max : ∀ idx : Fin (2 * n + 1),
      (rmcLooDelta P Ω T p β γ idx (t + 1)).maxRowEuclideanNorm ≤ Δmax)
    (hD_max : ∀ idx₁ idx₂ : Fin (2 * n + 1),
      frobNorm (rmcLooD P Ω T p β γ idx₁ idx₂ (t + 1)) ≤ Dmax)
    (m : Fin (2 * n + 1)) :
    frobNorm (Matrix.blockDilation
        (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t - rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) *
        rmcLooF P Ω T p β γ m (t + 1)) ≤
      (C₁₀ / (2 * C₀)) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (P.σr / (10 * P.κ)) * Δmax + (P.σr / 8) * Dmax := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hμ1 := hinc.one_le
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos
  have hC₀_pos : 0 < C₀ := by linarith
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hp_b2 : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 *
      (Real.log n / n) ≤ p := by
    refine le_trans ?_ hp1_step
    have h400 : (400 : ℝ) ≤ 1152 := by norm_num
    have hk : P.κ ^ 2 ≤ P.κ ^ 4 := pow_le_pow_right₀ P.one_le_κ (by norm_num : 2 ≤ 4)
    have hr : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr1 (by norm_num : 2 ≤ 3)
    have hmul : 400 * P.κ ^ 2 * (r : ℝ) ^ 2 ≤ 1152 * P.κ ^ 4 * (r : ℝ) ^ 3 := by gcongr
    have hsub : 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 ≤
        1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 := by
      calc 400 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2
          = (c₅ ^ 2 * C₁₀ ^ 2 * μ ^ 2) * (400 * P.κ ^ 2 * (r : ℝ) ^ 2) := by ring
        _ ≤ (c₅ ^ 2 * C₁₀ ^ 2 * μ ^ 2) * (1152 * P.κ ^ 4 * (r : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 := by ring
    gcongr
  have hW1_bound := rmcLooUV_maxRowEuclideanNorm_le_add P Ω T hinc hΔ_max
  let Sdiff := obsProjLOO Ω m
    (rmcLooS P.Lstar P.Sstar Ω T p β γ r m t - rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t)
  let S2diff := obsProj Ω (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar) -
    obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar)
  let H3 := centeredObsOp Ω p
    (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t)
  let Hdiff := centeredObsOp Ω p (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar) -
    centeredObsOpLOO Ω p m (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar)
  have hEdiff : rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t -
      rmcLooE P.Lstar P.Sstar Ω T p β γ r m t =
      p⁻¹ • Sdiff - p⁻¹ • S2diff - H3 + Hdiff := by
    rw [rmcLooE_def, rmcLooE_def, rmcLooE1_def, rmcLooE1_def, rmcLooE2_def, rmcLooE2_def,
      obsProjLOO_zero, centeredObsOpLOO_zero]
    have hS : obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r m t - P.Sstar) -
        obsProj Ω (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar) = Sdiff - S2diff := by
      dsimp only [Sdiff, S2diff]
      rw [obsProjLOO_sub, obsProjLOO_sub, obsProjLOO_sub]
      abel
    have hH : centeredObsOp Ω p (rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t - P.Lstar) -
        centeredObsOpLOO Ω p m (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar) =
        -H3 + Hdiff := by
      dsimp only [H3, Hdiff]
      rw [centeredObsOp_sub, centeredObsOp_sub, centeredObsOp_sub]
      abel
    calc centeredObsOp Ω p (rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t - P.Lstar) -
            p⁻¹ • obsProj Ω (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar) -
          (centeredObsOpLOO Ω p m (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar) -
            p⁻¹ • obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r m t - P.Sstar))
        = p⁻¹ • (obsProjLOO Ω m (rmcLooS P.Lstar P.Sstar Ω T p β γ r m t - P.Sstar) -
              obsProj Ω (rmcLooS P.Lstar P.Sstar Ω T p β γ r 0 t - P.Sstar)) +
          (centeredObsOp Ω p (rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t - P.Lstar) -
            centeredObsOpLOO Ω p m (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - P.Lstar)) := by
          rw [smul_sub]; abel
      _ = p⁻¹ • (Sdiff - S2diff) + (-H3 + Hdiff) := by rw [hS, hH]
      _ = p⁻¹ • Sdiff - p⁻¹ • S2diff - H3 + Hdiff := by rw [smul_sub]; abel
  let Q := (1 / (P.κ * μ * r)) * P.σr
  let S0 := Real.sqrt (μ * r / n) + Δmax
  obtain ⟨hB1V, hB1U⟩ := step3_B1_frob_le P Ω hT ht1 hinc hp0 hα0 hγ0 hC₁₀ hC₀ hγ1 hC_init
    hβ_low hβ_up hSstar hΔ_nn hα_up2 hind m (hW1_bound m).2 (hW1_bound m).1
  have hL0_μr := (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 hC₁₀ hC₀ ht1 hind 0).2
  have hB2_gen := obsProj_sub_obsProjLOO_outlier_frob_le P Ω hT hp0 hα0 hμ1 hγ0 hC_init hC₀_pos
    hβ_low hβ_up hSstar hα_up1 m t hL0_μr
  have hB2V : frobNorm (p⁻¹ • (S2diff * rmcLooV P Ω T p β γ m (t + 1))) ≤
      (1 / (2 * C₀)) * Q * γ ^ (t + 1) * S0 :=
    (hB2_gen (rmcLooV P Ω T p β γ m (t + 1))).1.trans
      (mul_le_mul_of_nonneg_left (hW1_bound m).2 (by positivity))
  have hB2U : frobNorm (p⁻¹ • (S2diffᵀ * rmcLooU P Ω T p β γ m (t + 1))) ≤
      (1 / (2 * C₀)) * Q * γ ^ (t + 1) * S0 :=
    (hB2_gen (rmcLooU P Ω T p β γ m (t + 1))).2.trans
      (mul_le_mul_of_nonneg_left (hW1_bound m).1 (by positivity))
  obtain ⟨hB3V, hB3U⟩ := step3_WF_B3_le P Ω T hn ht1 ht hinc hp0 hp1 hγ0 hγ1 hc₅ hC₁₀ hC₀
    hgood hp_b2 hp3 hind hΔ_nn hD_nn hΔ_max hD_max m
  have hB4 := step3_B4_frob_le P Ω T hn ht1 ht hinc hp0 hp1 hγ0 hγ1 hc₅ hC₁₀ hC₀ hΔ_nn hgood
    hp1_step hp2 hind m (hW1_bound m).2 (hW1_bound m).1
  have hV_tri : frobNorm ((rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t -
        rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) * rmcLooV P Ω T p β γ m (t + 1)) ≤
      frobNorm (p⁻¹ • (Sdiff * rmcLooV P Ω T p β γ m (t + 1))) +
        frobNorm (p⁻¹ • (S2diff * rmcLooV P Ω T p β γ m (t + 1))) +
        frobNorm (H3 * rmcLooV P Ω T p β γ m (t + 1)) +
        frobNorm (Hdiff * rmcLooV P Ω T p β γ m (t + 1)) := by
    rw [hEdiff, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    exact (frobNorm_add_le _ _).trans (add_le_add
      ((frobNorm_sub_le _ _).trans (add_le_add (frobNorm_sub_le _ _) le_rfl)) le_rfl)
  have hU_tri : frobNorm ((rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t -
        rmcLooE P.Lstar P.Sstar Ω T p β γ r m t)ᵀ * rmcLooU P Ω T p β γ m (t + 1)) ≤
      frobNorm (p⁻¹ • (Sdiffᵀ * rmcLooU P Ω T p β γ m (t + 1))) +
        frobNorm (p⁻¹ • (S2diffᵀ * rmcLooU P Ω T p β γ m (t + 1))) +
        frobNorm (H3ᵀ * rmcLooU P Ω T p β γ m (t + 1)) +
        frobNorm (Hdiffᵀ * rmcLooU P Ω T p β γ m (t + 1)) := by
    rw [hEdiff, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    exact (frobNorm_add_le _ _).trans (add_le_add
      ((frobNorm_sub_le _ _).trans (add_le_add (frobNorm_sub_le _ _) le_rfl)) le_rfl)
  have hsum_all : frobNorm (Matrix.blockDilation
        (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t - rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) *
        rmcLooF P Ω T p β γ m (t + 1)) ≤
      ((7 * C₁₀ / 20 + 5 / 2) / C₀) * Q * γ ^ (t + 1) * S0 + (P.σr / 8) * Dmax := by
    rw [rmcLooF_def]
    refine (frobNorm_blockDilation_mul_fromRows_le _ _ _).trans ?_
    have hcomb := add_le_add hV_tri hU_tri
    have h4 : (frobNorm (p⁻¹ • (Sdiff * rmcLooV P Ω T p β γ m (t + 1))) +
          frobNorm (p⁻¹ • (S2diff * rmcLooV P Ω T p β γ m (t + 1))) +
          frobNorm (H3 * rmcLooV P Ω T p β γ m (t + 1)) +
          frobNorm (Hdiff * rmcLooV P Ω T p β γ m (t + 1))) +
        (frobNorm (p⁻¹ • (Sdiffᵀ * rmcLooU P Ω T p β γ m (t + 1))) +
          frobNorm (p⁻¹ • (S2diffᵀ * rmcLooU P Ω T p β γ m (t + 1))) +
          frobNorm (H3ᵀ * rmcLooU P Ω T p β γ m (t + 1)) +
          frobNorm (Hdiffᵀ * rmcLooU P Ω T p β γ m (t + 1))) =
        (frobNorm (p⁻¹ • (Sdiff * rmcLooV P Ω T p β γ m (t + 1))) +
          frobNorm (p⁻¹ • (Sdiffᵀ * rmcLooU P Ω T p β γ m (t + 1)))) +
        (frobNorm (p⁻¹ • (S2diff * rmcLooV P Ω T p β γ m (t + 1))) +
          frobNorm (p⁻¹ • (S2diffᵀ * rmcLooU P Ω T p β γ m (t + 1)))) +
        (frobNorm (H3 * rmcLooV P Ω T p β γ m (t + 1)) +
          frobNorm (H3ᵀ * rmcLooU P Ω T p β γ m (t + 1))) +
        (frobNorm (Hdiff * rmcLooV P Ω T p β γ m (t + 1)) +
          frobNorm (Hdiffᵀ * rmcLooU P Ω T p β γ m (t + 1))) := by ring
    refine hcomb.trans ?_
    rw [h4]
    exact (add_le_add (add_le_add (add_le_add (add_le_add hB1V hB1U) (add_le_add hB2V hB2U))
      (add_le_add hB3V hB3U)) hB4).trans_eq (by dsimp only [Q, S0]; ring)
  have h2C₀_pos : 0 < 2 * C₀ := by linarith
  have hcoeff1 : (7 * C₁₀ / 20 + 5 / 2) / C₀ ≤ C₁₀ / (2 * C₀) := by
    rw [div_le_div_iff₀ hC₀_pos h2C₀_pos]
    have hnum : (7 * C₁₀ / 20 + 5 / 2) * 2 ≤ C₁₀ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hnum hC₀_pos.le
    linarith
  have hcoeff2 : (C₁₀ / (2 * C₀)) * Q * γ ^ (t + 1) ≤ P.σr / (10 * P.κ) := by
    have h1 : C₁₀ / (2 * C₀) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ h2C₀_pos (by norm_num)]; linarith
    have h2 : 1 / (μ * r) ≤ 1 :=
      div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hμ1 hr1) (mul_nonneg hμ_pos.le hr_pos.le)
    have h3 : γ ^ (t + 1) ≤ 1 := pow_le_one₀ hγ0.le hγ1
    have h1_nn : 0 ≤ C₁₀ / (2 * C₀) := div_nonneg (by linarith) h2C₀_pos.le
    have h2_nn : 0 ≤ 1 / (μ * r) := one_div_nonneg.mpr (mul_nonneg hμ_pos.le hr_pos.le)
    have h3_nn : 0 ≤ γ ^ (t + 1) := pow_nonneg hγ0.le _
    have h4_nn : 0 ≤ P.σr / P.κ := div_nonneg hσr_pos.le hκ_pos.le
    calc (C₁₀ / (2 * C₀)) * Q * γ ^ (t + 1)
        = (C₁₀ / (2 * C₀)) * (1 / (μ * r)) * γ ^ (t + 1) * (P.σr / P.κ) := by dsimp only [Q]; ring
      _ ≤ (1 / 10) * 1 * 1 * (P.σr / P.κ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul h1 h2 h2_nn (by norm_num)) h3 h3_nn (by norm_num)) h4_nn
      _ = P.σr / (10 * P.κ) := by ring
  have hQ_nn : 0 ≤ Q := mul_nonneg (one_div_nonneg.mpr
    (mul_nonneg (mul_nonneg hκ_pos.le hμ_pos.le) hr_pos.le)) hσr_pos.le
  have hS0_nn : 0 ≤ S0 := add_nonneg (Real.sqrt_nonneg _) hΔ_nn
  refine hsum_all.trans ?_
  calc ((7 * C₁₀ / 20 + 5 / 2) / C₀) * Q * γ ^ (t + 1) * S0 + (P.σr / 8) * Dmax
      ≤ (C₁₀ / (2 * C₀)) * Q * γ ^ (t + 1) * S0 + (P.σr / 8) * Dmax :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff1 hQ_nn)
            (pow_nonneg hγ0.le _)) hS0_nn) le_rfl
    _ = (C₁₀ / (2 * C₀)) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
          ((C₁₀ / (2 * C₀)) * Q * γ ^ (t + 1)) * Δmax + (P.σr / 8) * Dmax := by
        dsimp only [Q, S0]; ring
    _ ≤ (C₁₀ / (2 * C₀)) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
          (P.σr / (10 * P.κ)) * Δmax + (P.σr / 8) * Dmax :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff2 hΔ_nn)) le_rfl

/-- Section 5 induction step (`\label{sec:induction}`, `main.tex:661–1107`): advances the
four-conjunct leave-one-out hypothesis `RMCInductionHyp` from `t ≥ 1` to `t + 1` under
`RMCGoodEvent` and the sampling/sparsity conditions `\eqref{eq:constants}`. -/
theorem rmc_induction_step {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ c₄ c₅ C₁₀ C₀ C_init : ℝ} {T_max t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (ht : t < T_max) (hinc : P.IsIncoherent μ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc₅ : 0 < c₅)
    (hC₁₀ : 21 ≤ C₁₀) (hC₀ : 8640 * C₁₀ ≤ C₀) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hgood : RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀)
    (hp1_step : 1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
      (Real.log n / n) ≤ p)
    (hp2 : 230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) ≤ p)
    (hp3 : 640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) ≤ p)
    (hα_up1 : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)))
    (hα_up2 : α ≤ (1 / (P.κ * μ * (r : ℝ) * Real.sqrt r)) * (γ / (2000 * K)))
    (hind : RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t) :
    RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ (t + 1) := by
  have hμ1 := hinc.one_le
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
  have hκ1 := P.one_le_κ; have hκ_pos := P.κ_pos; have hσr_pos := P.σr_pos
  have hC₀_pos : 0 < C₀ := by linarith
  have hE (i : Fin (2 * n + 1)) := step1_rmcLooE_spectralNorm_le P Ω hT hn ht1 hinc hp0 hα0
    hγ0 hγ1 hc₅ hC₁₀ hC₀ hC_init hβ_low hβ_up hSstar hgood hp1_step hα_up1 hind i
  let Δmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin (2 * n + 1) ↦ (rmcLooDelta P Ω T p β γ i (t + 1)).maxRowEuclideanNorm
  let Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun q : Fin (2 * n + 1) × Fin (2 * n + 1) ↦ frobNorm (rmcLooD P Ω T p β γ q.1 q.2 (t + 1))
  have hΔ_bound (i : Fin (2 * n + 1)) :
      (rmcLooDelta P Ω T p β γ i (t + 1)).maxRowEuclideanNorm ≤ Δmax :=
    Finset.le_sup' (fun i : Fin (2 * n + 1) ↦
      (rmcLooDelta P Ω T p β γ i (t + 1)).maxRowEuclideanNorm) (Finset.mem_univ i)
  have hD_bound (a b : Fin (2 * n + 1)) :
      frobNorm (rmcLooD P Ω T p β γ a b (t + 1)) ≤ Dmax :=
    Finset.le_sup' (fun q : Fin (2 * n + 1) × Fin (2 * n + 1) ↦
      frobNorm (rmcLooD P Ω T p β γ q.1 q.2 (t + 1))) (Finset.mem_univ (a, b))
  have hΔ_nn : 0 ≤ Δmax :=
    (rmcLooDelta P Ω T p β γ 0 (t + 1)).maxRowEuclideanNorm_nonneg.trans (hΔ_bound 0)
  have hD_nn : 0 ≤ Dmax := (frobNorm_nonneg _).trans (hD_bound 0 0)
  have hΔ_ineq : Δmax ≤
      ((20 + 3 * C₁₀) / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        ((4 + 3 * C₁₀) / C₀) * Δmax + (1 / C₀) * Dmax :=
    Finset.sup'_le _ _ fun i _ ↦
      step2_delta_ineq P Ω hT hn ht1 ht hinc hp0 hp1 hα0 hγ0 hγ1 hc₅ hC₁₀ hC₀ hC_init hβ_low
        hβ_up hSstar hgood hp1_step hp2 hp3 hα_up1 hind hΔ_nn hD_nn hΔ_bound hD_bound i
  have hWF (m : Fin (2 * n + 1)) := step3_WF_induct_le P Ω hT hn ht1 ht hinc hp0 hp1 hα0 hγ0 hγ1
    hc₅ hC₁₀ hC₀ hC_init hβ_low hβ_up hSstar hgood hp1_step hp2 hp3 hα_up1 hα_up2 hind hΔ_nn hD_nn
    hΔ_bound hD_bound m
  have hD0 (m : Fin (2 * n + 1)) : frobNorm (rmcLooD P Ω T p β γ 0 m (t + 1)) ≤
      (C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (1 / (5 * P.κ)) * Δmax + (1 / 4) * Dmax := by
    refine (frobNorm_rmcLooD_zero_step_le P Ω T hμ1 hγ0 hγ1 (by linarith) m t
      (hE 0) (hE m)).trans ((mul_le_mul_of_nonneg_left (hWF m) (by positivity)).trans_eq ?_)
    field_simp [hσr_pos.ne', hC₀_pos.ne', hκ_pos.ne', hμ_pos.ne', hr_pos.ne']; ring
  have hD_half : Dmax ≤
      (2 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (2 / (5 * P.κ)) * Δmax + (1 / 2) * Dmax := by
    refine Finset.sup'_le _ _ fun q _ ↦
      (frobNorm_rmcLooD_triangle P Ω T p β γ q.1 q.2 (t + 1)).trans ?_
    rw [frobNorm_rmcLooD_swap P Ω T p β γ 0 q.1 (t + 1)]
    exact (add_le_add (hD0 q.1) (hD0 q.2)).trans_eq (by ring)
  have hD_eq : Dmax ≤
      (4 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (4 / (5 * P.κ)) * Δmax := by
    linarith [show (4 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
        (4 / (5 * P.κ)) * Δmax =
        2 * ((2 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
          (2 / (5 * P.κ)) * Δmax) by ring]
  let U := ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1)
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hD_crude : Dmax ≤ U + Δmax := by
    have hc1 : (4 * C₁₀ / C₀) * (1 / P.κ) ≤ 1 := by
      have h1 : 4 * C₁₀ / C₀ ≤ 1 := (div_le_one hC₀_pos).mpr (by linarith)
      have h2 : 1 / P.κ ≤ 1 := div_le_one_of_le₀ hκ1 hκ_pos.le
      calc (4 * C₁₀ / C₀) * (1 / P.κ) ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have hc2 : 4 / (5 * P.κ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc Dmax ≤ ((4 * C₁₀ / C₀) * (1 / P.κ)) * U + (4 / (5 * P.κ)) * Δmax :=
          hD_eq.trans_eq (by dsimp only [U]; ring)
      _ ≤ 1 * U + 1 * Δmax := by gcongr
      _ = U + Δmax := by ring
  have hΔ_final : Δmax ≤ (5 * C₁₀ / C₀) * U := by
    have hΔ_ineq' : Δmax ≤ ((20 + 3 * C₁₀) / C₀) * U + ((4 + 3 * C₁₀) / C₀) * Δmax +
        (1 / C₀) * Dmax := hΔ_ineq.trans_eq (by dsimp only [U]; ring)
    have hstep : (1 - (5 + 3 * C₁₀) / C₀) * Δmax ≤ ((21 + 3 * C₁₀) / C₀) * U := by
      have h1 : Δmax ≤ ((20 + 3 * C₁₀) / C₀) * U + ((4 + 3 * C₁₀) / C₀) * Δmax +
          (1 / C₀) * (U + Δmax) :=
        hΔ_ineq'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD_crude (by positivity)))
      have h2 : ((20 + 3 * C₁₀) / C₀) * U + ((4 + 3 * C₁₀) / C₀) * Δmax +
          (1 / C₀) * (U + Δmax) =
          ((21 + 3 * C₁₀) / C₀) * U + ((5 + 3 * C₁₀) / C₀) * Δmax := by ring
      linarith
    have h45 : (4 / 5 : ℝ) ≤ 1 - (5 + 3 * C₁₀) / C₀ := by
      have : (5 + 3 * C₁₀) / C₀ ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hC₀_pos (by norm_num)]; linarith
      linarith
    have h4C : (21 + 3 * C₁₀) / C₀ ≤ 4 * C₁₀ / C₀ :=
      div_le_div_of_nonneg_right (by linarith) hC₀_pos.le
    have h45_Δ : (4 / 5 : ℝ) * Δmax ≤ (4 * C₁₀ / C₀) * U :=
      (mul_le_mul_of_nonneg_right h45 hΔ_nn).trans
        (hstep.trans (mul_le_mul_of_nonneg_right h4C hU_nn))
    linarith [show (4 / 5 : ℝ) * ((5 * C₁₀ / C₀) * U) = (4 * C₁₀ / C₀) * U by ring]
  have hD_final : Dmax ≤
      (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
    calc Dmax ≤ (4 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
            (4 / (5 * P.κ)) * ((5 * C₁₀ / C₀) * U) :=
          hD_eq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ_final (by positivity)))
      _ = (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
          dsimp only [U]; ring
  have hWF_final (m : Fin (2 * n + 1)) :
      frobNorm (Matrix.blockDilation
          (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t - rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) *
          rmcLooF P Ω T p β γ m (t + 1)) ≤
        (2 * C₁₀ / C₀) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
    calc frobNorm (Matrix.blockDilation
            (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 t - rmcLooE P.Lstar P.Sstar Ω T p β γ r m t) *
            rmcLooF P Ω T p β γ m (t + 1))
        ≤ (C₁₀ / (2 * C₀)) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) +
            (P.σr / (10 * P.κ)) * ((5 * C₁₀ / C₀) * U) +
            (P.σr / 8) *
              ((8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1)) := by
          refine (hWF m).trans (add_le_add (add_le_add le_rfl ?_) ?_)
          · exact mul_le_mul_of_nonneg_left hΔ_final (by positivity)
          · exact mul_le_mul_of_nonneg_left hD_final (by positivity)
      _ = (2 * C₁₀ / C₀) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ (t + 1) := by
          dsimp only [U]; ring
  rw [rmcInductionHyp_def]
  exact ⟨fun i ↦ by simpa only [Nat.add_sub_cancel] using hE i,
    fun i ↦ (hΔ_bound i).trans (hΔ_final.trans_eq (by dsimp only [U]; ring)),
    fun i m ↦ (hD_bound i m).trans hD_final,
    fun m ↦ by simpa only [Nat.add_sub_cancel] using hWF_final m⟩

end Step3

end Papers.arxiv_2407_19446
