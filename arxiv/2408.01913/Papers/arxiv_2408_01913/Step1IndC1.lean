module

public import Papers.arxiv_2408_01913.Step1IndBounds

import Mathlib.Analysis.Analytic.Constructions

/-!
# Inductive Step-1 Helper Estimates and Separated Case `(C1)_s`

Proves the shared inductive Step-1 determinant-perturbation and Schur-domain lemmas together with
the separated-regime root selection and `ScalePropD`/`ScalePropF` verification (`step1_ind_caseC1`)
for `s → s + 1` (`s ≥ 1`) in `arXiv:2408.01913v1` (`ShiWen-manuscript.tex`, Section 4.3 Step 1,
lines 1621–1904).

## Main declarations

- `ind_dom_from_prev`: `ScalePropD.schur_dom` `dBound` inheritance under `δ_s^5` perturbation.
- `det_pert_lt_delta_four`: determinant perturbation bound `≤ δ_s^4` from `0`-Sobolev estimates.
- `schur_model_analytic_and_det_lb`: analyticity, `0`-norm bound, and determinant lower bound on
  `templateSchurMat` at scale `s`.
- `step1_ind_caseC1`: inductive Step-1 spectral root and `ScalePropD`/`ScalePropF` in Case `(C1)_s`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section Step1IndC1Section

variable {d : ℕ}

/-- Derive `2 ≤ γ / δ_0` from the `s = 0` decay inequality `δ_1^(2/75) ≤ (1/8) * δ_0^(2/75)`. -/
lemma two_le_ratio_delta0_of_rpow_le {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hdec : (deltaSeq γ ε₀ 1) ^ ((2 : ℝ) / 75) ≤
      (1 / 8) * (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 75)) :
    2 ≤ γ / deltaSeq γ ε₀ 0 := by
  have hδ0_pos := deltaSeq_pos hγ hε₀ 0
  have hδ1_eq : deltaSeq γ ε₀ 1 = (deltaSeq γ ε₀ 0 / γ) ^ (29 : ℕ) * deltaSeq γ ε₀ 0 := by
    rw [deltaSeq_succ, show (30 : ℕ) = 29 + 1 by norm_num, pow_succ]; field_simp [hγ.ne']
  have hdiv : (deltaSeq γ ε₀ 1 / deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 75) ≤ 1 / 8 := by
    rw [Real.div_rpow (deltaSeq_pos hγ hε₀ 1).le hδ0_pos.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hδ0_pos _)]
    exact hdec
  have h58 : (deltaSeq γ ε₀ 0 / γ) ^ ((58 : ℝ) / 75) ≤ 1 / 8 := by
    rwa [hδ1_eq, mul_div_cancel_right₀ _ hδ0_pos.ne', ← Real.rpow_natCast _ 29,
      ← Real.rpow_mul (div_pos hδ0_pos hγ).le,
      show ((29 : ℕ) : ℝ) * ((2 : ℝ) / 75) = (58 : ℝ) / 75 by norm_num] at hdiv
  by_contra hlt; push Not at hlt
  have hhalf : (1 / 2 : ℝ) < deltaSeq γ ε₀ 0 / γ := by
    rw [div_lt_iff₀ hδ0_pos] at hlt
    rw [lt_div_iff₀ hγ]; linarith
  have h1 : (1 / 2 : ℝ) ^ ((58 : ℝ) / 75) < (deltaSeq γ ε₀ 0 / γ) ^ ((58 : ℝ) / 75) :=
    Real.rpow_lt_rpow (by positivity) hhalf (by norm_num)
  have h2 : (1 / 8 : ℝ) < (1 / 2 : ℝ) ^ ((58 : ℝ) / 75) := by
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ < (1 / 2 : ℝ) ^ ((58 : ℝ) / 75) :=
          Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Derive `((2 : ℝ) ^ (s + 1)) ^ 2 * δ_s ^ 5 < δ_s` from the superexponential bound in
`IndEpsPack`. -/
lemma ind_card_sq_delta5_lt {R γ ε₀ : ℝ} {v : ℂ → ℂ} {s : ℕ}
    (hv_nn : 0 ≤ stripSupNorm R v) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ_lt1 : deltaSeq γ ε₀ s < 1)
    (hsup : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) < 1) :
    ((2 : ℝ) ^ (s + 1)) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ) < deltaSeq γ ε₀ s := by
  have hδ_pos := deltaSeq_pos hγ hε₀ s
  have hm1 : (1 : ℝ) ≤ (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) :=
    one_le_pow₀ (by linarith)
  have h1 : ((2 : ℝ) ^ (s + 1)) ^ 2 * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) < 1 := by
    nlinarith [mul_nonneg (sq_nonneg ((2 : ℝ) ^ (s + 1)))
      (Real.rpow_nonneg hδ_pos.le ((1 : ℝ) / 12))]
  have hd4 : (deltaSeq γ ε₀ s) ^ (4 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
  have h5 : (deltaSeq γ ε₀ s) ^ (5 : ℝ) = (deltaSeq γ ε₀ s) ^ (4 : ℝ) * deltaSeq γ ε₀ s := by
    calc (deltaSeq γ ε₀ s) ^ (5 : ℝ) = (deltaSeq γ ε₀ s) ^ ((4 : ℝ) + 1) := by norm_num
      _ = (deltaSeq γ ε₀ s) ^ (4 : ℝ) * (deltaSeq γ ε₀ s) ^ (1 : ℝ) := Real.rpow_add hδ_pos 4 1
      _ = (deltaSeq γ ε₀ s) ^ (4 : ℝ) * deltaSeq γ ε₀ s := by rw [Real.rpow_one]
  rw [h5, ← mul_assoc]
  have hlt1 : ((2 : ℝ) ^ (s + 1)) ^ 2 * (deltaSeq γ ε₀ s) ^ (4 : ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd4 (sq_nonneg _)) h1
  nlinarith

/-- Construct `dBound` for `ScalePropD.schur_dom` at `s + 1` from `supDiagZeroNorm U S_model`
and diagonal perturbation `≤ δ_s^5`. -/
lemma ind_dom_from_prev {A : Finset (Fin d → ℝ)} {R γ ε₀ : ℝ} {v : ℂ → ℂ} {s : ℕ}
    {U : Set ℂ} {S_big S_model : ℂ → Matrix A A ℂ}
    (hcard : A.card ≤ 2 ^ (s + 1)) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hδ0_γ : 2 ≤ γ / deltaSeq γ ε₀ 0)
    (h4v : 4 * deltaSeq γ ε₀ 0 < 2 * stripSupNorm R v)
    (hcard_d5 : ((2 : ℝ) ^ (s + 1)) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ) < deltaSeq γ ε₀ s)
    (hM_bd : ∀ w ∈ U, matZeroNorm (S_model w) ≤ 4 * stripSupNorm R v)
    (hM_sup : supDiagZeroNorm U S_model <
      2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l)
    (hdiff : ∀ w ∈ U, ∀ u, (rectMatDiagSup (S_big w - S_model w) u : ℝ) ≤
      (deltaSeq γ ε₀ s) ^ (5 : ℝ)) :
    ∃ dBound : (Fin d → ℝ) → ℝ, (∀ u, 0 ≤ dBound u) ∧
      ∑ u ∈ diffFinset A A, dBound u <
        2 * stripSupNorm R v + ∑ l ∈ Finset.range (s + 1), deltaSeq γ ε₀ l ∧
      2 * stripSupNorm R v + ∑ l ∈ Finset.range (s + 1), deltaSeq γ ε₀ l < 4 * stripSupNorm R v ∧
      ∀ w ∈ U, ∀ u, (rectMatDiagSup (S_big w) u : ℝ) ≤ dBound u := by
  let dBound : (Fin d → ℝ) → ℝ := fun u ↦ if u ∈ diffFinset A A then
    sSup ((fun w ↦ (rectMatDiagSup (S_model w) u : ℝ)) '' U) + (deltaSeq γ ε₀ s) ^ (5 : ℝ) else 0
  have hδ_pos := deltaSeq_pos hγ hε₀ s
  have hδ0_pos := deltaSeq_pos hγ hε₀ 0
  have hsSup_nn (u : Fin d → ℝ) :
      0 ≤ sSup ((fun w ↦ (rectMatDiagSup (S_model w) u : ℝ)) '' U) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact NNReal.coe_nonneg _)
  have hsum_s1 := sum_deltaSeq_le_two_mul hγ hε₀ hδ0_γ (s + 1)
  refine ⟨dBound, fun u ↦ by
      dsimp only [dBound]; split_ifs
      · exact add_nonneg (hsSup_nn u) (Real.rpow_pos_of_pos hδ_pos 5).le
      · exact le_rfl,
    ?_, by linarith, fun w hw u ↦ ?_⟩
  · have hsum_eq : ∑ u ∈ diffFinset A A, dBound u =
        supDiagZeroNorm U S_model + (diffFinset A A).card * (deltaSeq γ ε₀ s) ^ (5 : ℝ) := by
      dsimp only [dBound]
      rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h,
        Finset.sum_add_distrib, ← supDiagZeroNorm_def, Finset.sum_const, nsmul_eq_mul]
    have hcard_diff : ((diffFinset A A).card : ℝ) ≤ ((2 : ℝ) ^ (s + 1)) ^ 2 := by
      have h1 : (diffFinset A A).card ≤ A.card ^ 2 := by
        rw [diffFinset_def]; exact Finset.card_image_le.trans (by simp [sq])
      have h2 : A.card ^ 2 ≤ (2 ^ (s + 1)) ^ 2 := Nat.pow_le_pow_left hcard 2
      exact_mod_cast h1.trans h2
    rw [hsum_eq, Finset.sum_range_succ]
    linarith [mul_le_mul_of_nonneg_right hcard_diff (Real.rpow_pos_of_pos hδ_pos 5).le]
  · by_cases hu : u ∈ diffFinset A A
    · dsimp only [dBound]; simp only [hu, ↓reduceIte]
      have htri : (rectMatDiagSup (S_big w) u : ℝ) ≤
          (rectMatDiagSup (S_model w) u : ℝ) + (rectMatDiagSup (S_big w - S_model w) u : ℝ) := by
        have h := rectMatDiagSup_add_le (S_model w) (S_big w - S_model w) u
        rw [add_sub_cancel] at h; exact_mod_cast h
      have hsup : (rectMatDiagSup (S_model w) u : ℝ) ≤
          sSup ((fun w' ↦ (rectMatDiagSup (S_model w') u : ℝ)) '' U) := by
        refine le_csSup ⟨4 * stripSupNorm R v, ?_⟩ ⟨w, hw, rfl⟩
        rintro _ ⟨w', hw', rfl⟩
        exact (by rw [rectMatZeroNorm_def]
                  exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hu :
          (rectMatDiagSup (S_model w') u : ℝ) ≤ rectMatZeroNorm (S_model w')).trans (hM_bd w' hw')
      exact htri.trans (add_le_add hsup (hdiff w hw u))
    · rw [rectMatDiagSup_eq_zero_of_not_mem _ hu, NNReal.coe_zero]
      dsimp only [dBound]; simp [hu]

/-- Determinant perturbation bound `≤ δ_s^4` from `matZeroNorm M_mod ≤ 4 |v|_R` and
`matZeroNorm (M_big - M_mod) ≤ (#A)^2 δ_s^5`. -/
lemma det_pert_lt_delta_four {A : Finset (Fin d → ℝ)} {R γ ε₀ : ℝ} {v : ℂ → ℂ} {s : ℕ}
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ_lt1 : deltaSeq γ ε₀ s < 1)
    (hcard : A.card ≤ 2 ^ (s + 1))
    (hsup_bd : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) < 1)
    {M_big M_mod : Matrix A A ℂ}
    (hM_bd : matZeroNorm M_mod ≤ 4 * stripSupNorm R v)
    (hdiff : matZeroNorm (M_big - M_mod) ≤ (A.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ)) :
    ‖M_big.det - M_mod.det‖ ≤ (deltaSeq γ ε₀ s) ^ (4 : ℝ) := by
  have hδ_pos := deltaSeq_pos hγ hε₀ s
  have hcard_r : (A.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (s + 1)) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left hcard 2
  have hv0 : 0 ≤ stripSupNorm R v := by
    have := (rectMatZeroNorm_nonneg M_mod).trans hM_bd; linarith
  have hm_ge1 : (1 : ℝ) ≤ (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) :=
    one_le_pow₀ (by linarith)
  have hd_le1 : (A.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ) ≤ 4 := by
    have h1 : ((2 : ℝ) ^ (s + 1)) ^ 2 * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) < 1 := by
      nlinarith [mul_nonneg (sq_nonneg ((2 : ℝ) ^ (s + 1)))
        (Real.rpow_nonneg hδ_pos.le ((1 : ℝ) / 12))]
    have hd5 : (deltaSeq γ ε₀ s) ^ (5 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) :=
      Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
    exact ((mul_le_mul hcard_r hd5 (by positivity) (by positivity)).trans h1.le).trans
      (by norm_num)
  have hdet := norm_det_add_sub_det_le M_mod (M_big - M_mod) hM_bd hdiff
  rw [add_sub_cancel] at hdet
  refine hdet.trans ?_
  have hbase_le : (4 * stripSupNorm R v + (A.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ^
      (A.card - 1) ≤ (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) ((Nat.sub_le _ _).trans hcard))
  have hsq_sup : (((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12)) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
        (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12) := by positivity
    nlinarith
  have hd_sq : ((deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12)) ^ 2 = (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ_pos.le]; norm_num
  have h4_le : ((2 : ℝ) ^ (s + 1)) ^ 4 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) ≤ 1 := by
    have hexp : (((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
        (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12)) ^ 2 =
        (((2 : ℝ) ^ (s + 1)) ^ 4 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
          (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6)) * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) := by
      calc _ = (((2 : ℝ) ^ (s + 1)) ^ 2) ^ 2 *
              ((4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1))) ^ 2 *
              ((deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 12)) ^ 2 := by ring
        _ = _ := by rw [hd_sq]; ring
    rw [hexp] at hsq_sup
    nlinarith [mul_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ (s + 1)) ^ 4 *
      (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1))) (Real.rpow_nonneg hδ_pos.le ((1 : ℝ) / 6))]
  have hd5_split : (deltaSeq γ ε₀ s) ^ (5 : ℝ) ≤
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) * (deltaSeq γ ε₀ s) ^ (4 : ℝ) := by
    have hsplit : (deltaSeq γ ε₀ s) ^ (5 : ℝ) =
        (deltaSeq γ ε₀ s) ^ (1 : ℝ) * (deltaSeq γ ε₀ s) ^ (4 : ℝ) := by
      rw [← Real.rpow_add hδ_pos]; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num))
      (Real.rpow_nonneg hδ_pos.le _)
  calc (A.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ) * (A.card : ℝ) ^ 2 *
        (4 * stripSupNorm R v + (A.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ^ (A.card - 1)
      = ((A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2) *
          (4 * stripSupNorm R v + (A.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ^ (A.card - 1) *
          (deltaSeq γ ε₀ s) ^ (5 : ℝ) := by ring
    _ ≤ (((2 : ℝ) ^ (s + 1)) ^ 2 * ((2 : ℝ) ^ (s + 1)) ^ 2) *
          (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
          ((deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) * (deltaSeq γ ε₀ s) ^ (4 : ℝ)) :=
        mul_le_mul (mul_le_mul (mul_le_mul hcard_r hcard_r (sq_nonneg _) (by positivity)) hbase_le
          (by positivity) (by positivity)) hd5_split (by positivity) (by positivity)
    _ = (((2 : ℝ) ^ (s + 1)) ^ 4 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) *
          (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6)) * (deltaSeq γ ε₀ s) ^ (4 : ℝ) := by ring
    _ ≤ 1 * (deltaSeq γ ε₀ s) ^ (4 : ℝ) :=
        mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hδ_pos.le _)
    _ = (deltaSeq γ ε₀ s) ^ (4 : ℝ) := one_mul _

/-- Analyticity, `0`-norm bound, and determinant lower bound for `templateSchurMat` on `U`. -/
lemma schur_model_analytic_and_det_lb {R κ₁ κ₂ γ ε₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ)
    (ε θ₀ : ℂ) {H : ScaleHierarchy d} {s : ℕ}
    (hPs_D : ScalePropD H R v ω φ ε (v θ₀) γ ε₀ s)
    (hAct_prev : |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1))
    {U : Set ℂ} (hU_strip : U ⊆ complexStrip R)
    (hU_cov : ∀ z ∈ U,
      min (torusComplexNorm (z + H.θ_seq s)) (torusComplexNorm (z - H.θ_seq s)) <
        (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 2)) :
    AnalyticOnNhd ℂ (fun z ↦ (templateSchurMat H v ω φ ε (v θ₀) s z).det) U ∧
    (∀ z ∈ U, matZeroNorm (templateSchurMat H v ω φ ε (v θ₀) s z) ≤ 4 * stripSupNorm R v) ∧
    (∀ z ∈ U, (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75) *
        torusComplexNorm (z - H.θ_seq s) * torusComplexNorm (z + H.θ_seq s) ≤
      ‖(templateSchurMat H v ω φ ε (v θ₀) s z).det‖) := by
  have hanal : AnalyticOnNhd ℂ (fun z ↦ (templateSchurMat H v ω φ ε (v θ₀) s z).det) U := by
    refine analyticOnNhd_schurComplement_det (fun i j ↦ analyticOnNhd_blockOpMat_entry _ hv ω
      (v θ₀) ε (liftHopping φ) hU_strip i j) fun z hz ↦ ?_
    rw [block11_blockOpMat_union]
    exact (hPs_D.schur_det hAct_prev z (hU_cov z hz)).1
  refine ⟨hanal, fun z hz ↦ ?_, fun z hz ↦ (hPs_D.schur_det hAct_prev z (hU_cov z hz)).2⟩
  obtain ⟨hlt1, hlt2⟩ := hPs_D.matZeroNorm_templateSchurMat_lt hAct_prev (hU_cov z hz)
  exact (hlt1.trans hlt2).le

/-- Inductive Step-1 spectral root selection and `ScalePropD`/`ScalePropF` verification in the
separated regime `(C1)_s` (`s ≥ 1`). -/
theorem step1_ind_caseC1 (hd : 1 ≤ d) {R κ₁ κ₂ τ γ α₁ W : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hτ : 0 < τ) (hγ : 0 < γ) (hα₁ : 0 < α₁)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W)
    (hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W)
    (hWα_sob : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W)
    {ε θ₀ : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2))
    {H : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀) {s : ℕ} (hs : 1 ≤ s)
    (hPrev : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε (v θ₀) τ γ ε₀ α₁ t)
    (hAct : |(H.θ_seq s).im| < deltaSeq γ ε₀ s) (hc1 : IsCaseC1At H ω τ γ ε₀ 0 s)
    {l_s : Fin d → ℤ} {B_next Bt_next A_next : Finset (Fin d → ℝ)}
    {P_next : ℝ → Set (Fin d → ℝ)} (hA_c1 : A_next = H.A_tpl s)
    (hABC : ∀ θ_n : ℂ, let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
      ScalePropA H' ω τ γ ε₀ (s + 1) ∧ ScalePropB H' ω γ ε₀ (s + 1) ∧
      ScalePropC H' ω γ ε₀ (s + 1))
    (hI : IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ W v) :
    ∃ θ_n : ℂ, let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
      ScalePropD H' R v ω φ ε (v θ₀) γ ε₀ (s + 1) ∧ ScalePropF H' ω γ ε₀ (s + 1) := by
  subst hA_c1
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, _, _⟩
  have heven : ∀ z ∈ complexStrip R, v (-z) = v z := fun _ hz ↦ hv.even hz
  have hI' := hI
  rcases hI with ⟨hδ0_lt, _, h4v, _, h2ρ1_strip, _, h32_half, _, hρ1_4ρ2, _, hρ1_sum, h2ρ2_sqrt, _,
    _, _, _, _, _, _, hsup_bd, hη1_le, _, h10_r1, hδ3_sixth, _, hcov1_bd, _, hdec_275, _,
    ⟨hgreen1_bd, _⟩, hpropF_bd⟩
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hδ0_lt.trans_le (min_le_left _ _)
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  let δ_s := deltaSeq γ ε₀ s; let δ_n := deltaSeq γ ε₀ (s + 1)
  have hδs_lt23 : δ_s < 10 * δ_s ^ ((2 : ℝ) / 3) := by
    have h1 := deltaSeq_lt_two_thirds_rpow (hδ_pos s) (hδ_lt1 s)
    linarith [Real.rpow_pos_of_pos (hδ_pos s) ((2 : ℝ) / 3)]
  have hPs := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  have hAct_prev : |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1) :=
    abs_im_prev_lt_of_abs_im_lt hd hγ hω hPs.propA hPs.propF hδs_lt23 hAct
  have hcap_s := hasResonantCapture_of_propAF hPs.propA hPs.propF (hδ_pos s)
  have h2_rat : 2 ≤ γ / deltaSeq γ ε₀ 0 := two_le_ratio_delta0_of_rpow_le hγ hε₀ (hdec_275 0)
  obtain ⟨_, hW_le1⟩ := eps_mul_W_bounds hε₀ hW0 hε (hδ_lt1 0) h4v.1
  let ρ₁ : ℝ := δ_s ^ ((18 : ℝ) / 19); let D₁ : Set ℂ := closedBall (H.θ_seq s) ρ₁
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (hδ_pos s) _
  let H0 := H.updateAt s 0 l_s B_next Bt_next (H.A_tpl s) P_next
  have hag0 := H.agreesUpTo_updateAt s 0 l_s B_next Bt_next (H.A_tpl s) P_next
  have hABC0 := hABC 0
  have hD1_diff (z : ℂ) (hz : z ∈ D₁) := ind_c1_schur_diff_le hd hv hτ hγ hα₁ hω hφ hW0
    hW0_sob hWα_sob hε₀ hε hθ₀ hH0 hs hPrev hAct hag0 hABC0.1 hABC0.2.2 hc1
    (H.updateAt_A_tpl_self s 0 l_s B_next Bt_next (H.A_tpl s) P_next) hI' hz
  have hD1_strip : D₁ ⊆ complexStrip R := fun z hz ↦ (hD1_diff z hz).1
  have hD1_cov : ∀ z ∈ D₁, min (torusComplexNorm (z + H.θ_seq s))
      (torusComplexNorm (z - H.θ_seq s)) < δ_s ^ ((1 : ℝ) / 2) := fun z hz ↦ by
    refine min_lt_of_right_lt ((torusComplexNorm_le_norm _).trans_lt ?_)
    have hzn : ‖z - H.θ_seq s‖ ≤ ρ₁ := by simpa [D₁, mem_closedBall, dist_eq_norm] using hz
    exact hzn.trans_lt (Real.rpow_lt_rpow_of_exponent_gt (hδ_pos s) (hδ_lt1 s) (by norm_num))
  obtain ⟨hf_anal, hM_bd, hdet_lb_s⟩ := schur_model_analytic_and_det_lb hv ω φ ε θ₀ hPs.propD
    hAct_prev hD1_strip hD1_cov
  obtain ⟨_, k_q, hk_qm⟩ := qPlus_qMinus_nonempty_of_abs_im_lt_deltaSeq hd hγ hω hcap_s (hδ_pos s)
    (hδ_lt1 s) hAct 0
  have hk_not_qtp : k_q ∉ QtildePlus H ω γ ε₀ 0 s := fun hqp ↦ by
    have hgt := dist_gt_QtildePlus_QMinus_of_isCaseC1At hd hγ hω hcap_s (hδ_pos s) (hδ_lt1 s) hc1
      hk_qm hqp
    rw [sub_self, norm_zero] at hgt
    have hNp : 0 < (scaleN τ γ ε₀ (s + 1) : ℝ) :=
      Nat.cast_pos.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ (s + 1))
    linarith [pow_pos hNp 3]
  have hk_plus_ge : δ_s ^ ((2 : ℝ) / 3) ≤
      torusComplexNorm (((0 + realDotOmega k_q ω : ℝ) : ℂ) + H.θ_seq s) := by
    by_contra hlt; push Not at hlt
    exact hk_not_qtp ⟨hk_qm.1, hlt⟩
  have hplus_lb (z : ℂ) (hz : z ∈ D₁) : (1 / 2) * δ_s ^ ((2 : ℝ) / 3) ≤
      torusComplexNorm (z + H.θ_seq s) := by
    have hzn : ‖z - H.θ_seq s‖ ≤ ρ₁ := by simpa [D₁, mem_closedBall, dist_eq_norm] using hz
    have hid : ((0 + realDotOmega k_q ω : ℝ) : ℂ) + H.θ_seq s =
        (z + H.θ_seq s) - (z - H.θ_seq s) +
          (((0 + realDotOmega k_q ω : ℝ) : ℂ) - H.θ_seq s) := by ring
    have htri1 := torusComplexNorm_add_le ((z + H.θ_seq s) - (z - H.θ_seq s))
      (((0 + realDotOmega k_q ω : ℝ) : ℂ) - H.θ_seq s)
    have htri2 := torusComplexNorm_sub_le (z + H.θ_seq s) (z - H.θ_seq s)
    rw [← hid] at htri1
    linarith [hk_qm.2, torusComplexNorm_le_norm (z - H.θ_seq s), hρ1_sum s]
  have hρ1_le_half : ρ₁ ≤ 1 / 2 := by
    have h1 := hρ1_4ρ2 s; have h2 := h32_half s; have := hδ_pos s
    have hlt : δ_s ^ ((18 : ℝ) / 19) < δ_s ^ ((5 : ℝ) / 8) :=
      Real.rpow_lt_rpow_of_exponent_gt (hδ_pos s) (hδ_lt1 s) (by norm_num)
    dsimp only [ρ₁]; linarith
  let f₁ : ℂ → ℂ := fun z ↦ (templateSchurMat H v ω φ ε (v θ₀) s z).det
  have hf1_lb_sharp (z : ℂ) (hz : z ∈ D₁) :
      (δ_s ^ ((2 : ℝ) / 75) * torusComplexNorm (z + H.θ_seq s)) * ‖z - H.θ_seq s‖ ≤ ‖f₁ z‖ := by
    have hzn : ‖z - H.θ_seq s‖ ≤ ρ₁ := by simpa [D₁, mem_closedBall, dist_eq_norm] using hz
    have hre := (Complex.abs_re_le_norm _).trans (hzn.trans hρ1_le_half)
    have ht := hdet_lb_s z hz
    rw [torusComplexNorm_eq_norm_of_abs_re_le_half hre] at ht
    exact (le_of_eq (by ring)).trans ht
  have hf1_lb_unif (z : ℂ) (hz : z ∈ D₁) :
      ((1 / 2) * δ_s ^ ((52 : ℝ) / 75)) * ‖z - H.θ_seq s‖ ≤ ‖f₁ z‖ := by
    have h52 : δ_s ^ ((2 : ℝ) / 75) * ((1 / 2) * δ_s ^ ((2 : ℝ) / 3)) =
        (1 / 2) * δ_s ^ ((52 : ℝ) / 75) := by
      rw [mul_left_comm, ← Real.rpow_add (hδ_pos s)]; congr 2; norm_num
    have hmul : (δ_s ^ ((2 : ℝ) / 75) * (((1 : ℝ) / 2) * δ_s ^ ((2 : ℝ) / 3))) *
        ‖z - H.θ_seq s‖ ≤
        (δ_s ^ ((2 : ℝ) / 75) * torusComplexNorm (z + H.θ_seq s)) * ‖z - H.θ_seq s‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hplus_lb z hz) (Real.rpow_nonneg (hδ_pos s).le _))
        (norm_nonneg (z - H.θ_seq s))
    rw [h52] at hmul
    exact hmul.trans (hf1_lb_sharp z hz)
  obtain ⟨g, hg_anal, hfg, hg_unif⟩ := analyticOnNhd_eq_sub_mul_of_norm_ge hρ₁_pos hf_anal
    (hPs.propD.det_zero hAct_prev) hf1_lb_unif
  have hg_sharp := norm_factor_ge_of_sub_mul_ge hρ₁_pos hg_anal hfg hf1_lb_sharp
  let S_big : ℂ → Matrix (H.A_tpl s) (H.A_tpl s) ℂ := fun z ↦
    schurComplement (blockOpMat ((Bt_next \ H.A_tpl s) ∪ H.A_tpl s) v ω (v θ₀) ε
      (liftHopping φ) z)
  let S_prev : ℂ → Matrix (H.A_tpl s) (H.A_tpl s) ℂ := templateSchurMat H v ω φ ε (v θ₀) s
  have hBt_0 := H.updateAt_Btilde_tpl_self s 0 l_s B_next Bt_next (H.A_tpl s) P_next
  have hA_0 := H.updateAt_A_tpl_self s 0 l_s B_next Bt_next (H.A_tpl s) P_next
  have hSbig_anal : AnalyticOnNhd ℂ (fun z ↦ (S_big z).det) D₁ :=
    analyticOnNhd_schurComplement_det (fun i j ↦ analyticOnNhd_blockOpMat_entry _ hv ω (v θ₀) ε
      (liftHopping φ) hD1_strip i j) fun z hz ↦ by
      rw [block11_blockOpMat_union]
      have hd := (hD1_diff z hz).2.1
      rwa [hBt_0, hA_0] at hd
  have hg_ne (z : ℂ) (hz : z ∈ D₁) : g z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hδ_pos s) _)) (hg_unif z hz))
  let r₁ : ℂ → ℂ := fun z ↦ ((S_big z).det - f₁ z) / g z
  have hr1_anal : AnalyticOnNhd ℂ r₁ D₁ :=
    AnalyticOnNhd.div (fun z hz ↦ (hSbig_anal z hz).sub (hf_anal z hz)) hg_anal hg_ne
  have hr1_bd (z : ℂ) (hz : z ∈ D₁) : ‖r₁ z‖ ≤ δ_s ^ (3 : ℝ) := by
    have hdiff_z := (hD1_diff z hz).2.2.2.2
    rw [hBt_0, hA_0] at hdiff_z
    have hdet_d := det_pert_lt_delta_four hγ hε₀ (hδ_lt1 s) (hA_0 ▸ hABC0.2.2.card_le)
      (hsup_bd s) (hM_bd z hz) hdiff_z
    have hdet_4 : ‖(S_big z).det - f₁ z‖ ≤ 4 * δ_s ^ (4 : ℝ) :=
      hdet_d.trans (by linarith [Real.rpow_nonneg (hδ_pos s).le (4 : ℝ)])
    rw [show ‖r₁ z‖ = ‖(S_big z).det - f₁ z‖ / ‖g z‖ from norm_div _ _]
    have hdn_pos : 0 < (1 / 2 : ℝ) * δ_s ^ ((52 : ℝ) / 75) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (hδ_pos s) _)
    have hdiv : ‖(S_big z).det - f₁ z‖ / ‖g z‖ ≤
        4 * δ_s ^ (4 : ℝ) / ((1 / 2 : ℝ) * δ_s ^ ((52 : ℝ) / 75)) :=
      div_le_div₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg (hδ_pos s).le _))
        hdet_4 hdn_pos (hg_unif z hz)
    exact hdiv.trans (hη1_le s)
  have h4η_lt : 4 * δ_s ^ (3 : ℝ) < ρ₁ := by
    have := h10_r1 s; have := hδ_pos s; linarith [Real.rpow_pos_of_pos (hδ_pos s) (3 : ℝ)]
  obtain ⟨θ_n, hθn_ball, hθn_zero, _, hθn_close, hrouche_cmp⟩ :=
    rouche_linear_perturbation hρ₁_pos h4η_lt hr1_anal hr1_bd
  have hS_det_eq (z : ℂ) (hz : z ∈ D₁) : (S_big z).det = ((z - H.θ_seq s) + r₁ z) * g z := by
    dsimp only [r₁]; rw [add_mul, div_mul_cancel₀ _ (hg_ne z hz), ← hfg z]; ring
  have hS_zero_θn : (S_big θ_n).det = 0 := by
    rw [hS_det_eq θ_n (ball_subset_closedBall hθn_ball), hθn_zero, zero_mul]
  have hθn_im_abs : |θ_n.im| < δ_s + δ_s ^ (3 : ℝ) := by
    have him := (Complex.abs_im_le_norm (θ_n - H.θ_seq s)).trans hθn_close
    have hsub := abs_sub_abs_le_abs_sub θ_n.im (H.θ_seq s).im
    rw [← Complex.sub_im] at hsub; linarith
  have hθn_strip : θ_n ∈ complexStrip (R / 2) := by
    rw [mem_complexStrip]; have h1 := hρ1_sum s; have h2 := h2ρ1_strip s
    have hδ3_le : δ_s ^ (3 : ℝ) ≤ δ_s ^ ((18 : ℝ) / 19) :=
      Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num)
    have hδs_le_18 : δ_s ≤ δ_s ^ ((18 : ℝ) / 19) :=
      (Real.rpow_one δ_s).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num))
    dsimp only [δ_s] at *; linarith [h1, h2]
  have hθn_im_half : |θ_n.im| ≤ 1 / 2 := by
    have h1 := h32_half s; have h2 := hρ1_4ρ2 s
    have hδ3_le : δ_s ^ (3 : ℝ) ≤ δ_s ^ ((18 : ℝ) / 19) :=
      Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num)
    have hlt58 : δ_s ^ ((18 : ℝ) / 19) < δ_s ^ ((5 : ℝ) / 8) :=
      Real.rpow_lt_rpow_of_exponent_gt (hδ_pos s) (hδ_lt1 s) (by norm_num)
    have hlt1 : δ_s < δ_s ^ ((5 : ℝ) / 8) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (hδ_pos s) (hδ_lt1 s)
        (by norm_num : (5 : ℝ) / 8 < 1)
    dsimp only [δ_s] at *; linarith
  have hS_det_D1 (w : ℂ) (hw : w ∈ D₁) :
      ((9 / 16 : ℝ) * δ_s ^ ((2 : ℝ) / 75)) * torusComplexNorm (w - θ_n) *
        torusComplexNorm (w + θ_n) ≤ ‖(S_big w).det‖ := by
    have herr : 2 * δ_s ^ (3 : ℝ) / (ρ₁ - δ_s ^ (3 : ℝ)) ≤ 1 / 4 := by
      have h10 := h10_r1 s; rw [div_le_iff₀ (by linarith [h4η_lt])]; linarith
    have h1 : (3 / 4 : ℝ) * torusComplexNorm (w - θ_n) ≤ ‖(w - H.θ_seq s) + r₁ w‖ :=
      (mul_le_mul_of_nonneg_left (torusComplexNorm_le_norm _) (by norm_num)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hrouche_cmp w hw).1)
    have htri : torusComplexNorm (w + θ_n) ≤ torusComplexNorm (w + H.θ_seq s) + δ_s ^ (3 : ℝ) := by
      rw [show w + θ_n = (w + H.θ_seq s) + (θ_n - H.θ_seq s) by ring]
      exact (torusComplexNorm_add_le _ _).trans
        (add_le_add le_rfl ((torusComplexNorm_le_norm _).trans hθn_close))
    have htw : (3 / 4 : ℝ) * torusComplexNorm (w + θ_n) ≤ torusComplexNorm (w + H.θ_seq s) := by
      linarith [hplus_lb w hw, hδ3_sixth s]
    have h2 : ((3 / 4 : ℝ) * δ_s ^ ((2 : ℝ) / 75)) * torusComplexNorm (w + θ_n) ≤ ‖g w‖ :=
      ((mul_le_mul_of_nonneg_left htw (Real.rpow_nonneg (hδ_pos s).le _)).trans_eq' (by ring)).trans
        (hg_sharp w hw)
    rw [hS_det_eq w hw, norm_mul]
    have hpos34 : 0 ≤ (3 / 4 : ℝ) * δ_s ^ ((2 : ℝ) / 75) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (hδ_pos s).le _)
    exact (mul_le_mul h1 h2 (mul_nonneg hpos34 (torusComplexNorm_nonneg _))
      (norm_nonneg _)).trans_eq' (by ring)
  have hM_sup : supDiagZeroNorm D₁ S_prev <
      2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l := by
    obtain ⟨dB, _, hsum_lt, _, hdom⟩ := hPs.propD.schur_dom hAct_prev
    have hle : supDiagZeroNorm D₁ S_prev ≤ ∑ u ∈ diffFinset (H.A_tpl s) (H.A_tpl s), dB u := by
      rw [supDiagZeroNorm_def]
      refine Finset.sum_le_sum fun u _ ↦ csSup_le
        ⟨(rectMatDiagSup (S_prev (H.θ_seq s)) u : ℝ),
          ⟨H.θ_seq s, mem_closedBall_self hρ₁_pos.le, rfl⟩⟩
        fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ hdom w (hD1_cov w hw) u
    exact hle.trans_lt hsum_lt
  have hBt_0 := H.updateAt_Btilde_tpl_self s 0 l_s B_next Bt_next (H.A_tpl s) P_next
  have hA_0 := H.updateAt_A_tpl_self s 0 l_s B_next Bt_next (H.A_tpl s) P_next
  have hdom_U := ind_dom_from_prev (S_big := S_big) (S_model := S_prev)
    (hA_0 ▸ hABC0.2.2.card_le)
    hγ hε₀ h2_rat (by linarith [h4v.2])
    (ind_card_sq_delta5_lt (stripSupNorm_pos hv).le hγ hε₀ (hδ_lt1 s) (hsup_bd s))
    hM_bd hM_sup fun w hw u ↦ by
      have hd := (hD1_diff w hw).2.2.2.1 u
      rw [hBt_0, hA_0] at hd
      exact hd
  refine ⟨θ_n, step1_apply_update_at hABC fun H'' hθ' hBt' hA' hl' hag'' hABC'' ↦ ?_⟩
  have hb (θ : ℝ) := blocks_and_q_eq_of_agreesUpTo le_rfl hag'' ω γ ε₀ θ
  have hc1'' : IsCaseC1At H'' ω τ γ ε₀ 0 s := by
    rw [isCaseC1At_def, ← (hb 0).2.2.2.2.2.1, ← (hb 0).2.2.2.2.2.2.2.2.2]; exact hc1
  have hl_s_eq : l_s = 0 := by
    have h := (hABC''.1.caseC1 (by rwa [Nat.add_sub_cancel])).1
    rwa [Nat.add_sub_cancel, hl'] at h
  have hP_eq (θ : ℝ) : H''.P_set θ (s + 1) = QSet H ω γ ε₀ θ s := by
    have h := (hABC''.1.caseC1 (by rwa [Nat.add_sub_cancel])).2.1 θ
    rwa [Nat.add_sub_cancel, ← (hb θ).2.2.2.2.2.2.2.1] at h
  have hY_symm : ∀ x, x ∈ Bt_next \ H.A_tpl s ↔ -x ∈ Bt_next \ H.A_tpl s := fun x ↦ by
    have h1 := hABC''.1.Btilde_symm x; have h2 := hABC''.2.2.A_symm x
    rw [hBt'] at h1; rw [hA'] at h2; simp [h1, h2]
  have hA_symm : ∀ x, x ∈ H.A_tpl s ↔ -x ∈ H.A_tpl s := fun x ↦ by
    have h := hABC''.2.2.A_symm x; rwa [hA'] at h
  have hcov_θs {z : ℂ} (hz : min (torusComplexNorm (z + θ_n)) (torusComplexNorm (z - θ_n)) <
      δ_n ^ ((1 : ℝ) / 2)) :
      min (torusComplexNorm (z + H.θ_seq s)) (torusComplexNorm (z - H.θ_seq s)) < ρ₁ := by
    have h1 := hcov1_bd s
    rcases min_lt_iff.mp hz with hpl | hmn
    · refine min_lt_of_left_lt ?_
      rw [show z + H.θ_seq s = (z + θ_n) - (θ_n - H.θ_seq s) by ring]
      linarith [torusComplexNorm_sub_le (z + θ_n) (θ_n - H.θ_seq s),
        (torusComplexNorm_le_norm (θ_n - H.θ_seq s)).trans hθn_close]
    · refine min_lt_of_right_lt ?_
      rw [show z - H.θ_seq s = (z - θ_n) + (θ_n - H.θ_seq s) by ring]
      linarith [torusComplexNorm_add_le (z - θ_n) (θ_n - H.θ_seq s),
        (torusComplexNorm_le_norm (θ_n - H.θ_seq s)).trans hθn_close]
  have hmdet_ge : δ_n ^ ((2 : ℝ) / 75) ≤ (9 / 16 : ℝ) * δ_s ^ ((2 : ℝ) / 75) := by
    have := hdec_275 s; have := (hδ_pos s).le
    linarith [Real.rpow_nonneg (hδ_pos s).le ((2 : ℝ) / 75)]
  have hgr_bd : 4 * (1 + cY1 γ τ * δ_s ^ (-(9 : ℝ) / 10)) ^ 2 *
      (1 + ((2 ^ (s + 1) : ℕ) : ℝ) ^ 2 * (4 * stripSupNorm R v + 1) ^ (2 ^ (s + 1)) /
        ((9 / 16 : ℝ) * δ_s ^ ((2 : ℝ) / 75))) ≤ δ_n ^ (-(1 : ℝ) / 15) := by
    refine le_trans ?_ (hgreen1_bd s)
    have hcY1_nn : 0 ≤ cY1 γ τ := by
      rw [cY1_def]; exact mul_nonneg zero_le_two (zero_le_one.trans (le_max_left _ _))
    have hden : (1 / 8 : ℝ) * δ_s ^ ((2 : ℝ) / 75) ≤ (9 / 16 : ℝ) * δ_s ^ ((2 : ℝ) / 75) := by
      linarith [Real.rpow_nonneg (hδ_pos s).le ((2 : ℝ) / 75)]
    have hnum_le : (4 * stripSupNorm R v + 1) ^ (2 ^ (s + 1)) ≤
        (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) :=
      pow_le_pow_left₀ (by linarith [stripSupNorm_pos hv]) (by linarith) _
    have hnum_nn : 0 ≤ (4 * stripSupNorm R v + 1) ^ (2 ^ (s + 1)) :=
      pow_nonneg (by linarith [stripSupNorm_pos hv]) _
    have hden_pos : 0 < (1 / 8 : ℝ) * δ_s ^ ((2 : ℝ) / 75) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (hδ_pos s) _)
    have hfrac : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * stripSupNorm R v + 1) ^ (2 ^ (s + 1)) /
        ((9 / 16 : ℝ) * δ_s ^ ((2 : ℝ) / 75)) ≤
        ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
          ((1 / 8 : ℝ) * δ_s ^ ((2 : ℝ) / 75)) :=
      div_le_div₀
        (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [stripSupNorm_pos hv]) _))
        (mul_le_mul_of_nonneg_left hnum_le (sq_nonneg _)) hden_pos hden
    have hc_eq : ((2 ^ (s + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (s + 1) := by push_cast; rfl
    rw [hc_eq]
    have hfac1 : 0 ≤ 4 * (1 + cY1 γ τ * δ_s ^ (-(9 : ℝ) / 10)) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) hfac1
  have hcY1_nn : 0 ≤ cY1 γ τ := by
    rw [cY1_def]; exact mul_nonneg zero_le_two (zero_le_one.trans (le_max_left _ _))
  refine ⟨scalePropD_of_ball_ext_succ (m_det := (9 / 16 : ℝ) * δ_s ^ ((2 : ℝ) / 75)) hv hφ hW0.le
    hW_le1 hW0_sob (mul_nonneg hcY1_nn (Real.rpow_nonneg (hδ_pos s).le _))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hδ_pos s) _))
    (hθ' ▸ hθn_strip) (hθ' ▸ hθn_im_half) hBt' hA' hABC''.1.P_sub hABC''.1.Btilde_sub
    (hABC''.2.2.A_sub_B.trans hABC''.1.B_sub_Btilde)
    (hA' ▸ hABC''.2.2.card_le) (fun w hw ↦ by
      have hd := hD1_diff w hw
      rw [hBt_0, hA_0] at hd
      exact ⟨hd.2.1, hd.2.2.1⟩)
    hdom_U (fun w hw ↦ hθ' ▸ hS_det_D1 w hw) (hθ' ▸ hS_zero_θn)
    (fun z hz ↦ hθ' ▸ extend_from_ball_even_periodic hY_symm hA_symm hper heven ω (v θ₀) ε
      (liftHopping φ) hD1_strip (hcov_θs (hθ' ▸ hz)))
    (fun θ k hk ↦ ?_) hmdet_ge hgr_bd, ?_⟩
  · have hδ_lt_ρ : δ_s < ρ₁ := (Real.rpow_one _).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_gt (hδ_pos s) (hδ_lt1 s) (by norm_num : (18 : ℝ) / 19 < 1))
    rcases (hP_eq θ ▸ hk : k ∈ QSet H ω γ ε₀ θ s) with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;>
      refine hθ' ▸ extend_from_ball_even_periodic hY_symm hA_symm hper heven ω (v θ₀) ε
        (liftHopping φ) hD1_strip ?_ <;>
      [exact min_lt_of_left_lt (hlt.trans hδ_lt_ρ);
       exact min_lt_of_right_lt (hlt.trans hδ_lt_ρ)]
  · rw [scalePropF_def]; intro θ k hk hmin
    have hcum : cumShift H''.l_seq (s + 1) = cumShift H.l_seq s := by
      rw [cumShift_succ, hl', hl_s_eq, add_zero, cumShift_eq_of_agreesUpTo le_rfl hag'']
    rw [hcum] at hk; rw [hθ'] at hmin; rw [hP_eq θ]
    have hcl : torusComplexNorm (θ_n - H.θ_seq s) ≤ δ_s ^ ((3 : ℝ) / 2) := by
      refine (torusComplexNorm_le_norm _).trans (hθn_close.trans ?_)
      exact Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num)
    have hPF := hpropF_bd s
    rcases min_lt_iff.mp hmin with hpl | hmn
    · have hlt_δ : torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s) < δ_s :=
        propF_shift_lt (by rwa [torusComplexNorm_neg]) hpl hPF (by ring)
      exact Or.inl ⟨hPs.propF θ k hk (min_lt_of_left_lt (hlt_δ.trans hδs_lt23)), hlt_δ⟩
    · have hlt_δ : torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) < δ_s :=
        propF_shift_lt hcl hmn hPF (by ring)
      exact Or.inr ⟨hPs.propF θ k hk (min_lt_of_right_lt (hlt_δ.trans hδs_lt23)), hlt_δ⟩

end Step1IndC1Section

end Papers.arxiv_2408_01913
