module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.BackwardRiccatiPerturb

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Backward LQ Riccati Equations: Converse Terminal Perturbation and Inversion

Converse terminal-perturbation and forward-inversion theorems (`\label{th: sufficient}`,
`lines 1268–1323`) for the coupled backward LQ Riccati equations `\eqref{eq.RE1}` and
`\eqref{eq.RE2}` of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of
mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`), under standard Lean
axioms.

## Main declarations

- **Converse terminal perturbation and inversion (`\label{th: sufficient}`, `lines 1268–1323`)**:
  `Papers.arxiv_2412_20650.exists_perturbedBackward_and_forwardRiccatiSol`,
  `Papers.arxiv_2412_20650.exists_forwardRiccatiSol_of_isBackwardRiccatiSol`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 4 (`\label{th: sufficient}`, `lines 1268–1323`): small-perturbation solvability,
    Lyapunov defect comparison, uniform coercivity, and inversion to the forward Riccati family.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology MatrixOrder

/-! ### Converse Terminal Perturbation and Inversion -/

section ConversePerturbationInversion

private lemma posDef_backward1_perturb {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} {δ ε M_R M_I : ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hR22 : IsUniformlyPosDefOn T w.R22)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hδ_pos : 0 < δ)
    (hΔ_ac : AbsolutelyContinuousOnInterval Δ 0 T)
    (hΔ_sym : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm) (hΔ_T : Δ T = δ • 1)
    (hΔ_stay : ∀ t ∈ Icc (0 : ℝ) T, ‖Δ t‖ ≤ ε)
    (hsol1_lam : IsPerturbedBackwardRiccati1Sol T c w (δ • 1) (fun t ↦ Υ t + Δ t))
    (hB_bound1 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ‖w.R11 s * (1 + (Υ s + Δ s) * w.R11 s)⁻¹‖ ≤
        M_R * (2 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * M_I))
    (hε_quad : (n : ℝ) * (M_R * (2 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * M_I)) * ε ≤ 1 / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, (Δ t).PosDef := by
  let Υ_lam (t : ℝ) := Υ t + Δ t
  let S_pos : Set ℝ := {t ∈ Icc (0 : ℝ) T | ∀ s ∈ Icc t T, (Δ s).PosDef}
  have hS_bdd : BddBelow S_pos := ⟨0, fun _ h ↦ h.1.1⟩
  have hT_mem : (T : ℝ) ∈ S_pos := ⟨⟨T.coe_nonneg, le_rfl⟩, fun s hs ↦ by
    have : s = T := le_antisymm hs.2 hs.1
    rw [this, hΔ_T]; exact Matrix.PosDef.one.smul hδ_pos⟩
  let t₀ : ℝ := sInf S_pos
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) T :=
    ⟨le_csInf ⟨T, hT_mem⟩ fun _ ht ↦ ht.1.1, csInf_le hS_bdd hT_mem⟩
  have hΔ_psd_on : ∀ s ∈ Icc t₀ T, (Δ s).PosSemidef := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hlt
    · refine (posSemidef_iff_isSymm_and_inner_nonneg _).mpr ⟨hΔ_sym t₀ ht₀_mem, fun x ↦ ?_⟩
      by_contra hlt0; push Not at hlt0
      have hcont_q :
          ContinuousWithinAt (fun r ↦ ⟪matVecMul (Δ r) x, x⟫_ℝ) (Icc (0 : ℝ) T) t₀ :=
        ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
          continuous_const).continuousAt.comp_continuousWithinAt
          ((uIcc_of_le T.coe_nonneg ▸ hΔ_ac.continuousOn) t₀ ht₀_mem)
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.mp hcont_q
        (-⟪matVecMul (Δ t₀) x, x⟫_ℝ) (by linarith)
      obtain ⟨r, hrS, hrt⟩ := Real.lt_sInf_add_pos ⟨T, hT_mem⟩ hδ₀
      have hr_mem : r ∈ Icc (0 : ℝ) T := hrS.1
      have hdist : dist r t₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hrS))]
        linarith
      have hlt1 := hball hr_mem hdist
      rw [Real.dist_eq] at hlt1
      have hpos_r :=
        posSemidef_inner_matVecMul_nonneg (hrS.2 r ⟨le_rfl, hr_mem.2⟩).posSemidef x
      linarith [(abs_lt.mp hlt1).2]
    · obtain ⟨r, hrS, hrt⟩ := Real.lt_sInf_add_pos ⟨T, hT_mem⟩ (sub_pos.mpr hlt)
      exact (hrS.2 s ⟨by linarith, hs.2⟩).posSemidef
  let K₁ (s : ℝ) := (1 + Υ_lam s * w.R11 s)⁻¹ * Υ_lam s
  let K₂ (s : ℝ) := (1 + Υ s * w.R11 s)⁻¹ * Υ s
  let M₁ (s : ℝ) := (c.C s)ᵀ + (w.S1 s)ᵀ * Υ_lam s
  let M₂ (s : ℝ) := (c.C s)ᵀ + (w.S1 s)ᵀ * Υ s
  let N₁ (s : ℝ) := (c.B s)ᵀ + (w.S2 s)ᵀ * Υ_lam s
  let N₂ (s : ℝ) := (c.B s)ᵀ + (w.S2 s)ᵀ * Υ s
  let F₁ (s : ℝ) := c.A s - ((1 / 2 : ℝ) • (M₁ s + M₂ s))ᵀ * K₁ s * (w.S1 s)ᵀ -
    ((1 / 2 : ℝ) • (N₁ s + N₂ s))ᵀ * (w.R22 s)⁻¹ * (w.S2 s)ᵀ
  let Q₁ (s : ℝ) := (M₂ s)ᵀ * (K₁ s - K₂ s) * M₂ s
  have hm_Υ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
  have hm_Υl := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1_lam.1.continuousOn)
  have hm_K₁ : MemDetLinfty T K₁ := hsol1_lam.2.2.2.2.1.mul hm_Υl
  have hm_K₂ : MemDetLinfty T K₂ := hsol1.2.2.2.2.1.mul hm_Υ
  have hm_M₁ : MemDetLinfty T M₁ :=
    hc.2.2.2.2.1.transpose.add (hw.memDetLinfty_S1.transpose.mul hm_Υl)
  have hm_M₂ : MemDetLinfty T M₂ :=
    hc.2.2.2.2.1.transpose.add (hw.memDetLinfty_S1.transpose.mul hm_Υ)
  have hm_N₁ : MemDetLinfty T N₁ :=
    hc.2.2.1.transpose.add (hw.memDetLinfty_S2.transpose.mul hm_Υl)
  have hm_N₂ : MemDetLinfty T N₂ :=
    hc.2.2.1.transpose.add (hw.memDetLinfty_S2.transpose.mul hm_Υ)
  have hm_F₁ : MemDetLinfty T F₁ :=
    (hc.1.sub ((((hm_M₁.add hm_M₂).smul (1 / 2 : ℝ)).transpose.mul hm_K₁).mul
      hw.memDetLinfty_S1.transpose)).sub
    ((((hm_N₁.add hm_N₂).smul (1 / 2 : ℝ)).transpose.mul
      (hR22.memDetLinfty_inv hw.memDetLinfty_R22)).mul hw.memDetLinfty_S2.transpose)
  have hm_Q₁ : MemDetLinfty T Q₁ := (hm_M₂.transpose.mul (hm_K₁.sub hm_K₂)).mul hm_M₂
  have hsub_t0 : Icc t₀ (T : ℝ) ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left ht₀_mem.1
  have hQ₁_psd : ∀ᵐ s ∂volume.restrict (Icc t₀ T), (Q₁ s).PosSemidef := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hw.ae_isSymm_R11,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hsol1.2.2.2.1,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hsol1_lam.2.2.2.1,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hB_bound1] with s hs h11 hu0 hul hBb
    have hcong := inv_one_add_mul_mul_sub_congruence (hsol1_lam.2.1 s (hsub_t0 hs))
      (hsol1.2.1 s (hsub_t0 hs)) h11 hul hu0
    have hdiff : Υ_lam s - Υ s = Δ s := add_sub_cancel_left _ _
    have hmid_psd : (Δ s - Δ s * (w.R11 s * (1 + Υ_lam s * w.R11 s)⁻¹) * Δ s).PosSemidef :=
      (posSemidef_and_posDef_sub_self_mul_mul_self (hΔ_psd_on s hs) hcong.2.1 (by
        have hbn : ‖w.R11 s * (1 + Υ_lam s * w.R11 s)⁻¹‖ ≤
            M_R * (2 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * M_I) := hBb
        calc (n : ℝ) * ‖w.R11 s * (1 + Υ_lam s * w.R11 s)⁻¹‖ * ‖Δ s‖
            ≤ (n : ℝ) * (M_R * (2 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * M_I)) * ε :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg n))
                (hΔ_stay s (hsub_t0 hs)) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg n) ((norm_nonneg _).trans hbn))
          _ ≤ 1 / 2 := hε_quad)).1
    have hK_psd : (K₁ s - K₂ s).PosSemidef := by
      dsimp [K₁, K₂]; rw [hcong.1, hdiff]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hmid_psd.conjTranspose_mul_mul_same (1 + w.R11 s * Υ s)⁻¹
    simpa [Q₁, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK_psd.conjTranspose_mul_mul_same (M₂ s)
  have hΔ_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      HasDerivAt Δ (Δ s * (F₁ s)ᵀ + F₁ s * Δ s - Q₁ s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hsol1_lam.2.2.2.2.2,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hsol1.2.2.2.2.2,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hw.ae_isSymm_R11,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hw.ae_isSymm_R22] with s hs hd1 hd0 h11 h22
    have hsub_d : HasDerivAt Δ (backwardRiccati1RHS c w s (Υ_lam s) -
        backwardRiccati1RHS c w s (Υ s)) s := by
      rw [show Δ = (fun t ↦ Υ t + Δ t) - Υ from funext fun _ ↦ (add_sub_cancel_left _ _).symm]
      exact hd1.sub hd0
    have hexp := backwardRiccati2RHS_sub_expand c.singlePop w.singlePop s (Υ₂ := Υ s)
      (hsol1_lam.2.1 s (hsub_t0 hs)) (hsol1_lam.2.1 s (hsub_t0 hs)) (hsol1.2.1 s (hsub_t0 hs))
      (by simpa using h11) (by simpa using h22)
    simp only [← backwardRiccati1RHS_eq_singlePop, MeanFieldCoeffs.singlePop_ATilde,
      MeanFieldCoeffs.singlePop_BTilde, MeanFieldCoeffs.singlePop_CTilde,
      MeanFieldWeights.singlePop_R11Tilde, MeanFieldWeights.singlePop_R22Tilde,
      MeanFieldWeights.singlePop_S1Tilde, MeanFieldWeights.singlePop_S2Tilde] at hexp
    rwa [hexp, add_sub_cancel_left (Υ s) (Δ s)] at hsub_d
  have hpd_on : ∀ t ∈ Icc t₀ T, (Δ t).PosDef :=
    posDef_of_backward_lyapunov_defect ht₀_mem hδ_pos hΔ_ac hΔ_sym hΔ_T hm_F₁ hm_Q₁ hQ₁_psd
      hΔ_deriv
  have ht₀_eq : t₀ = 0 := by
    by_contra hne
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hne)
    obtain ⟨η, hη, hopen⟩ := posDef_of_open_nhds_symm (hpd_on t₀ ⟨le_rfl, ht₀_mem.2⟩)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.mp
      ((uIcc_of_le T.coe_nonneg ▸ hΔ_ac.continuousOn) t₀ ht₀_mem) η hη
    let t₁ : ℝ := max 0 (t₀ - δ₁ / 2)
    have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
    have ht₁_mem : t₁ ∈ S_pos := ⟨⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.2⟩, fun s hs ↦ by
      by_cases hst : t₀ ≤ s
      · exact hpd_on s ⟨hst, hs.2⟩
      · push Not at hst
        have hdist : dist s t₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
          have : t₀ - δ₁ / 2 ≤ s := (le_max_right _ _).trans hs.1
          linarith
        exact hopen (Δ s) (hΔ_sym s ⟨(le_max_left _ _).trans hs.1, hs.2⟩)
          (by simpa [dist_eq_norm] using hball ⟨(le_max_left _ _).trans hs.1, hs.2⟩ hdist)⟩
    exact absurd (csInf_le hS_bdd ht₁_mem) (not_le.mpr ht₁_lt)
  intro t ht; exact hpd_on t ⟨ht₀_eq ▸ ht.1, ht.2⟩

private lemma isUniformlyPosDefOn_add_inv_of_resolvent_posDef {n : ℕ} {T : ℝ≥0}
    {Υ_lam R : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hΥ_ac : AbsolutelyContinuousOnInterval Υ_lam 0 T)
    (hΥ_pd : ∀ t ∈ Icc (0 : ℝ) T, (Υ_lam t).PosDef)
    (hinv_mem : MemDetLinfty T (fun t ↦ (1 + Υ_lam t * R t)⁻¹))
    (hK_pd : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ((1 + Υ_lam s * R s)⁻¹ * Υ_lam s).PosDef) :
    IsUniformlyPosDefOn T (fun t ↦ R t + (Υ_lam t)⁻¹) := by
  have hm_Υl := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hΥ_ac.continuousOn)
  obtain ⟨C, hC0, hC⟩ := (hinv_mem.mul hm_Υl).exists_ae_norm_le
  refine isUniformlyPosDefOn_of_ae_posDef_and_inv_norm_le hC0 ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hK_pd] with s hs hKlam_pd
    let _ : Invertible (Υ_lam s) := Matrix.invertibleOfIsUnitDet _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hΥ_pd s hs).isUnit)
    have hinv_eq : (R s + (Υ_lam s)⁻¹)⁻¹ = (1 + Υ_lam s * R s)⁻¹ * Υ_lam s := by
      have h1 := inv_one_add_inv_mul_mul_inv (PiMat := (Υ_lam s)⁻¹) (R := R s)
        (hΥ_pd s hs).inv.isUnit
      rw [Matrix.inv_inv_of_invertible, add_comm (Υ_lam s)⁻¹] at h1
      exact h1.symm
    have hu_sum : IsUnit (R s + (Υ_lam s)⁻¹) :=
      Matrix.isUnit_nonsing_inv_iff.mp (hinv_eq ▸ hKlam_pd.isUnit)
    let _ : Invertible (R s + (Υ_lam s)⁻¹) :=
      Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_sum)
    have hKinv := hKlam_pd.inv
    rwa [← hinv_eq, Matrix.inv_inv_of_invertible] at hKinv
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hC] with s hs hCs
    let _ : Invertible (Υ_lam s) := Matrix.invertibleOfIsUnitDet _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hΥ_pd s hs).isUnit)
    have h1 := inv_one_add_inv_mul_mul_inv (PiMat := (Υ_lam s)⁻¹) (R := R s)
      (hΥ_pd s hs).inv.isUnit
    rw [Matrix.inv_inv_of_invertible, add_comm (Υ_lam s)⁻¹] at h1
    rwa [← h1]

private lemma ae_hasDerivAt_inv_of_backwardRiccati2RHS {n m : ℕ} {T : ℝ≥0}
    (c' : MeanFieldCoeffs n m) (w' : MeanFieldWeights n m)
    {Υ_lam X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsm' : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), w'.QTilde s = 0 ∧ w'.R12Tilde s = 0)
    (hR22' : IsUniformlyPosDefOn T w'.R22Tilde)
    (hTop' : IsUniformlyPosDefOn T (fun t ↦ w'.R11Tilde t + (Υ_lam t)⁻¹))
    (hΥ_pd : ∀ t ∈ Icc (0 : ℝ) T, (Υ_lam t).PosDef)
    (hX_pd : ∀ t ∈ Icc (0 : ℝ) T, (X t).PosDef)
    (hX_d : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt X (backwardRiccati2RHS c' w' s (Υ_lam s) (X s)) s) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun t ↦ (X t)⁻¹) (forwardRiccati2RHS c' w' s (Υ_lam s)⁻¹ (X s)⁻¹) s := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, hX_d, hsm',
    hTop'.ae_isUnit_and_inv_norm_le.1, hR22'.ae_isUnit_and_inv_norm_le.1]
    with s hs hd hsm htu h22u
  have hd_inv := hasDerivAt_matrix_inv hd (hX_pd s hs).isUnit
  have hX_sym : (X s)⁻¹.IsSymm := (hX_pd s hs).inv.isHermitian.isSymm
  let _ : Invertible (Υ_lam s) := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hΥ_pd s hs).isUnit)
  let _ : Invertible (X s) := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hX_pd s hs).isUnit)
  have hback := neg_inv_mul_forwardRiccati2RHS_eq c' w' s hsm.1 hsm.2
    (hΥ_pd s hs).inv.isUnit (hX_pd s hs).inv.isUnit hX_sym htu h22u
  rw [Matrix.inv_inv_of_invertible, Matrix.inv_inv_of_invertible] at hback
  have hdX := (Matrix.isUnit_iff_isUnit_det _).mp (hX_pd s hs).isUnit
  have heq : -(X s)⁻¹ * backwardRiccati2RHS c' w' s (Υ_lam s) (X s) * (X s)⁻¹ =
      forwardRiccati2RHS c' w' s (Υ_lam s)⁻¹ (X s)⁻¹ := by
    rw [← hback]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdX, Matrix.mul_one]
    rw [← Matrix.mul_assoc (X s)⁻¹, Matrix.nonsing_inv_mul _ hdX, Matrix.one_mul]
  rwa [heq] at hd_inv

/-- **Converse terminal-perturbation and inversion theorem for the backward LQ Riccati equations**
(`\label{th: sufficient}`, first half, `lines 1268–1323` of `main.tex`): positive semidefinite
solutions `(Υ, ΥTilde)` of `\eqref{eq.RE1}`–`\eqref{eq.RE2}` with positive semidefinite
resolvents admit positive-definite terminal perturbations `(Υ_λ, ΥTilde_λ)` for all sufficiently
large `λ ≥ lam₂`, whose inverses `PiMat_λ = Υ_λ⁻¹` and `PiTilde_λ = ΥTilde_λ⁻¹` are positive
definite, satisfy `R₁₁ + PiMat_λ ≫ 0` and `R₁₁Tilde + PiMat_λ ≫ 0`, and solve the forward
simplified Riccati equations `IsForwardRiccati1Sol` and `IsForwardRiccati2Sol`. -/
theorem exists_perturbedBackward_and_forwardRiccatiSol {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hpsd : ∀ t ∈ Icc (0 : ℝ) T, (Υ t).PosSemidef ∧ (ΥTilde t).PosSemidef)
    (hres : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ((1 + Υ t * w.R11 t)⁻¹ * Υ t).PosSemidef ∧
        ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef) :
    ∃ lam₂ > 0, ∀ lam ≥ lam₂,
      ∃ Υ_lam ΥTilde_lam : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsPerturbedBackwardRiccati1Sol T c w (lam⁻¹ • 1) Υ_lam ∧
        IsPerturbedBackwardRiccati2Sol T c w (lam⁻¹ • 1) Υ_lam ΥTilde_lam ∧
        (∀ t ∈ Icc (0 : ℝ) T, (Υ_lam t - Υ t).PosDef ∧ (ΥTilde_lam t - ΥTilde t).PosDef ∧
          (Υ_lam t).PosDef ∧ (ΥTilde_lam t).PosDef) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ((Υ_lam t)⁻¹).PosDef ∧ ((ΥTilde_lam t)⁻¹).PosDef) ∧
        IsUniformlyPosDefOn T (fun t ↦ w.R11 t + (Υ_lam t)⁻¹) ∧
        IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + (Υ_lam t)⁻¹) ∧
        IsForwardRiccati1Sol T c w lam (fun t ↦ (Υ_lam t)⁻¹) ∧
        IsForwardRiccati2Sol T c w lam (fun t ↦ (Υ_lam t)⁻¹) (fun t ↦ (ΥTilde_lam t)⁻¹) := by
  obtain ⟨MR1, hMR10, haeR1⟩ := hw.memDetLinfty_R11.exists_ae_norm_le
  obtain ⟨MR2, hMR20, haeR2⟩ := hw.memDetLinfty_R11Tilde.exists_ae_norm_le
  obtain ⟨MI1, hMI10, haeI1⟩ := hsol1.2.2.2.2.1.exists_ae_norm_le
  obtain ⟨MI2, hMI20, haeI2⟩ := hsol2.2.2.2.2.1.exists_ae_norm_le
  let M_R : ℝ := MR1 + MR2 + 1; let M_I : ℝ := MI1 + MI2 + 1
  let I1 : ℝ := ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  let ε : ℝ := (2 * (M_I + 1) * M_R * (2 * I1 + 1) * ((n : ℝ) + 1))⁻¹
  have hMR0 : 0 < M_R := by positivity
  have hMI0 : 0 < M_I := by positivity
  have hε : 0 < ε := by positivity
  have hε_small : ε * M_I * M_R ≤ 1 / 2 := by
    have hden : 0 < 2 * (M_I + 1) * M_R * (2 * I1 + 1) * ((n : ℝ) + 1) := by positivity
    dsimp [ε]; rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
    have h1 : 1 ≤ 2 * I1 + 1 := by linarith [norm_nonneg (1 : Matrix (Fin n) (Fin n) ℝ)]
    have h2 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
  have hε_quad : (n : ℝ) * (M_R * (2 * I1 * M_I)) * ε ≤ 1 / 2 := by
    have hden : 0 < 2 * (M_I + 1) * M_R * (2 * I1 + 1) * ((n : ℝ) + 1) := by positivity
    dsimp [ε]; rw [mul_inv_le_iff₀ hden]
    have h1 : (n : ℝ) * (M_R * (2 * I1 * M_I)) ≤
        ((n : ℝ) + 1) * (M_R * ((2 * I1 + 1) * (M_I + 1))) := by gcongr <;> linarith
    linarith
  have hsm1 : ∃ M1 ≥ 0, ∃ M2 ≥ 0, (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖w.R11 t‖ ≤ M1 ∧ ‖(1 + Υ t * w.R11 t)⁻¹‖ ≤ M2) ∧ ε * M2 * M1 ≤ 1 / 2 :=
    ⟨M_R, hMR0.le, M_I, hMI0.le, by
      filter_upwards [haeR1, haeI1] with t h1 h2; exact ⟨by linarith, by linarith⟩, hε_small⟩
  have hsm2 : ∃ M1 ≥ 0, ∃ M2 ≥ 0, (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖w.R11Tilde t‖ ≤ M1 ∧ ‖(1 + Υ t * w.R11Tilde t)⁻¹‖ ≤ M2) ∧ ε * M2 * M1 ≤ 1 / 2 :=
    ⟨M_R, hMR0.le, M_I, hMI0.le, by
      filter_upwards [haeR2, haeI2] with t h1 h2; exact ⟨by linarith, by linarith⟩, hε_small⟩
  obtain ⟨K₁, hK₁0, hbuild1⟩ := exists_clamped_backward1_sol hc hw hR22 hsol1 hε hsm1
  obtain ⟨K₂, hK₂0, hbuild2⟩ := exists_clamped_backward2_sol hc hw hR22Tilde hsol2
    (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn) hsol1.2.1 hε hsm2
  let E1 : ℝ := Real.exp (K₁ * T); let E2 : ℝ := Real.exp (K₂ * T)
  let Ctot : ℝ := (I1 + 1) * (E1 + 1) * (1 + K₂ * T) * (E2 + 1)
  have hCtot : 0 < Ctot := by positivity
  refine ⟨Ctot / ε + 1, by positivity, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hδ_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
  have hδI : ‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1 ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_iff₀ hlam_pos]
    have hlam' : Ctot / ε ≤ lam := by linarith
    have hC1 : I1 * E1 ≤ Ctot := by
      have : I1 * E1 ≤ (I1 + 1) * (E1 + 1) := by gcongr <;> linarith
      have h3 : 1 ≤ (1 + K₂ * T) * (E2 + 1) := by
        have : 1 ≤ 1 + K₂ * T := by linarith [mul_nonneg hK₂0 T.coe_nonneg]
        have : 1 ≤ E2 + 1 := by linarith [Real.exp_pos (K₂ * T)]
        nlinarith
      nlinarith [mul_nonneg (norm_nonneg (1 : Matrix (Fin n) (Fin n) ℝ))
        (Real.exp_nonneg (K₁ * T))]
    have := (div_le_iff₀ hε).mp hlam'
    linarith
  obtain ⟨Δ, hΔ_ac, hΔ_sym, hΔ_T, hΔ_norm, hΔ_sol⟩ := hbuild1 lam⁻¹
  have hΔ_stay : ∀ t ∈ Icc (0 : ℝ) T, ‖Δ t‖ ≤ ε := fun t ht ↦
    (hΔ_norm t ht).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK₁0))
      (norm_nonneg _)).trans hδI)
  have hsol1_lam := hΔ_sol hΔ_stay
  obtain ⟨ΔT, hΔT_ac, hΔT_sym, hΔT_T, hΔT_norm, hΔT_sol⟩ := hbuild2 Δ
    (uIcc_of_le T.coe_nonneg ▸ hΔ_ac.continuousOn) (fun t ht ↦ ⟨hΔ_sym t ht, hΔ_stay t ht⟩) lam⁻¹
  have hΔT_stay : ∀ t ∈ Icc (0 : ℝ) T, ‖ΔT t‖ ≤ ε := fun t ht ↦ by
    have hint_le : (∫ s in t..(T : ℝ), K₂ * ‖Δ s‖) ≤
        K₂ * T * (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1) := by
      have hpt : ∀ s ∈ Icc t (T : ℝ),
          K₂ * ‖Δ s‖ ≤ K₂ * (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1) := fun s hs ↦
        mul_le_mul_of_nonneg_left ((hΔ_norm s ⟨ht.1.trans hs.1, hs.2⟩).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.1]) hK₁0)) (norm_nonneg _))) hK₂0
      have hint_Δ : IntervalIntegrable (fun s ↦ K₂ * ‖Δ s‖) volume t T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((memDetLinfty_of_continuousOn (continuousOn_const.mul
            (uIcc_of_le T.coe_nonneg ▸ hΔ_ac.continuousOn).norm)).integrableOn.mono_set
              (Icc_subset_Icc_left ht.1))
      calc ∫ s in t..(T : ℝ), K₂ * ‖Δ s‖
          ≤ ∫ _ in t..(T : ℝ), K₂ * (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1) :=
            intervalIntegral.integral_mono_on ht.2 hint_Δ intervalIntegrable_const hpt
        _ = ((T : ℝ) - t) * (K₂ * (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (T : ℝ) * (K₂ * (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1)) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity)
        _ = K₂ * T * (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1) := by ring
    have hE2_le : Real.exp (K₂ * (T - t)) ≤ E2 :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK₂0)
    have hbound : (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ + ∫ s in t..(T : ℝ), K₂ * ‖Δ s‖) *
        Real.exp (K₂ * (T - t)) ≤ lam⁻¹ * Ctot := by
      have h1 : ‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ lam⁻¹ * (I1 + 1) * (E1 + 1) := by
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
        have h1_le : I1 ≤ (I1 + 1) * (E1 + 1) := by
          have : 1 ≤ E1 + 1 := by linarith [Real.exp_pos (K₁ * T)]
          nlinarith [norm_nonneg (1 : Matrix (Fin n) (Fin n) ℝ)]
        change lam⁻¹ * I1 ≤ lam⁻¹ * (I1 + 1) * (E1 + 1)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1_le hδ_pos.le
      have h2 : K₂ * T * (‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * E1) ≤
          K₂ * T * (lam⁻¹ * (I1 + 1) * (E1 + 1)) := by
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
        have : I1 * E1 ≤ (I1 + 1) * (E1 + 1) := by gcongr <;> linarith
        have : lam⁻¹ * I1 * E1 ≤ lam⁻¹ * (I1 + 1) * (E1 + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hsum : ‖lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ + ∫ s in t..(T : ℝ), K₂ * ‖Δ s‖ ≤
          lam⁻¹ * (I1 + 1) * (E1 + 1) * (1 + K₂ * T) := by linarith
      calc _ ≤ (lam⁻¹ * (I1 + 1) * (E1 + 1) * (1 + K₂ * T)) * (E2 + 1) :=
            mul_le_mul hsum (hE2_le.trans (by linarith)) (Real.exp_nonneg _) (by positivity)
        _ = lam⁻¹ * Ctot := by dsimp [Ctot]; ring
    have hCtot_le : lam⁻¹ * Ctot ≤ ε := by
      rw [inv_mul_eq_div, div_le_iff₀ hlam_pos]
      have := (div_le_iff₀ hε).mp (by linarith : Ctot / ε ≤ lam); linarith
    exact (hΔT_norm t ht).trans (hbound.trans hCtot_le)
  have hsol2_lam := hΔT_sol hΔT_stay
  let Υ_lam (t : ℝ) := Υ t + Δ t; let ΥTilde_lam (t : ℝ) := ΥTilde t + ΔT t
  have hB_bound1 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ‖w.R11 s * (1 + Υ_lam s * w.R11 s)⁻¹‖ ≤ M_R * (2 * I1 * M_I) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, haeR1, haeI1, hsol1.2.2.2.1]
      with s hs hr1 hi1 hu1
    have hres_l := isUnit_add_of_norm_inv_mul_le_half hu1 (E := Δ s * w.R11 s) (by
      calc ‖(1 + Υ s * w.R11 s)⁻¹ * (Δ s * w.R11 s)‖
          ≤ ‖(1 + Υ s * w.R11 s)⁻¹‖ * (‖Δ s‖ * ‖w.R11 s‖) :=
            (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ M_I * (ε * M_R) := by gcongr <;> [linarith; exact hΔ_stay s hs; linarith]
        _ = ε * M_I * M_R := by ring
        _ ≤ 1 / 2 := hε_small)
    have h1 : ‖(1 + Υ_lam s * w.R11 s)⁻¹‖ ≤ 2 * I1 * M_I := by
      rw [show 1 + Υ_lam s * w.R11 s = (1 + Υ s * w.R11 s) + Δ s * w.R11 s by
        dsimp [Υ_lam]; rw [Matrix.add_mul]; abel]
      exact hres_l.2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact (Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul (by linarith) h1 (norm_nonneg _) hMR0.le)
  have hB_bound2 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ‖w.R11Tilde s * (1 + Υ_lam s * w.R11Tilde s)⁻¹‖ ≤ M_R * (2 * I1 * M_I) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, haeR2, haeI2, hsol2.2.2.2.1]
      with s hs hr2 hi2 hu2
    have hres_l := isUnit_add_of_norm_inv_mul_le_half hu2 (E := Δ s * w.R11Tilde s) (by
      calc ‖(1 + Υ s * w.R11Tilde s)⁻¹ * (Δ s * w.R11Tilde s)‖
          ≤ ‖(1 + Υ s * w.R11Tilde s)⁻¹‖ * (‖Δ s‖ * ‖w.R11Tilde s‖) :=
            (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ M_I * (ε * M_R) := by gcongr <;> [linarith; exact hΔ_stay s hs; linarith]
        _ = ε * M_I * M_R := by ring
        _ ≤ 1 / 2 := hε_small)
    have h1 : ‖(1 + Υ_lam s * w.R11Tilde s)⁻¹‖ ≤ 2 * I1 * M_I := by
      rw [show 1 + Υ_lam s * w.R11Tilde s = (1 + Υ s * w.R11Tilde s) + Δ s * w.R11Tilde s by
        dsimp [Υ_lam]; rw [Matrix.add_mul]; abel]
      exact hres_l.2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact (Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul (by linarith) h1 (norm_nonneg _) hMR0.le)
  have hΔ_pd : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).PosDef :=
    posDef_backward1_perturb hc hw hR22 hsol1 hδ_pos hΔ_ac hΔ_sym hΔ_T hΔ_stay hsol1_lam
      hB_bound1 hε_quad
  have hK_pd : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      (((1 + Υ_lam s * w.R11 s)⁻¹ * Υ_lam s) - ((1 + Υ s * w.R11 s)⁻¹ * Υ s)).PosDef ∧
      (((1 + Υ_lam s * w.R11Tilde s)⁻¹ * Υ_lam s) -
        ((1 + Υ s * w.R11Tilde s)⁻¹ * Υ s)).PosDef := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw.ae_isSymm_R11, hw.ae_isSymm_R11Tilde,
      hsol1.2.2.2.1, hsol1_lam.2.2.2.1, hsol2.2.2.2.1, hsol2_lam.2.2.2.1,
      hB_bound1, hB_bound2] with s hs h11 h11T hu1 hu1l hu2 hu2l hB1 hB2
    have hstep (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.IsSymm)
        (hu0 : IsUnit (1 + Υ s * R)) (hul : IsUnit (1 + Υ_lam s * R))
        (hBb : ‖R * (1 + Υ_lam s * R)⁻¹‖ ≤ M_R * (2 * I1 * M_I)) :
        (((1 + Υ_lam s * R)⁻¹ * Υ_lam s) - ((1 + Υ s * R)⁻¹ * Υ s)).PosDef := by
      have hcong :=
        inv_one_add_mul_mul_sub_congruence (hsol1_lam.2.1 s hs) (hsol1.2.1 s hs) hR hul hu0
      have hdiff : Υ_lam s - Υ s = Δ s := add_sub_cancel_left _ _
      have hmid_pd :=
        (posSemidef_and_posDef_sub_self_mul_mul_self (hΔ_pd s hs).posSemidef hcong.2.1 (by
          calc (n : ℝ) * ‖R * (1 + Υ_lam s * R)⁻¹‖ * ‖Δ s‖
              ≤ (n : ℝ) * (M_R * (2 * I1 * M_I)) * ε := by gcongr; exact hΔ_stay s hs
            _ ≤ 1 / 2 := hε_quad)).2 (hΔ_pd s hs)
      have hA_inj : Function.Injective (1 + R * Υ s)⁻¹.mulVecLin := fun u v huv ↦ by
        have hd := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_swap hu0)
        have h1 := congrArg ((1 + R * Υ s) *ᵥ ·) huv
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec,
          Matrix.one_mulVec] at h1
        exact h1
      rw [hcong.1, hdiff]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hmid_pd.conjTranspose_mul_mul_same hA_inj
    exact ⟨hstep (w.R11 s) h11 hu1 hu1l hB1, hstep (w.R11Tilde s) h11T hu2 hu2l hB2⟩
  have hΔT_pd : ∀ t ∈ Icc (0 : ℝ) T, (ΔT t).PosDef := by
    let K₁ (s : ℝ) := (1 + Υ_lam s * w.R11Tilde s)⁻¹ * Υ_lam s
    let K₂ (s : ℝ) := (1 + Υ s * w.R11Tilde s)⁻¹ * Υ s
    let M₁ (s : ℝ) := (c.CTilde s)ᵀ + (w.S1Tilde s)ᵀ * ΥTilde_lam s
    let M₂ (s : ℝ) := (c.CTilde s)ᵀ + (w.S1Tilde s)ᵀ * ΥTilde s
    let N₁ (s : ℝ) := (c.BTilde s)ᵀ + (w.S2Tilde s)ᵀ * ΥTilde_lam s
    let N₂ (s : ℝ) := (c.BTilde s)ᵀ + (w.S2Tilde s)ᵀ * ΥTilde s
    let F₂ (s : ℝ) := c.ATilde s - ((1 / 2 : ℝ) • (M₁ s + M₂ s))ᵀ * K₁ s * (w.S1Tilde s)ᵀ -
      ((1 / 2 : ℝ) • (N₁ s + N₂ s))ᵀ * (w.R22Tilde s)⁻¹ * (w.S2Tilde s)ᵀ
    let Q₂ (s : ℝ) := (M₂ s)ᵀ * (K₁ s - K₂ s) * M₂ s
    have hm_Υ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1.1.continuousOn)
    have hm_Υl := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol1_lam.1.continuousOn)
    have hm_ΥT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2.1.continuousOn)
    have hm_ΥTl :=
      memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol2_lam.1.continuousOn)
    have hm_K₁ : MemDetLinfty T K₁ := hsol2_lam.2.2.2.2.1.mul hm_Υl
    have hm_K₂ : MemDetLinfty T K₂ := hsol2.2.2.2.2.1.mul hm_Υ
    have hm_M₁ : MemDetLinfty T M₁ :=
      hc.memDetLinfty_CTilde.transpose.add (hw.memDetLinfty_S1Tilde.transpose.mul hm_ΥTl)
    have hm_M₂ : MemDetLinfty T M₂ :=
      hc.memDetLinfty_CTilde.transpose.add (hw.memDetLinfty_S1Tilde.transpose.mul hm_ΥT)
    have hm_N₁ : MemDetLinfty T N₁ :=
      hc.memDetLinfty_BTilde.transpose.add (hw.memDetLinfty_S2Tilde.transpose.mul hm_ΥTl)
    have hm_N₂ : MemDetLinfty T N₂ :=
      hc.memDetLinfty_BTilde.transpose.add (hw.memDetLinfty_S2Tilde.transpose.mul hm_ΥT)
    have hm_F₂ : MemDetLinfty T F₂ :=
      (hc.memDetLinfty_ATilde.sub ((((hm_M₁.add hm_M₂).smul (1 / 2 : ℝ)).transpose.mul hm_K₁).mul
        hw.memDetLinfty_S1Tilde.transpose)).sub
      ((((hm_N₁.add hm_N₂).smul (1 / 2 : ℝ)).transpose.mul
        (hR22Tilde.memDetLinfty_inv hw.memDetLinfty_R22Tilde)).mul
          hw.memDetLinfty_S2Tilde.transpose)
    have hm_Q₂ : MemDetLinfty T Q₂ := (hm_M₂.transpose.mul (hm_K₁.sub hm_K₂)).mul hm_M₂
    refine posDef_of_backward_lyapunov_defect ⟨le_rfl, T.coe_nonneg⟩ hδ_pos hΔT_ac hΔT_sym hΔT_T
      hm_F₂ hm_Q₂ ?_ ?_
    · filter_upwards [hK_pd] with s hs
      simpa [Q₂, K₁, K₂, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hs.2.posSemidef.conjTranspose_mul_mul_same (M₂ s)
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hsol2_lam.2.2.2.2.2, hsol2.2.2.2.2.2,
        hw.ae_isSymm_R11Tilde, hw.ae_isSymm_R22Tilde] with s hs hd1 hd0 h11 h22
      have hsub_d : HasDerivAt ΔT (backwardRiccati2RHS c w s (Υ_lam s) (ΥTilde_lam s) -
          backwardRiccati2RHS c w s (Υ s) (ΥTilde s)) s := by
        rw [show ΔT = (fun t ↦ ΥTilde t + ΔT t) - ΥTilde from
          funext fun _ ↦ (add_sub_cancel_left _ _).symm]
        dsimp only [Υ_lam]
        exact hd1.sub hd0
      have hexp := backwardRiccati2RHS_sub_expand c w s (Υ₂ := Υ s)
        (hsol1_lam.2.1 s hs) (hsol2_lam.2.1 s hs) (hsol2.2.1 s hs) h11 h22
      rwa [hexp, add_sub_cancel_left (ΥTilde s) (ΔT s)] at hsub_d
  have hΥ_pd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (Υ_lam t).PosDef ∧ (ΥTilde_lam t).PosDef :=
    ⟨by simpa [Υ_lam, add_comm] using (hΔ_pd t ht).add_posSemidef (hpsd t ht).1,
     by simpa [ΥTilde_lam, add_comm] using (hΔT_pd t ht).add_posSemidef (hpsd t ht).2⟩
  have hR11_upd : IsUniformlyPosDefOn T (fun t ↦ w.R11 t + (Υ_lam t)⁻¹) :=
    isUniformlyPosDefOn_add_inv_of_resolvent_posDef hsol1_lam.1 (fun t ht ↦ (hΥ_pd t ht).1)
      hsol1_lam.2.2.2.2.1 (by
        filter_upwards [hres, hK_pd] with s hr hk
        rw [show (1 + Υ_lam s * w.R11 s)⁻¹ * Υ_lam s =
          (((1 + Υ_lam s * w.R11 s)⁻¹ * Υ_lam s) - ((1 + Υ s * w.R11 s)⁻¹ * Υ s)) +
          ((1 + Υ s * w.R11 s)⁻¹ * Υ s) by abel]
        exact hk.1.add_posSemidef hr.1)
  have hR11T_upd : IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + (Υ_lam t)⁻¹) :=
    isUniformlyPosDefOn_add_inv_of_resolvent_posDef hsol1_lam.1 (fun t ht ↦ (hΥ_pd t ht).1)
      hsol2_lam.2.2.2.2.1 (by
        filter_upwards [hres, hK_pd] with s hr hk
        rw [show (1 + Υ_lam s * w.R11Tilde s)⁻¹ * Υ_lam s =
          (((1 + Υ_lam s * w.R11Tilde s)⁻¹ * Υ_lam s) - ((1 + Υ s * w.R11Tilde s)⁻¹ * Υ s)) +
          ((1 + Υ s * w.R11Tilde s)⁻¹ * Υ s) by abel]
        exact hk.2.add_posSemidef hr.2)
  have hblk2 : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (Υ_lam t)⁻¹) :=
    isUniformlyPosDefOn_blockDiag_R2 (hsimp.2.2.mono fun _ h ↦ h.2.2.2) hR11T_upd hR22Tilde
  have heq_r11 :
      (fun t ↦ w.singlePop.R11Tilde t + (Υ_lam t)⁻¹) = fun t ↦ w.R11 t + (Υ_lam t)⁻¹ :=
    funext fun t ↦ congrArg (· + (Υ_lam t)⁻¹) (congrFun (MeanFieldWeights.singlePop_R11Tilde w) t)
  have hblk1 : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w.singlePop t (Υ_lam t)⁻¹) :=
    isUniformlyPosDefOn_blockDiag_R2
      (hsimp.2.2.mono fun _ h ↦ by rw [MeanFieldWeights.singlePop_R12Tilde]; exact h.2.2.1)
      (heq_r11 ▸ hR11_upd) (MeanFieldWeights.singlePop_R22Tilde w ▸ hR22)
  have hfwd2 :
      IsForwardRiccati2Sol T c w lam (fun t ↦ (Υ_lam t)⁻¹) (fun t ↦ (ΥTilde_lam t)⁻¹) :=
    ⟨absolutelyContinuousOnInterval_matrix_inv hsol2_lam.1 (fun t ht ↦ (hΥ_pd t ht).2.isUnit),
      fun t ht ↦ (hΥ_pd t ht).2.inv.isHermitian.isSymm,
      by have hT2 : ΥTilde_lam T = lam⁻¹ • 1 := hsol2_lam.2.2.1
         change (ΥTilde_lam T)⁻¹ = lam • 1
         rw [hT2, inv_smul_one_of_ne_zero hδ_pos.ne', inv_inv], hblk2,
      ae_hasDerivAt_inv_of_backwardRiccati2RHS c w (hsimp.2.2.mono fun _ h ↦ ⟨h.2.1, h.2.2.2⟩)
        hR22Tilde hR11T_upd (fun t ht ↦ (hΥ_pd t ht).1) (fun t ht ↦ (hΥ_pd t ht).2)
        hsol2_lam.2.2.2.2.2⟩
  have hfwd1 : IsForwardRiccati1Sol T c w lam (fun t ↦ (Υ_lam t)⁻¹) :=
    isForwardRiccati2Sol_singlePop_iff.mpr
      ⟨absolutelyContinuousOnInterval_matrix_inv hsol1_lam.1 (fun t ht ↦ (hΥ_pd t ht).1.isUnit),
        fun t ht ↦ (hΥ_pd t ht).1.inv.isHermitian.isSymm,
        by have hT1 : Υ_lam T = lam⁻¹ • 1 := hsol1_lam.2.2.1
           change (Υ_lam T)⁻¹ = lam • 1
           rw [hT1, inv_smul_one_of_ne_zero hδ_pos.ne', inv_inv], hblk1,
        ae_hasDerivAt_inv_of_backwardRiccati2RHS c.singlePop w.singlePop
          (hsimp.2.2.mono fun _ h ↦ ⟨by rw [MeanFieldWeights.singlePop_QTilde]; exact h.1,
            by rw [MeanFieldWeights.singlePop_R12Tilde]; exact h.2.2.1⟩)
          (MeanFieldWeights.singlePop_R22Tilde w ▸ hR22) (heq_r11 ▸ hR11_upd)
          (fun t ht ↦ (hΥ_pd t ht).1) (fun t ht ↦ (hΥ_pd t ht).1)
          (isPerturbedBackwardRiccati1Sol_iff_singlePop.mp hsol1_lam).2.2.2.2.2⟩
  exact ⟨Υ_lam, ΥTilde_lam, hsol1_lam, hsol2_lam,
    fun t ht ↦ ⟨by simpa [Υ_lam] using hΔ_pd t ht, by simpa [ΥTilde_lam] using hΔT_pd t ht,
      (hΥ_pd t ht).1, (hΥ_pd t ht).2⟩,
    fun t ht ↦ ⟨(hΥ_pd t ht).1.inv, (hΥ_pd t ht).2.inv⟩,
    hR11_upd, hR11T_upd, hfwd1, hfwd2⟩

/-- Direct corollary of `exists_perturbedBackward_and_forwardRiccatiSol` returning the inverted
forward Riccati family `(PiMat_λ, PiTilde_λ)` for all `λ ≥ lam₂` (`lines 1303–1323`). -/
theorem exists_forwardRiccatiSol_of_isBackwardRiccatiSol {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1 : IsBackwardRiccati1Sol T c w Υ) (hsol2 : IsBackwardRiccati2Sol T c w Υ ΥTilde)
    (hpsd : ∀ t ∈ Icc (0 : ℝ) T, (Υ t).PosSemidef ∧ (ΥTilde t).PosSemidef)
    (hres : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ((1 + Υ t * w.R11 t)⁻¹ * Υ t).PosSemidef ∧
        ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef) :
    ∃ lam₂ > 0, ∀ lam ≥ lam₂,
      ∃ PiMat_lam PiTilde_lam : ℝ → Matrix (Fin n) (Fin n) ℝ,
        (∀ t ∈ Icc (0 : ℝ) T, (PiMat_lam t).PosDef ∧ (PiTilde_lam t).PosDef) ∧
        IsUniformlyPosDefOn T (fun t ↦ w.R11 t + PiMat_lam t) ∧
        IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + PiMat_lam t) ∧
        IsForwardRiccati1Sol T c w lam PiMat_lam ∧
        IsForwardRiccati2Sol T c w lam PiMat_lam PiTilde_lam := by
  obtain ⟨lam₂, hlam₂, h⟩ := exists_perturbedBackward_and_forwardRiccatiSol
    hc hw hsimp hR22 hR22Tilde hsol1 hsol2 hpsd hres
  refine ⟨lam₂, hlam₂, fun lam hlam ↦ ?_⟩
  obtain ⟨Υ_lam, ΥTilde_lam, _, _, _, hinv_pd, hR11, hR11T, hfwd1, hfwd2⟩ := h lam hlam
  exact ⟨fun t ↦ (Υ_lam t)⁻¹, fun t ↦ (ΥTilde_lam t)⁻¹, hinv_pd, hR11, hR11T, hfwd1, hfwd2⟩

end ConversePerturbationInversion

end Papers.arxiv_2412_20650

end
