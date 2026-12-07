module

public import Papers.arxiv_2408_01913.Step1IndC1

import Mathlib.Analysis.Analytic.Constructions

/-!
# Inductive Step-1 Proximity Case `(C2)_s`

Proves the inductive Step-1 spectral root selection, Rouché perturbation, and
`ScalePropD`/`ScalePropF` verification (`step1_ind_caseC2`) in the proximity regime
`(C2)_s` (`s → s + 1`, `s ≥ 1`) in `arXiv:2408.01913v2` (`ShiWen-manuscript.tex`, Section 4.3
Step 1, lines 1905–2292).

## Main declarations

- `step1_ind_caseC2`: inductive Step-1 spectral root and `ScalePropD`/`ScalePropF` in Case
  `(C2)_s`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section Step1IndC2Section

variable {d : ℕ}

private lemma step1_ind_caseC2_from_model {R κ₁ κ₂ τ γ α₁ W : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hγ : 0 < γ)
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W)
    (hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W)
    {ε θ₀ : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hW_le1 : ‖ε‖ * W ≤ 1)
    {H : ScaleHierarchy d} {s : ℕ} (hs : 1 ≤ s)
    (hPrev : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε (v θ₀) τ γ ε₀ α₁ t)
    (hc2 : IsCaseC2At H ω τ γ ε₀ 0 s)
    {l_s : Fin d → ℤ} {B_next Bt_next A_next : Finset (Fin d → ℝ)}
    {P_next : ℝ → Set (Fin d → ℝ)}
    (hA_card : A_next.card ≤ 2 ^ (s + 1))
    (hY_symm : ∀ x, x ∈ Bt_next \ A_next ↔ -x ∈ Bt_next \ A_next)
    (hA_symm : ∀ x, x ∈ A_next ↔ -x ∈ A_next)
    (hABC : ∀ θ_n : ℂ, let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
      ScalePropA H' ω τ γ ε₀ (s + 1) ∧ ScalePropB H' ω γ ε₀ (s + 1) ∧
      ScalePropC H' ω γ ε₀ (s + 1))
    (hI : IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ W v)
    {c_s : ℝ} {z₁ : ℂ} {m_z : ℤ} (hc_val : c_s = 0 ∨ c_s = 1 / 2)
    (hz1_norm : ‖z₁‖ < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))
    (hz1_id : (realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s = (c_s : ℂ) + z₁ + (m_z : ℂ))
    (hc_P : ∀ θ : ℝ, ∀ k ∈ P_next θ,
      torusRealNorm (θ + realDotOmega k ω - c_s) < 3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))
    (hD2_Y : ∀ w ∈ closedBall (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)),
      w ∈ complexStrip R ∧
      IsUnit (blockOpMat (Bt_next \ A_next) v ω (v θ₀) ε (liftHopping φ) w).det ∧
      matZeroNorm (blockOpMat (Bt_next \ A_next) v ω (v θ₀) ε (liftHopping φ) w)⁻¹ ≤
        cY2 γ τ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15))
    (S_model : ℂ → Matrix A_next A_next ℂ)
    (hMod_anal : AnalyticOnNhd ℂ (fun z ↦ (S_model z).det)
      (closedBall (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8))))
    (hMod_zero1 : (S_model ((c_s : ℂ) + z₁)).det = 0)
    (hMod_zero2 : (S_model ((c_s : ℂ) - z₁)).det = 0)
    (hMod_sym : ∀ z ∈ ball (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)),
      (S_model (2 * (c_s : ℂ) - z)).det = (S_model z).det)
    (hMod_lb : ∀ z ∈ closedBall (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)),
      min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ s) ^ ((38 : ℝ) / 150) *
        ‖(z - (c_s : ℂ) - z₁) * (z - (c_s : ℂ) + z₁)‖ ≤ ‖(S_model z).det‖)
    (hMod_bd : ∀ z ∈ closedBall (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)),
      matZeroNorm (S_model z) ≤ 4 * stripSupNorm R v)
    (hMod_sup : supDiagZeroNorm (closedBall (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8))) S_model <
      2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l)
    (hMod_diff : ∀ z ∈ closedBall (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)),
      (∀ u, (rectMatDiagSup (schurComplement (blockOpMat ((Bt_next \ A_next) ∪ A_next)
        v ω (v θ₀) ε (liftHopping φ) z) - S_model z) u : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ∧
      matZeroNorm (schurComplement (blockOpMat ((Bt_next \ A_next) ∪ A_next)
        v ω (v θ₀) ε (liftHopping φ) z) - S_model z) ≤
        (A_next.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ))
    (hγ_le1 : γ ≤ 1) :
    ∃ θ_n : ℂ, let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
      ScalePropD H' R v ω φ ε (v θ₀) γ ε₀ (s + 1) ∧ ScalePropF H' ω γ ε₀ (s + 1) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, _, _⟩
  have heven : ∀ z ∈ complexStrip R, v (-z) = v z := fun _ hz ↦ hv.even hz
  rcases hI with ⟨hδ0_lt, _, h4v, _, _, h2ρ2_strip, h32_half, hz1_half_bd, _, h3_23_bd, _, _, _, _,
    _, _, _, _, _, hsup_bd, _, hη2_le, _, _, h16η2_lt, _, hcov2_bd, _, hdec2_bd, ⟨_, hgreen2_bd⟩,
    hpropF_bd⟩
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hδ0_lt.trans_le (min_le_left _ _)
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  let δ_s := deltaSeq γ ε₀ s; let δ_n := deltaSeq γ ε₀ (s + 1)
  have h2_rat : 2 ≤ γ / deltaSeq γ ε₀ 0 := by
    have h1 := hdec2_bd 0
    have hmin1 : min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ 0) ^ ((38 : ℝ) / 150) ≤
        (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 75) := by
      have hle1 : (deltaSeq γ ε₀ 0) ^ ((38 : ℝ) / 150) ≤ (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 75) :=
        Real.rpow_le_rpow_of_exponent_ge (hδ_pos 0) (hδ_lt1 0).le (by norm_num)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (hδ_pos 0).le _) (min_le_left _ _)).trans hle1
    exact two_le_ratio_delta0_of_rpow_le hγ hε₀
      (h1.trans (mul_le_mul_of_nonneg_left hmin1 (by norm_num)))
  have hPs := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  let c_s_c : ℂ := (c_s : ℂ); let ρ₂ : ℝ := δ_s ^ ((5 : ℝ) / 8)
  let D₂ : Set ℂ := closedBall c_s_c ρ₂
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos (hδ_pos s) _
  have hc_val_c : c_s_c = 0 ∨ c_s_c = 1 / 2 := by
    rcases hc_val with rfl | rfl
    · exact Or.inl (by simp [c_s_c])
    · exact Or.inr (by simp [c_s_c])
  let n_c : ℤ := if c_s = 0 then 0 else 1
  have hn_c : 2 * c_s_c = (n_c : ℂ) := by
    rcases hc_val with rfl | rfl <;> simp [c_s_c, n_c]
  have hD2_strip : D₂ ⊆ complexStrip R := fun w hw ↦ (hD2_Y w hw).1
  have hz1_half : ‖z₁‖ ≤ ρ₂ / 2 := by linarith [hz1_norm, hz1_half_bd s]
  let m₀ : ℝ := min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150)
  have hbFar_pos : 0 < bFar γ τ := by rw [bFar_def]; positivity
  have hm₀_pos : 0 < m₀ :=
    mul_pos (lt_min one_pos (sq_pos_of_pos hbFar_pos)) (Real.rpow_pos_of_pos (hδ_pos s) _)
  let f₂ : ℂ → ℂ := fun z ↦ (S_model z).det
  obtain ⟨g, hg_anal, hfg, hg_unif⟩ := analyticOnNhd_eq_quad_mul_of_norm_ge hρ₂_pos hz1_half
    hMod_anal hMod_zero1 hMod_zero2 (fun _ z hz ↦ hMod_sym z hz) hMod_lb
  let S_big : ℂ → Matrix A_next A_next ℂ := fun z ↦
    schurComplement (blockOpMat ((Bt_next \ A_next) ∪ A_next) v ω (v θ₀) ε (liftHopping φ) z)
  have hSbig_anal : AnalyticOnNhd ℂ (fun z ↦ (S_big z).det) D₂ :=
    analyticOnNhd_schurComplement_det (fun i j ↦ analyticOnNhd_blockOpMat_entry _ hv ω (v θ₀) ε
      (liftHopping φ) hD2_strip i j) fun w hw ↦ by
      rw [block11_blockOpMat_union]; exact (hD2_Y w hw).2.1
  have hg_ne (z : ℂ) (hz : z ∈ D₂) : g z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hm₀_pos (hg_unif z hz))
  let r₂ : ℂ → ℂ := fun z ↦ ((S_big z).det - f₂ z) / g z
  have hr2_anal : AnalyticOnNhd ℂ r₂ D₂ :=
    AnalyticOnNhd.div (fun z hz ↦ (hSbig_anal z hz).sub (hMod_anal z hz)) hg_anal hg_ne
  have hr2_bd (z : ℂ) (hz : z ∈ D₂) : ‖r₂ z‖ ≤ δ_s ^ (3 : ℝ) := by
    have hdet_4 := det_pert_lt_delta_four hγ hε₀ (hδ_lt1 s) hA_card (hsup_bd s)
      (hMod_bd z hz) (hMod_diff z hz).2
    rw [show ‖r₂ z‖ = ‖(S_big z).det - f₂ z‖ / ‖g z‖ from norm_div _ _]
    have hden_pos : 0 < δ_s ^ ((38 : ℝ) / 150) * min 1 (bFar γ τ ^ 2) :=
      mul_pos (Real.rpow_pos_of_pos (hδ_pos s) _) (lt_min one_pos (sq_pos_of_pos hbFar_pos))
    have hdiv : ‖(S_big z).det - f₂ z‖ / ‖g z‖ ≤
        δ_s ^ (4 : ℝ) / (δ_s ^ ((38 : ℝ) / 150) * min 1 (bFar γ τ ^ 2)) :=
      div_le_div₀ (Real.rpow_nonneg (hδ_pos s).le _) hdet_4 hden_pos
        ((hg_unif z hz).trans_eq' (by dsimp only [δ_s]; ring))
    exact hdiv.trans (hη2_le s)
  have hr2_even : ∀ z ∈ ball c_s_c ρ₂,
      ((2 * c_s_c - z - c_s_c - z₁) * (2 * c_s_c - z - c_s_c + z₁) + r₂ (2 * c_s_c - z) = 0 ↔
        (z - c_s_c - z₁) * (z - c_s_c + z₁) + r₂ z = 0) := fun z hz ↦ by
    have hz_cl := ball_subset_closedBall hz
    have h2z_cl : 2 * c_s_c - z ∈ D₂ := by
      rw [show D₂ = closedBall c_s_c ρ₂ from rfl, mem_closedBall, dist_eq_norm,
        show 2 * c_s_c - z - c_s_c = -(z - c_s_c) by ring, norm_neg]
      simpa [mem_closedBall, dist_eq_norm] using hz_cl
    have hS_det_eq (w : ℂ) (hw : w ∈ D₂) :
        (S_big w).det = ((w - c_s_c - z₁) * (w - c_s_c + z₁) + r₂ w) * g w := by
      dsimp only [r₂]; rw [add_mul, div_mul_cancel₀ _ (hg_ne w hw), ← hfg w]; ring
    have hsym := (blockOpMat_two_mul_center_sub_props hY_symm hA_symm hper heven ω (v θ₀) ε
      (liftHopping φ) hc_val_c (hD2_strip hz_cl)).2.2.1
    change (S_big (2 * c_s_c - z)).det = (S_big z).det at hsym
    rw [← mul_eq_zero_iff_right (hg_ne _ h2z_cl), ← hS_det_eq _ h2z_cl, hsym, hS_det_eq _ hz_cl,
      mul_eq_zero_iff_right (hg_ne z hz_cl)]
  obtain ⟨w₁, hw₁_rad, hw₁_plus, hw₁_minus, _, hw₁_min, hrouche2⟩ :=
    rouche_quadratic_even_perturbation hρ₂_pos hz1_half (h16η2_lt s) hr2_anal hr2_bd hr2_even
  let w_sel : ℂ := if ‖w₁ - z₁‖ ≤ ‖w₁ + z₁‖ then w₁ else -w₁
  let θ_n : ℂ := c_s_c + w_sel
  have hw_sel_rad : ‖w_sel‖ < ρ₂ := by
    dsimp only [w_sel]; split_ifs <;> [exact hw₁_rad; simpa only [norm_neg] using hw₁_rad]
  have hw_sel_close : ‖w_sel - z₁‖ ≤ δ_s ^ ((3 : ℝ) / 2) := by
    have hmin_eq : ‖w_sel - z₁‖ = min ‖w₁ - z₁‖ ‖w₁ + z₁‖ := by
      dsimp only [w_sel]; split_ifs with hle
      · exact (min_eq_left hle).symm
      · rw [show -w₁ - z₁ = -(w₁ + z₁) by ring, norm_neg]
        exact (min_eq_right (le_of_not_ge hle)).symm
    have hsqrt : Real.sqrt (deltaSeq γ ε₀ s ^ (3 : ℝ)) = δ_s ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) = ((3 : ℝ) / 2) * 2 by norm_num, Real.rpow_mul (hδ_pos s).le,
        Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg (hδ_pos s).le _)]
      norm_num [δ_s]
    exact (hmin_eq ▸ hw₁_min).trans_eq hsqrt
  have hS_det_eq (w : ℂ) (hw : w ∈ D₂) :
      (S_big w).det = ((w - c_s_c - z₁) * (w - c_s_c + z₁) + r₂ w) * g w := by
    dsimp only [r₂]; rw [add_mul, div_mul_cancel₀ _ (hg_ne w hw), ← hfg w]; ring
  have hS_zero_θn : (S_big θ_n).det = 0 := by
    have hball : θ_n ∈ D₂ := by
      rw [show D₂ = closedBall c_s_c ρ₂ from rfl, mem_closedBall, dist_eq_norm,
        show θ_n - c_s_c = w_sel by simp [θ_n]]
      exact hw_sel_rad.le
    rw [hS_det_eq θ_n hball]
    have hzero : (θ_n - c_s_c - z₁) * (θ_n - c_s_c + z₁) + r₂ θ_n = 0 := by
      dsimp only [θ_n, w_sel]; split_ifs
      · exact hw₁_plus
      · rw [← sub_eq_add_neg]; exact hw₁_minus
    rw [hzero, zero_mul]
  let m_det : ℝ := (3 / 4 : ℝ) * m₀
  have hm_det_pos : 0 < m_det := mul_pos (by norm_num) hm₀_pos
  have hS_det_D2 (w : ℂ) (hw : w ∈ D₂) :
      m_det * torusComplexNorm (w - θ_n) * torusComplexNorm (w + θ_n) ≤ ‖(S_big w).det‖ := by
    have herr : 4 * (δ_s ^ (3 : ℝ)) / ρ₂ ^ 2 ≤ 1 / 4 :=
      (div_le_iff₀ (sq_pos_of_pos hρ₂_pos)).mpr (by linarith [h16η2_lt s])
    have h1 : (3 / 4 : ℝ) * ‖(w - c_s_c - w_sel) * (w - c_s_c + w_sel)‖ ≤
        ‖(w - c_s_c - z₁) * (w - c_s_c + z₁) + r₂ w‖ := by
      rw [show ‖(w - c_s_c - w_sel) * (w - c_s_c + w_sel)‖ =
          ‖(w - c_s_c - w₁) * (w - c_s_c + w₁)‖ by
        dsimp only [w_sel]; split_ifs <;> [rfl; (congr 1; ring)]]
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hrouche2 w hw).1
    have ht_prod : torusComplexNorm (w - θ_n) * torusComplexNorm (w + θ_n) ≤
        ‖(w - c_s_c - w_sel) * (w - c_s_c + w_sel)‖ := by
      rw [norm_mul]; refine mul_le_mul ?_ ?_ (torusComplexNorm_nonneg _) (norm_nonneg _)
      · rw [show w - θ_n = w - c_s_c - w_sel by dsimp only [θ_n]; ring]
        exact torusComplexNorm_le_norm _
      · rw [show w + θ_n = (w - c_s_c + w_sel) + (n_c : ℂ) by
          dsimp only [θ_n]; rw [← hn_c]; ring, torusComplexNorm_add_int]
        exact torusComplexNorm_le_norm _
    rw [hS_det_eq w hw, norm_mul]
    have hm_eq : m_det * torusComplexNorm (w - θ_n) * torusComplexNorm (w + θ_n) =
        ((3 / 4 : ℝ) * (torusComplexNorm (w - θ_n) * torusComplexNorm (w + θ_n))) * m₀ := by
      dsimp only [m_det]; ring
    exact hm_eq.trans_le
      (mul_le_mul ((mul_le_mul_of_nonneg_left ht_prod (by norm_num)).trans h1) (hg_unif w hw)
        hm₀_pos.le (norm_nonneg _))
  have hθn_im_lt : |θ_n.im| < ρ₂ :=
    (show θ_n.im = w_sel.im by dsimp only [θ_n, c_s_c]; simp) ▸
      (Complex.abs_im_le_norm w_sel).trans_lt hw_sel_rad
  have hθn_strip : θ_n ∈ complexStrip (R / 2) := by
    rw [mem_complexStrip]; linarith [h2ρ2_strip s]
  have hθn_im_half : |θ_n.im| ≤ 1 / 2 := by linarith [h32_half s]
  have hdom_U := ind_dom_from_prev (S_big := S_big) (S_model := S_model) hA_card hγ hε₀ h2_rat
    (by linarith [h4v.2])
    (ind_card_sq_delta5_lt (stripSupNorm_pos hv).le hγ hε₀ (hδ_lt1 s) (hsup_bd s))
    hMod_bd hMod_sup fun w hw u ↦ (hMod_diff w hw).1 u
  refine ⟨θ_n, step1_apply_update_at hABC fun H'' hθ' hBt' hA' hl' hag'' hABC'' ↦ ?_⟩
  have hb (θ : ℝ) := blocks_and_q_eq_of_agreesUpTo le_rfl hag'' ω γ ε₀ θ
  have hc2'' : IsCaseC2At H'' ω τ γ ε₀ 0 s := by
    rw [isCaseC2At_def, ← (hb 0).2.2.2.2.2.1, ← (hb 0).2.2.2.2.2.2.2.2.2]; exact hc2
  have hP_eq (θ : ℝ) : H''.P_set θ (s + 1) =
      {k | k - halfVec l_s ∈ QMinus H ω γ ε₀ θ s ∨ k + halfVec l_s ∈ QPlus H ω γ ε₀ θ s} := by
    have h1 := (hABC''.1.caseC2 (by rwa [Nat.add_sub_cancel])).2.2.1 θ
    rwa [Nat.add_sub_cancel, hl', ← (hb θ).2.2.2.2.2.2.1, ← (hb θ).2.2.2.2.2.1] at h1
  have hP_prev_eq (θ : ℝ) :
      {k | k - halfVec l_s ∈ QMinus H ω γ ε₀ θ s ∨ k + halfVec l_s ∈ QPlus H ω γ ε₀ θ s} =
        P_next θ := by
    let H0 := H.updateAt s 0 l_s B_next Bt_next A_next P_next
    have hag0 := H.agreesUpTo_updateAt s 0 l_s B_next Bt_next A_next P_next
    have hb0_t := blocks_and_q_eq_of_agreesUpTo le_rfl hag0 ω γ ε₀ θ
    have hb0_0 := blocks_and_q_eq_of_agreesUpTo le_rfl hag0 ω γ ε₀ 0
    have hc2_0 : IsCaseC2At H0 ω τ γ ε₀ 0 s := by
      rw [isCaseC2At_def, ← hb0_0.2.2.2.2.2.1, ← hb0_0.2.2.2.2.2.2.2.2.2]; exact hc2
    have h2 := ((hABC 0).1.caseC2 (by rwa [Nat.add_sub_cancel])).2.2.1 θ
    rw [Nat.add_sub_cancel, H.updateAt_l_seq_self, H.updateAt_P_set_self,
      ← hb0_t.2.2.2.2.2.2.1, ← hb0_t.2.2.2.2.2.1] at h2
    exact h2.symm
  have hcov_c_s {z : ℂ} (hz : min (torusComplexNorm (z + θ_n)) (torusComplexNorm (z - θ_n)) <
      δ_n ^ ((1 : ℝ) / 2)) : torusComplexNorm (z - c_s_c) < ρ₂ := by
    have hws_lt : torusComplexNorm w_sel < δ_s ^ ((2 : ℝ) / 3) + δ_s ^ ((3 : ℝ) / 2) := by
      have hna : ‖w_sel‖ ≤ ‖z₁‖ + ‖w_sel - z₁‖ :=
        (congrArg norm (by ring : w_sel = z₁ + (w_sel - z₁))).trans_le (norm_add_le z₁ (w_sel - z₁))
      linarith [torusComplexNorm_le_norm w_sel, hna, hz1_norm, hw_sel_close]
    rcases min_lt_iff.mp hz with hpl | hmn
    · rw [show z - c_s_c = ((z + θ_n) - w_sel) - (n_c : ℂ) by
        dsimp only [θ_n]; rw [← hn_c]; ring, torusComplexNorm_sub_int]
      have h1 := torusComplexNorm_sub_le (z + θ_n) w_sel
      linarith [hcov2_bd s]
    · rw [show z - c_s_c = (z - θ_n) + w_sel by dsimp only [θ_n]; ring]
      have h1 := torusComplexNorm_add_le (z - θ_n) w_sel
      linarith [hcov2_bd s]
  have hmdet_ge : δ_n ^ ((2 : ℝ) / 75) ≤ m_det := by
    calc δ_n ^ ((2 : ℝ) / 75) ≤ (1 / 8) * m₀ := hdec2_bd s
      _ ≤ (3 / 4) * m₀ := mul_le_mul_of_nonneg_right (by norm_num) hm₀_pos.le
      _ = m_det := rfl
  have hgr_bd : 4 * (1 + cY2 γ τ * δ_s ^ (-(7 : ℝ) / 15)) ^ 2 *
      (1 + ((2 ^ (s + 1) : ℕ) : ℝ) ^ 2 * (4 * stripSupNorm R v + 1) ^ (2 ^ (s + 1)) / m_det) ≤
      δ_n ^ (-(1 : ℝ) / 15) := by
    refine le_trans ?_ (hgreen2_bd s)
    have hcY2_nn : 0 ≤ cY2 γ τ := by
      rw [cY2_def]; exact mul_nonneg zero_le_two (zero_le_one.trans (le_max_left _ _))
    have hden_pos : 0 < (1 / 8) * min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150) :=
      mul_pos (mul_pos (by norm_num) (lt_min one_pos (sq_pos_of_pos hbFar_pos)))
        (Real.rpow_pos_of_pos (hδ_pos s) _)
    have hden : (1 / 8) * min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150) ≤ m_det := by
      dsimp only [m_det, m₀]
      have hm_nn : 0 ≤ min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150) :=
        mul_nonneg (lt_min one_pos (sq_pos_of_pos hbFar_pos)).le
          (Real.rpow_nonneg (hδ_pos s).le _)
      nlinarith
    have hnum_le : (4 * stripSupNorm R v + 1) ^ (2 ^ (s + 1)) ≤
        (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) :=
      pow_le_pow_left₀ (by linarith [stripSupNorm_pos hv]) (by linarith) _
    have hfrac : ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * stripSupNorm R v + 1) ^ (2 ^ (s + 1)) / m_det ≤
        ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * (stripSupNorm R v + 1)) ^ (2 ^ (s + 1)) /
          ((1 / 8) * min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150)) :=
      div_le_div₀ (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [stripSupNorm_pos hv]) _))
        (mul_le_mul_of_nonneg_left hnum_le (sq_nonneg _)) hden_pos hden
    have hc_eq : ((2 ^ (s + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (s + 1) := by push_cast; rfl
    rw [hc_eq]
    have hfac1 : 0 ≤ 4 * (1 + cY2 γ τ * δ_s ^ (-(7 : ℝ) / 15)) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) hfac1
  have hcY2_nn : 0 ≤ cY2 γ τ := by
    rw [cY2_def]; exact mul_nonneg zero_le_two (zero_le_one.trans (le_max_left _ _))
  refine ⟨scalePropD_of_ball_ext_succ (m_det := m_det) hv hφ hW0.le hW_le1 hW0_sob
    (mul_nonneg hcY2_nn (Real.rpow_nonneg (hδ_pos s).le _)) hm_det_pos
    (hθ' ▸ hθn_strip) (hθ' ▸ hθn_im_half) hBt' hA' hABC''.1.P_sub hABC''.1.Btilde_sub
    (hABC''.2.2.A_sub_B.trans hABC''.1.B_sub_Btilde) (hA' ▸ hABC''.2.2.card_le)
    (fun w hw ↦ ⟨(hD2_Y w hw).2.1, (hD2_Y w hw).2.2⟩) hdom_U
    (fun w hw ↦ hθ' ▸ hS_det_D2 w hw) (hθ' ▸ hS_zero_θn)
    (fun z hz ↦ hθ' ▸ extend_from_ball_center_periodic (Bt_next \ A_next) A_next hper ω (v θ₀) ε
      (liftHopping φ) hD2_strip (hcov_c_s (hθ' ▸ hz)))
    (fun θ k hk ↦ ?_) hmdet_ge hgr_bd, ?_⟩
  · refine hθ' ▸ extend_from_ball_center_periodic (Bt_next \ A_next) A_next hper ω (v θ₀) ε
      (liftHopping φ) hD2_strip ?_
    rw [show ((θ + realDotOmega k ω : ℝ) : ℂ) - c_s_c = ((θ + realDotOmega k ω - c_s : ℝ) : ℂ) by
      dsimp only [c_s_c]; push_cast; ring, torusComplexNorm_ofReal]
    have hk_p : k ∈ P_next θ := by rwa [← hP_prev_eq θ, ← hP_eq θ]
    exact (hc_P θ k hk_p).trans (h3_23_bd s)
  · rw [scalePropF_def]; intro θ k hk hmin
    have hδs_lt23 : δ_s < 10 * δ_s ^ ((2 : ℝ) / 3) := by
      have h1 := deltaSeq_lt_two_thirds_rpow (hδ_pos s) (hδ_lt1 s)
      linarith [Real.rpow_pos_of_pos (hδ_pos s) ((2 : ℝ) / 3)]
    have hcum : cumShift H''.l_seq (s + 1) = cumShift H.l_seq s + l_s := by
      rw [cumShift_succ, hl', cumShift_eq_of_agreesUpTo le_rfl hag'']
    rw [hcum] at hk; rw [hθ'] at hmin
    obtain ⟨m_k, hmk⟩ := mem_shiftedLattice_iff_halfVec.mp hk
    have hcl : torusComplexNorm (z₁ - w_sel) ≤ δ_s ^ ((3 : ℝ) / 2) := by
      rw [← torusComplexNorm_neg, neg_sub]; exact (torusComplexNorm_le_norm _).trans hw_sel_close
    have hk_p : k + halfVec l_s ∈ shiftedLattice (cumShift H.l_seq s) :=
      mem_shiftedLattice_iff_halfVec.mpr ⟨m_k + l_s, by
        ext i; simp only [hmk, Pi.add_apply, intToReal_apply, halfVec_apply, Int.cast_add]; ring⟩
    have hk_m : k - halfVec l_s ∈ shiftedLattice (cumShift H.l_seq s) :=
      mem_shiftedLattice_iff_halfVec.mpr ⟨m_k, by
        ext i; simp only [hmk, Pi.sub_apply, Pi.add_apply, halfVec_apply, Int.cast_add]; ring⟩
    have hP_c2 := (hABC''.1.caseC2 hc2'').2.2.1 θ
    rw [Nat.add_sub_cancel, hl', ← (hb θ).2.2.2.2.2.2.1, ← (hb θ).2.2.2.2.2.1] at hP_c2
    rw [hP_c2, Set.mem_ofPred_eq]
    have hPF := hpropF_bd s
    rcases min_lt_iff.mp hmin with hpl | hmn
    · have hlt_δ : torusComplexNorm (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) +
          H.θ_seq s) < δ_s := by
        rw [show (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) + H.θ_seq s) =
            (((θ + realDotOmega k ω : ℝ) : ℂ) + θ_n + (z₁ - w_sel)) + (m_z : ℂ) by
          rw [realDotOmega_add_local]; push_cast; dsimp only [θ_n, c_s_c]
          linear_combination hz1_id, torusComplexNorm_add_int]
        exact propF_shift_lt hcl hpl hPF rfl
      have hlt_s : torusComplexNorm (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) +
          H.θ_seq s) < 10 * δ_s ^ ((2 : ℝ) / 3) := hlt_δ.trans hδs_lt23
      exact Or.inr ⟨hPs.propF θ (k + halfVec l_s) hk_p (min_lt_of_left_lt hlt_s), hlt_δ⟩
    · have hlt_δ : torusComplexNorm (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) -
          H.θ_seq s) < δ_s := by
        rw [show (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) - H.θ_seq s) =
            (((θ + realDotOmega k ω : ℝ) : ℂ) - θ_n - (z₁ - w_sel)) - (m_z : ℂ) by
          rw [show k - halfVec l_s = k + -halfVec l_s by abel, realDotOmega_add_local,
            realDotOmega_neg_local]
          push_cast; dsimp only [θ_n, c_s_c]; linear_combination -hz1_id, torusComplexNorm_sub_int]
        exact propF_shift_lt (by rwa [torusComplexNorm_neg]) hmn hPF (sub_eq_add_neg _ _)
      have hlt_s : torusComplexNorm (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) -
          H.θ_seq s) < 10 * δ_s ^ ((2 : ℝ) / 3) := hlt_δ.trans hδs_lt23
      exact Or.inl ⟨hPs.propF θ (k - halfVec l_s) hk_m (min_lt_of_right_lt hlt_s), hlt_δ⟩

/-- Inductive Step-1 spectral root selection and `ScalePropD`/`ScalePropF` verification in the
proximity regime `(C2)_s` (`s ≥ 1`). -/
theorem step1_ind_caseC2 (hd : 1 ≤ d) {R κ₁ κ₂ τ γ α₁ W : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hτ : 0 < τ) (hγ : 0 < γ) (hα₁ : 0 < α₁)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W)
    (hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W)
    (hWα_sob : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W)
    {ε θ₀ : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2))
    {H : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀) {s : ℕ} (hs : 1 ≤ s)
    (hPrev : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε (v θ₀) τ γ ε₀ α₁ t)
    (hc2 : IsCaseC2At H ω τ γ ε₀ 0 s)
    {l_s : Fin d → ℤ} {B_next Bt_next A_next : Finset (Fin d → ℝ)}
    {P_next : ℝ → Set (Fin d → ℝ)}
    (hA_c2 : A_next = (H.A_tpl s).image (· - halfVec l_s) ∪ (H.A_tpl s).image (· + halfVec l_s))
    (hABC : ∀ θ_n : ℂ, let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
      ScalePropA H' ω τ γ ε₀ (s + 1) ∧ ScalePropB H' ω γ ε₀ (s + 1) ∧
      ScalePropC H' ω γ ε₀ (s + 1))
    (hI : IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ W v) :
    ∃ θ_n : ℂ, let H' := H.updateAt s θ_n l_s B_next Bt_next A_next P_next;
      ScalePropD H' R v ω φ ε (v θ₀) γ ε₀ (s + 1) ∧ ScalePropF H' ω γ ε₀ (s + 1) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, _, _⟩
  have heven : ∀ z ∈ complexStrip R, v (-z) = v z := fun _ hz ↦ hv.even hz
  have hI' := hI
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hI.1.trans_le (min_le_left _ _)
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  let δ_s := deltaSeq γ ε₀ s
  have hδs_lt23 : δ_s < 10 * δ_s ^ ((2 : ℝ) / 3) := by
    have h1 := deltaSeq_lt_two_thirds_rpow (hδ_pos s) (hδ_lt1 s)
    linarith [Real.rpow_pos_of_pos (hδ_pos s) ((2 : ℝ) / 3)]
  have hAct : |(H.θ_seq s).im| < δ_s := by
    obtain ⟨i₀, hi₀, _, _, _⟩ := hc2
    have him := abs_im_le_torusComplexNorm (((0 + realDotOmega i₀ ω : ℝ) : ℂ) + H.θ_seq s)
    simp only [Complex.add_im, Complex.ofReal_im, zero_add] at him
    exact him.trans_lt (by simpa [δ_s] using hi₀.2)
  have hPs := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  have hAct_prev : |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1) :=
    abs_im_prev_lt_of_abs_im_lt hd hγ hω hPs.propA hPs.propF hδs_lt23 hAct
  obtain ⟨_, hW_le1⟩ := eps_mul_W_bounds hε₀ hW0 hε (hδ_lt1 0) hI.2.2.1.1
  let H0 := H.updateAt s 0 l_s B_next Bt_next A_next P_next
  have hag0 := H.agreesUpTo_updateAt s 0 l_s B_next Bt_next A_next P_next
  have hABC0 := hABC 0
  have hb0 := blocks_and_q_eq_of_agreesUpTo le_rfl hag0 ω γ ε₀ 0
  have hc2_0 : IsCaseC2At H0 ω τ γ ε₀ 0 s := by
    rw [isCaseC2At_def, ← hb0.2.2.2.2.2.1, ← hb0.2.2.2.2.2.2.2.2.2]; exact hc2
  have hBt_0 := H.updateAt_Btilde_tpl_self s 0 l_s B_next Bt_next A_next P_next
  have hA_0 := H.updateAt_A_tpl_self s 0 l_s B_next Bt_next A_next P_next
  have hP_0 (θ : ℝ) : H0.P_set θ (s + 1) = P_next θ := H.updateAt_P_set_self _ _ _ _ _ _ _ θ
  have hl_0 : H0.l_seq s = l_s := H.updateAt_l_seq_self _ _ _ _ _ _ _
  have hY_symm : ∀ x, x ∈ Bt_next \ A_next ↔ -x ∈ Bt_next \ A_next := fun x ↦ by
    have h1 := hABC0.1.Btilde_symm x; have h2 := hABC0.2.2.A_symm x
    rw [hBt_0] at h1; rw [hA_0] at h2; simp [h1, h2]
  have hA_symm : ∀ x, x ∈ A_next ↔ -x ∈ A_next := fun x ↦ by
    have h := hABC0.2.2.A_symm x; rwa [hA_0] at h
  have hAn_card : A_next.card ≤ 2 ^ (s + 1) := by have h := hABC0.2.2.card_le; rwa [hA_0] at h
  have hc2_props := hABC0.1.caseC2 (by rwa [Nat.add_sub_cancel])
  rw [Nat.add_sub_cancel, hl_0, (hag0.θ_eq s le_rfl).symm] at hc2_props
  obtain ⟨hl_rad, _, _, ⟨c_s, hc_val, hc_close, hc_P⟩, _, _, _, _⟩ := hc2_props
  let c_s_c : ℂ := (c_s : ℂ)
  have hc_val_c : c_s_c = 0 ∨ c_s_c = 1 / 2 := by
    rcases hc_val with rfl | rfl
    · exact Or.inl (by simp [c_s_c])
    · exact Or.inr (by simp [c_s_c])
  let n_c : ℤ := if c_s = 0 then 0 else 1
  have hn_c : 2 * c_s_c = (n_c : ℂ) := by
    rcases hc_val with rfl | rfl <;> simp [c_s_c, n_c]
  let u_s : ℂ := (realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - c_s_c
  obtain ⟨m_z, _, hz1_norm_eq⟩ := exists_int_shift_mem_ball_of_torusComplexNorm_lt
    (z := u_s) (w := 0) (by simpa only [sub_zero] using hc_close)
  let z₁ : ℂ := u_s - (m_z : ℂ)
  have hz1_norm : ‖z₁‖ < δ_s ^ ((2 : ℝ) / 3) :=
    (by simpa only [z₁, sub_zero] using hz1_norm_eq : ‖z₁‖ = torusComplexNorm u_s).trans_lt hc_close
  have hz1_id : (realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s = c_s_c + z₁ + (m_z : ℂ) := by
    dsimp only [z₁, u_s]; ring
  let ρ₂ : ℝ := δ_s ^ ((5 : ℝ) / 8); let D₂ : Set ℂ := closedBall c_s_c ρ₂
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos (hδ_pos s) _
  have hz1_half : ‖z₁‖ ≤ ρ₂ / 2 := by linarith [hz1_norm, hI.2.2.2.2.2.2.2.1 s]
  have h32_ρ₂ : (3 / 2 : ℝ) * ρ₂ ≤ 1 / 2 := hI.2.2.2.2.2.2.1 s
  have h2ρ₂_lt : 2 * ρ₂ < δ_s ^ ((1 : ℝ) / 2) := hI.2.2.2.2.2.2.2.2.2.2.2.1 s
  have hD2_diff (w : ℂ) (hw : w ∈ D₂) := ind_c2_schur_diff_le hd hv hτ hγ hα₁ hω hφ hW0
    hW0_sob hWα_sob hε₀ hε hθ₀ hH0 hs hPrev hag0 hABC0.1 hABC0.2.2 hc2
    (by rw [hA_0, hl_0, hA_c2]) hI' hc_val
    (by rw [hl_0]; exact hc_close)
    (fun k hk ↦ by simpa using hc_P 0 k hk) hw
  have hD2_Y (w : ℂ) (hw : w ∈ D₂) :
      w ∈ complexStrip R ∧
      IsUnit (blockOpMat (Bt_next \ A_next) v ω (v θ₀) ε (liftHopping φ) w).det ∧
      matZeroNorm (blockOpMat (Bt_next \ A_next) v ω (v θ₀) ε (liftHopping φ) w)⁻¹ ≤
        cY2 γ τ * δ_s ^ (-(7 : ℝ) / 15) := by
    have hd := hD2_diff w hw; rw [hBt_0, hA_0] at hd; exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
  let U_prev : Set ℂ := {w ∈ complexStrip R |
    min (torusComplexNorm (w + H.θ_seq s)) (torusComplexNorm (w - H.θ_seq s)) < δ_s ^ ((1 : ℝ) / 2)}
  have hU_strip : U_prev ⊆ complexStrip R := fun _ hw ↦ hw.1
  have hU_cov : ∀ w ∈ U_prev,
      min (torusComplexNorm (w + H.θ_seq s)) (torusComplexNorm (w - H.θ_seq s)) <
        δ_s ^ ((1 : ℝ) / 2) := fun _ hw ↦ hw.2
  obtain ⟨hSp_anal, hSp_bd, hSp_lb⟩ := schur_model_analytic_and_det_lb hv ω φ ε θ₀ hPs.propD
    hAct_prev hU_strip hU_cov
  let S_prev : ℂ → Matrix (H.A_tpl s) (H.A_tpl s) ℂ := templateSchurMat H v ω φ ε (v θ₀) s
  have hSp_sup : supDiagZeroNorm U_prev S_prev <
      2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l := by
    obtain ⟨dB, _, hsum_lt, _, hdom⟩ := hPs.propD.schur_dom hAct_prev
    have hθs_U : H.θ_seq s ∈ U_prev := ⟨complexStrip_mono (by linarith) hPs.propD.θ_mem,
      min_lt_of_right_lt (by
        simpa [sub_self, torusComplexNorm_zero] using
          Real.rpow_pos_of_pos (hδ_pos s) ((1 : ℝ) / 2))⟩
    have hle : supDiagZeroNorm U_prev S_prev ≤ ∑ u ∈ diffFinset (H.A_tpl s) (H.A_tpl s), dB u := by
      rw [supDiagZeroNorm_def]
      refine Finset.sum_le_sum fun u _ ↦ csSup_le
        ⟨(rectMatDiagSup (S_prev (H.θ_seq s)) u : ℝ), ⟨H.θ_seq s, hθs_U, rfl⟩⟩
        fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ hdom w (hU_cov w hw) u
    exact hle.trans_lt hsum_lt
  have hPs_Bt_symm := hPs.propA.Btilde_symm
  have hPs_A_symm := hPs.propC.A_symm
  have hPs_Y_symm : ∀ x, x ∈ H.Btilde_tpl s \ H.A_tpl s ↔ -x ∈ H.Btilde_tpl s \ H.A_tpl s :=
    fun x ↦ by simp only [Finset.mem_sdiff, hPs_Bt_symm x, hPs_A_symm x]
  have hSp_zero_plus : (S_prev (H.θ_seq s)).det = 0 := hPs.propD.det_zero hAct_prev
  have hSp_zero_neg : (S_prev (-H.θ_seq s)).det = 0 := by
    have hsym := (blockOpMat_two_mul_center_sub_props hPs_Y_symm hPs_A_symm hper heven ω (v θ₀) ε
      (liftHopping φ) (Or.inl rfl) (complexStrip_mono (by linarith) hPs.propD.θ_mem)).2.2.1
    rw [mul_zero, zero_sub] at hsym
    change (S_prev (-H.θ_seq s)).det = (S_prev (H.θ_seq s)).det at hsym
    exact hsym.trans hSp_zero_plus
  have hSp_add_int (z : ℂ) (m : ℤ) : S_prev (z + (m : ℂ)) = S_prev z := by
    dsimp only [S_prev]; rw [templateSchurMat_def, templateSchurMat_def, blockOpMat_add_int _ hper]
  by_cases hl0 : l_s = 0
  · have hhalf0 : halfVec l_s = 0 := by ext i; simp [hl0]
    have hAn_s : A_next = H.A_tpl s := by rw [hA_c2, hhalf0]; simp
    subst hAn_s
    have hdot0 : (realDotOmega (halfVec l_s) ω : ℂ) = 0 := by simp [hhalf0, realDotOmega_def]
    have hD2_sub_U : D₂ ⊆ U_prev := fun w hw ↦ by
      refine ⟨(hD2_Y w hw).1, min_lt_of_right_lt ?_⟩
      have hwn : ‖w - c_s_c‖ ≤ ρ₂ := by simpa [D₂, mem_closedBall, dist_eq_norm] using hw
      have hw_eq : w - H.θ_seq s = (w - c_s_c - z₁) - (m_z : ℂ) := by
        linear_combination hdot0 - hz1_id
      rw [hw_eq, torusComplexNorm_sub_int]
      have hnm : ‖w - c_s_c - z₁‖ ≤ (3 / 2 : ℝ) * ρ₂ :=
        (norm_sub_le _ _).trans (by linarith)
      exact (torusComplexNorm_le_norm _).trans_lt (hnm.trans_lt (by linarith))
    have hMod_zero1 : (S_prev (c_s_c + z₁)).det = 0 := by
      rw [show c_s_c + z₁ = H.θ_seq s + ((-m_z : ℤ) : ℂ) by
        rw [Int.cast_neg]; linear_combination hdot0 - hz1_id,
        hSp_add_int, hSp_zero_plus]
    have hMod_zero2 : (S_prev (c_s_c - z₁)).det = 0 := by
      rw [show c_s_c - z₁ = -H.θ_seq s + ((n_c + m_z : ℤ) : ℂ) by
        rw [Int.cast_add, ← hn_c]; linear_combination hz1_id - hdot0,
        hSp_add_int, hSp_zero_neg]
    have hMod_sym : ∀ z ∈ ball c_s_c ρ₂, (S_prev (2 * c_s_c - z)).det = (S_prev z).det :=
      fun z hz ↦ (blockOpMat_two_mul_center_sub_props hPs_Y_symm hPs_A_symm hper heven ω (v θ₀) ε
        (liftHopping φ) hc_val_c ((hD2_Y z (ball_subset_closedBall hz)).1)).2.2.1
    have hMod_lb : ∀ z ∈ D₂,
        min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150) * ‖(z - c_s_c - z₁) * (z - c_s_c + z₁)‖ ≤
          ‖(S_prev z).det‖ := fun z hz ↦ by
      have hzn : ‖z - c_s_c‖ ≤ ρ₂ := by simpa [D₂, mem_closedBall, dist_eq_norm] using hz
      have hm_eq : torusComplexNorm (z - H.θ_seq s) = ‖z - c_s_c - z₁‖ := by
        rw [show z - H.θ_seq s = (z - c_s_c - z₁) - (m_z : ℂ) by
          linear_combination hdot0 - hz1_id, torusComplexNorm_sub_int]
        exact torusComplexNorm_eq_norm_of_abs_re_le_half
          ((Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith)))
      have hp_eq : torusComplexNorm (z + H.θ_seq s) = ‖z - c_s_c + z₁‖ := by
        rw [show z + H.θ_seq s = (z - c_s_c + z₁) + ((n_c + m_z : ℤ) : ℂ) by
          rw [Int.cast_add, ← hn_c]; linear_combination hz1_id - hdot0,
          torusComplexNorm_add_int]
        exact torusComplexNorm_eq_norm_of_abs_re_le_half
          ((Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by linarith)))
      have hlb := hSp_lb z (hD2_sub_U hz)
      rw [hm_eq, hp_eq, mul_assoc (δ_s ^ ((2 : ℝ) / 75)), ← norm_mul] at hlb
      have hpow : δ_s ^ ((38 : ℝ) / 150) ≤ δ_s ^ ((2 : ℝ) / 75) :=
        Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num)
      have hm_le : min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150) ≤ δ_s ^ ((2 : ℝ) / 75) :=
        (mul_le_of_le_one_left (Real.rpow_nonneg (hδ_pos s).le _) (min_le_left _ _)).trans hpow
      exact (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)).trans hlb
    have hMod_sup : supDiagZeroNorm D₂ S_prev <
        2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l := by
      have hc_mem : c_s_c ∈ D₂ := mem_closedBall_self hρ₂_pos.le
      refine lt_of_le_of_lt ?_ hSp_sup
      rw [supDiagZeroNorm_def, supDiagZeroNorm_def]
      refine Finset.sum_le_sum fun u hu ↦ csSup_le
        ⟨(rectMatDiagSup (S_prev c_s_c) u : ℝ), ⟨c_s_c, hc_mem, rfl⟩⟩
        fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ le_csSup ⟨4 * stripSupNorm R v, ?_⟩
          ⟨w, hD2_sub_U hw, rfl⟩
      rintro _ ⟨w', hw', rfl⟩
      exact (by rw [rectMatZeroNorm_def]
                exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hu :
        (rectMatDiagSup (S_prev w') u : ℝ) ≤ rectMatZeroNorm (S_prev w')).trans (hSp_bd w' hw')
    have hMod_diff (z : ℂ) (hz : z ∈ D₂) :
        (∀ u, (rectMatDiagSup (schurComplement (blockOpMat ((Bt_next \ H.A_tpl s) ∪ H.A_tpl s)
          v ω (v θ₀) ε (liftHopping φ) z) - S_prev z) u : ℝ) ≤ δ_s ^ (5 : ℝ)) ∧
        matZeroNorm (schurComplement (blockOpMat ((Bt_next \ H.A_tpl s) ∪ H.A_tpl s)
          v ω (v θ₀) ε (liftHopping φ) z) - S_prev z) ≤
          ((H.A_tpl s).card : ℝ) ^ 2 * δ_s ^ (5 : ℝ) := by
      have hd := (hD2_diff z hz).2.2.2.1 (by rwa [hl_0])
      rwa [hBt_0, hA_0] at hd
    exact step1_ind_caseC2_from_model hv hγ hφ hW0 hW0_sob hε₀ hW_le1 hs hPrev hc2
      hAn_card hY_symm hA_symm hABC hI' hc_val hz1_norm hz1_id
      (fun θ k hk ↦ hc_P θ k (hP_0 θ ▸ hk)) hD2_Y S_prev (hSp_anal.mono hD2_sub_U)
      hMod_zero1 hMod_zero2 hMod_sym hMod_lb (fun z hz ↦ hSp_bd z (hD2_sub_U hz)) hMod_sup
      hMod_diff hγ_le1
  · let Am_r := (H.A_tpl s).image (· + (-halfVec l_s))
    let Ap_r := (H.A_tpl s).image (· + halfVec l_s)
    have hAn_union : A_next = Am_r ∪ Ap_r := by
      dsimp only [Am_r, Ap_r]; rw [hA_c2]; simp only [sub_eq_add_neg]
    subst hAn_union
    have hdisj_A : Disjoint Am_r Ap_r := by
      have htmp := (hD2_diff c_s_c (mem_closedBall_self hρ₂_pos.le)).2.2.2.2
      dsimp only at htmp; rw [hl_0] at htmp
      exact (htmp hl0).1
    let w_m : ℂ → ℂ := fun z ↦ z + (realDotOmega (-halfVec l_s) ω : ℂ)
    let w_p : ℂ → ℂ := fun z ↦ z + (realDotOmega (halfVec l_s) ω : ℂ)
    have hwm_wp_mem (z : ℂ) (hz : z ∈ D₂) : w_m z ∈ U_prev ∧ w_p z ∈ U_prev := by
      have hz_strip := (hD2_Y z hz).1
      have hzn : ‖z - c_s_c‖ ≤ ρ₂ := by simpa [D₂, mem_closedBall, dist_eq_norm] using hz
      have hm_strip : w_m z ∈ complexStrip R := by
        simpa [w_m, mem_complexStrip] using mem_complexStrip.mp hz_strip
      have hp_strip : w_p z ∈ complexStrip R := by
        simpa [w_p, mem_complexStrip] using mem_complexStrip.mp hz_strip
      have hm_u : torusComplexNorm (w_m z - H.θ_seq s) < δ_s ^ ((1 : ℝ) / 2) := by
        rw [show w_m z - H.θ_seq s = (z - c_s_c - z₁) - (m_z : ℂ) by
          dsimp only [w_m]; rw [realDotOmega_neg_local, Complex.ofReal_neg]
          linear_combination -hz1_id, torusComplexNorm_sub_int]
        have h1 : ‖z - c_s_c - z₁‖ ≤ (3 / 2 : ℝ) * ρ₂ := (norm_sub_le _ _).trans (by linarith)
        exact (torusComplexNorm_le_norm _).trans_lt (h1.trans_lt (by linarith))
      have hp_u : torusComplexNorm (w_p z + H.θ_seq s) < δ_s ^ ((1 : ℝ) / 2) := by
        rw [show w_p z + H.θ_seq s = (z - c_s_c + z₁) + ((n_c + m_z : ℤ) : ℂ) by
          dsimp only [w_p]; rw [Int.cast_add, ← hn_c]; linear_combination hz1_id,
          torusComplexNorm_add_int]
        have h1 : ‖z - c_s_c + z₁‖ ≤ (3 / 2 : ℝ) * ρ₂ := (norm_add_le _ _).trans (by linarith)
        exact (torusComplexNorm_le_norm _).trans_lt (h1.trans_lt (by linarith))
      exact ⟨⟨hm_strip, min_lt_of_right_lt hm_u⟩, ⟨hp_strip, min_lt_of_left_lt hp_u⟩⟩
    let S_model : ℂ → Matrix (↥(Am_r ∪ Ap_r)) (↥(Am_r ∪ Ap_r)) ℂ := fun z ↦
      unionFromBlocks hdisj_A
        ((S_prev (w_m z)).submatrix (realTranslateEquiv (-halfVec l_s) (H.A_tpl s))
          (realTranslateEquiv (-halfVec l_s) (H.A_tpl s)))
        0 0
        ((S_prev (w_p z)).submatrix (realTranslateEquiv (halfVec l_s) (H.A_tpl s))
          (realTranslateEquiv (halfVec l_s) (H.A_tpl s)))
    have hSmod_det (z : ℂ) : (S_model z).det = (S_prev (w_m z)).det * (S_prev (w_p z)).det := by
      dsimp only [S_model]
      rw [det_unionFromBlocks_directSum, Matrix.det_submatrix_equiv_self,
        Matrix.det_submatrix_equiv_self]
    have hwm_anal : AnalyticOnNhd ℂ w_m D₂ := fun _ _ ↦ analyticAt_id.add analyticAt_const
    have hwp_anal : AnalyticOnNhd ℂ w_p D₂ := fun _ _ ↦ analyticAt_id.add analyticAt_const
    have hMod_anal : AnalyticOnNhd ℂ (fun z ↦ (S_model z).det) D₂ := by
      have hfun : (fun z ↦ (S_model z).det) =
          fun z ↦ (S_prev (w_m z)).det * (S_prev (w_p z)).det := funext hSmod_det
      rw [hfun]
      exact (hSp_anal.comp hwm_anal fun z hz ↦ (hwm_wp_mem z hz).1).mul
        (hSp_anal.comp hwp_anal fun z hz ↦ (hwm_wp_mem z hz).2)
    have hMod_zero1 : (S_model (c_s_c + z₁)).det = 0 := by
      rw [hSmod_det, show w_m (c_s_c + z₁) = H.θ_seq s + ((-m_z : ℤ) : ℂ) by
        dsimp only [w_m]; rw [realDotOmega_neg_local, Complex.ofReal_neg, Int.cast_neg]
        linear_combination hz1_id, hSp_add_int, hSp_zero_plus, zero_mul]
    have hMod_zero2 : (S_model (c_s_c - z₁)).det = 0 := by
      rw [hSmod_det, show w_p (c_s_c - z₁) = -H.θ_seq s + ((n_c + m_z : ℤ) : ℂ) by
        dsimp only [w_p]; rw [Int.cast_add, ← hn_c]; linear_combination -hz1_id,
        hSp_add_int, hSp_zero_neg, mul_zero]
    have hMod_sym : ∀ z ∈ ball c_s_c ρ₂, (S_model (2 * c_s_c - z)).det = (S_model z).det := by
      intro z hz
      have hwmp := hwm_wp_mem z (ball_subset_closedBall hz)
      have hsym_m := (blockOpMat_two_mul_center_sub_props hPs_Y_symm hPs_A_symm hper heven ω
        (v θ₀) ε (liftHopping φ) hc_val_c hwmp.2.1).2.2.1
      have hsym_p := (blockOpMat_two_mul_center_sub_props hPs_Y_symm hPs_A_symm hper heven ω
        (v θ₀) ε (liftHopping φ) hc_val_c hwmp.1.1).2.2.1
      change (S_prev (2 * c_s_c - w_p z)).det = (S_prev (w_p z)).det at hsym_m
      change (S_prev (2 * c_s_c - w_m z)).det = (S_prev (w_m z)).det at hsym_p
      have heq1 : w_m (2 * c_s_c - z) = 2 * c_s_c - w_p z := by
        dsimp only [w_m, w_p]; rw [realDotOmega_neg_local, Complex.ofReal_neg]; ring
      have heq2 : w_p (2 * c_s_c - z) = 2 * c_s_c - w_m z := by
        dsimp only [w_m, w_p]; rw [realDotOmega_neg_local, Complex.ofReal_neg]; ring
      rw [hSmod_det, hSmod_det, heq1, heq2, hsym_m, hsym_p, mul_comm]
    have hMod_lb : ∀ z ∈ D₂,
        min 1 (bFar γ τ ^ 2) * δ_s ^ ((38 : ℝ) / 150) * ‖(z - c_s_c - z₁) * (z - c_s_c + z₁)‖ ≤
          ‖(S_model z).det‖ := fun z hz ↦ by
      have hwmp := hwm_wp_mem z hz
      have hzn : ‖z - c_s_c‖ ≤ ρ₂ := by simpa [D₂, mem_closedBall, dist_eq_norm] using hz
      have hlb_m := hSp_lb (w_m z) hwmp.1
      have hlb_p := hSp_lb (w_p z) hwmp.2
      have hwm_m : torusComplexNorm (w_m z - H.θ_seq s) = ‖z - c_s_c - z₁‖ := by
        rw [show w_m z - H.θ_seq s = (z - c_s_c - z₁) - (m_z : ℂ) by
          dsimp only [w_m]; rw [realDotOmega_neg_local, Complex.ofReal_neg]
          linear_combination -hz1_id, torusComplexNorm_sub_int]
        exact torusComplexNorm_eq_norm_of_abs_re_le_half
          ((Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (by linarith)))
      have hwp_p : torusComplexNorm (w_p z + H.θ_seq s) = ‖z - c_s_c + z₁‖ := by
        rw [show w_p z + H.θ_seq s = (z - c_s_c + z₁) + ((n_c + m_z : ℤ) : ℂ) by
          dsimp only [w_p]; rw [Int.cast_add, ← hn_c]; linear_combination hz1_id,
          torusComplexNorm_add_int]
        exact torusComplexNorm_eq_norm_of_abs_re_le_half
          ((Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by linarith)))
      have hdot_2half : (dotOmega l_s ω : ℂ) = 2 * (realDotOmega (halfVec l_s) ω : ℂ) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]; congr 1
        simp only [dotOmega_def, realDotOmega_def, halfVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hdio_f := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s
      have hwm_p : bFar γ τ * δ_s ^ ((1 : ℝ) / 10) ≤ torusComplexNorm (w_m z + H.θ_seq s) := by
        rw [show w_m z + H.θ_seq s =
            ((dotOmega (-l_s) ω : ℂ) + (z - c_s_c + z₁)) + ((n_c + m_z : ℤ) : ℂ) by
          dsimp only [w_m]; rw [dotOmega_neg, realDotOmega_neg_local, Complex.ofReal_neg,
            Complex.ofReal_neg, hdot_2half, Int.cast_add, ← hn_c]; linear_combination hz1_id,
          torusComplexNorm_add_int]
        exact dio_ball_lb hτ hγ hω (neg_ne_zero.mpr hl0) (by rwa [norm_neg]) hdio_f.1 hdio_f.2
          ((torusComplexNorm_le_norm _).trans ((norm_add_le _ _).trans (by linarith)))
      have hwp_m : bFar γ τ * δ_s ^ ((1 : ℝ) / 10) ≤ torusComplexNorm (w_p z - H.θ_seq s) := by
        rw [show w_p z - H.θ_seq s =
            ((dotOmega l_s ω : ℂ) + (z - c_s_c - z₁)) - (m_z : ℂ) by
          dsimp only [w_p]; rw [hdot_2half]; linear_combination -hz1_id, torusComplexNorm_sub_int]
        exact dio_ball_lb hτ hγ hω hl0 hl_rad hdio_f.1 hdio_f.2
          ((torusComplexNorm_le_norm _).trans ((norm_sub_le _ _).trans (by linarith)))
      have hbf_pos : 0 < bFar γ τ := by rw [bFar_def]; positivity
      have hm_le : (bFar γ τ * δ_s ^ ((19 : ℝ) / 150)) * ‖z - c_s_c - z₁‖ ≤
          ‖(S_prev (w_m z)).det‖ := by
        rw [hwm_m] at hlb_m
        have h1 : δ_s ^ ((2 : ℝ) / 75) * ‖z - c_s_c - z₁‖ * (bFar γ τ * δ_s ^ ((1 : ℝ) / 10)) ≤
            ‖(S_prev (w_m z)).det‖ :=
          (mul_le_mul_of_nonneg_left hwm_p
            (mul_nonneg (Real.rpow_nonneg (hδ_pos s).le _) (norm_nonneg _))).trans hlb_m
        refine (le_of_eq ?_).trans h1
        rw [show (19 : ℝ) / 150 = (2 : ℝ) / 75 + (1 : ℝ) / 10 by norm_num,
          Real.rpow_add (hδ_pos s)]; ring
      have hp_le : (bFar γ τ * δ_s ^ ((19 : ℝ) / 150)) * ‖z - c_s_c + z₁‖ ≤
          ‖(S_prev (w_p z)).det‖ := by
        rw [hwp_p] at hlb_p
        have h1 : δ_s ^ ((2 : ℝ) / 75) * (bFar γ τ * δ_s ^ ((1 : ℝ) / 10)) * ‖z - c_s_c + z₁‖ ≤
            ‖(S_prev (w_p z)).det‖ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwp_m
            (Real.rpow_nonneg (hδ_pos s).le _)) (norm_nonneg _)).trans hlb_p
        refine (le_of_eq ?_).trans h1
        rw [show (19 : ℝ) / 150 = (2 : ℝ) / 75 + (1 : ℝ) / 10 by norm_num,
          Real.rpow_add (hδ_pos s)]; ring
      rw [hSmod_det, norm_mul (S_prev (w_m z)).det]
      have hp_nn : 0 ≤ bFar γ τ * δ_s ^ ((19 : ℝ) / 150) * ‖z - c_s_c + z₁‖ :=
        mul_nonneg (mul_nonneg hbf_pos.le (Real.rpow_nonneg (hδ_pos s).le _)) (norm_nonneg _)
      have hprod := mul_le_mul hm_le hp_le hp_nn (norm_nonneg _)
      have hprod_eq : (bFar γ τ * δ_s ^ ((19 : ℝ) / 150) * ‖z - c_s_c - z₁‖) *
            (bFar γ τ * δ_s ^ ((19 : ℝ) / 150) * ‖z - c_s_c + z₁‖) =
          bFar γ τ ^ 2 * δ_s ^ ((38 : ℝ) / 150) * ‖(z - c_s_c - z₁) * (z - c_s_c + z₁)‖ := by
        rw [norm_mul, show (38 : ℝ) / 150 = (19 : ℝ) / 150 + (19 : ℝ) / 150 by norm_num,
          Real.rpow_add (hδ_pos s)]; ring
      rw [hprod_eq] at hprod
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right 1 (bFar γ τ ^ 2))
        (Real.rpow_nonneg (hδ_pos s).le _)) (norm_nonneg _)).trans hprod
    have hMod_sup_and_bd := supDiagZeroNorm_directSum_translate_le (halfVec l_s) (H.A_tpl s)
      hdisj_A (U₁ := D₂) (U₂ := U_prev) (S := S_prev) (ω := ω) (B := 4 * stripSupNorm R v)
      hSp_bd (fun z hz ↦ hwm_wp_mem z hz)
    have hsup_lt4v : supDiagZeroNorm U_prev S_prev < 4 * stripSupNorm R v := by
      have h2rat : 2 ≤ γ / deltaSeq γ ε₀ 0 := by
        have h1 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
        have hmin1 : min 1 (bFar γ τ ^ 2) * (deltaSeq γ ε₀ 0) ^ ((38 : ℝ) / 150) ≤
            (deltaSeq γ ε₀ 0) ^ ((2 : ℝ) / 75) :=
          (mul_le_of_le_one_left (Real.rpow_nonneg (hδ_pos 0).le _) (min_le_left _ _)).trans
            (Real.rpow_le_rpow_of_exponent_ge (hδ_pos 0) (hδ_lt1 0).le (by norm_num))
        exact two_le_ratio_delta0_of_rpow_le hγ hε₀
          (h1.trans (mul_le_mul_of_nonneg_left hmin1 (by norm_num)))
      have hsum_s := sum_deltaSeq_le_two_mul hγ hε₀ h2rat s
      linarith [hI.2.2.1.2, hδ_pos 0]
    have hMod_diff (z : ℂ) (hz : z ∈ D₂) :
        (∀ u, (rectMatDiagSup (schurComplement (blockOpMat ((Bt_next \ (Am_r ∪ Ap_r)) ∪
          (Am_r ∪ Ap_r)) v ω (v θ₀) ε (liftHopping φ) z) - S_model z) u : ℝ) ≤ δ_s ^ (5 : ℝ)) ∧
        matZeroNorm (schurComplement (blockOpMat ((Bt_next \ (Am_r ∪ Ap_r)) ∪ (Am_r ∪ Ap_r))
          v ω (v θ₀) ε (liftHopping φ) z) - S_model z) ≤
          ((Am_r ∪ Ap_r).card : ℝ) ^ 2 * δ_s ^ (5 : ℝ) := by
      have h2 := (hD2_diff z hz).2.2.2.2
      dsimp only at h2
      rw [hl_0, hBt_0] at h2
      obtain ⟨hdisj_A', hdiff'⟩ := h2 hl0
      have hXm : schurComplement (blockOpMat ((H.Btilde_tpl s \ H.A_tpl s).image (· + (-halfVec
          l_s)) ∪ Am_r) v ω (v θ₀) ε (liftHopping φ) z) =
          (S_prev (w_m z)).submatrix (realTranslateEquiv (-halfVec l_s) (H.A_tpl s))
            (realTranslateEquiv (-halfVec l_s) (H.A_tpl s)) :=
        (schurComplement_blockOpMat_translate (-halfVec l_s) (H.Btilde_tpl s \ H.A_tpl s)
          (H.A_tpl s) v ω (v θ₀) ε (liftHopping φ) z).2
      have hXp : schurComplement (blockOpMat ((H.Btilde_tpl s \ H.A_tpl s).image (· + halfVec l_s)
          ∪ Ap_r) v ω (v θ₀) ε (liftHopping φ) z) =
          (S_prev (w_p z)).submatrix (realTranslateEquiv (halfVec l_s) (H.A_tpl s))
            (realTranslateEquiv (halfVec l_s) (H.A_tpl s)) :=
        (schurComplement_blockOpMat_translate (halfVec l_s) (H.Btilde_tpl s \ H.A_tpl s)
          (H.A_tpl s) v ω (v θ₀) ε (liftHopping φ) z).2
      rwa [hXm, hXp] at hdiff'
    exact step1_ind_caseC2_from_model hv hγ hφ hW0 hW0_sob hε₀ hW_le1 hs hPrev hc2
      hAn_card hY_symm hA_symm hABC hI' hc_val hz1_norm hz1_id
      (fun θ k hk ↦ hc_P θ k (hP_0 θ ▸ hk)) hD2_Y S_model hMod_anal
      hMod_zero1 hMod_zero2 hMod_sym hMod_lb
      (fun z hz ↦ (hMod_sup_and_bd.2 z hz).trans hsup_lt4v.le)
      (hMod_sup_and_bd.1.trans_lt hSp_sup) hMod_diff hγ_le1

end Step1IndC2Section

end Papers.arxiv_2408_01913
