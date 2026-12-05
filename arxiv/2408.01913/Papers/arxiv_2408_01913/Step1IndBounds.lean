module

public import Papers.arxiv_2408_01913.Step1IndPack

/-!
# Inductive Step-1 Resolvent Bounds and Schur Perturbation Estimates

Proves the `(s - 1)`-good and `s`-good finite-volume Green's function bounds, complex-phase
stability estimates, collar separation bounds, and single-block / two-block direct-sum Schur
perturbation estimates `< δ_s^5` required for the inductive Step 1 (`s → s + 1`, `s ≥ 1`) in
`arXiv:2408.01913v1` (`ShiWen-manuscript.tex`, Section 4.3 Step 1, lines 1621–2292).

## Main declarations

- `abs_im_prev_lt_of_abs_im_lt`: active root `|Im θ_s| < δ_s` implies `|Im θ_{s-1}| < δ_{s-1}`.
- `ind_good_X_bound`: `(s - 1)`-good Green's function bounds on `Ω̃_p^s \ A_p^s`.
- `ind_c1_schur_diff_le`: single-block Schur-complement difference `< δ_s^5` in `(C1)_s`.
- `ind_c2_schur_diff_le`: two-block direct-sum Schur-complement difference `< δ_s^5` in `(C2)_s`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section Step1IndBoundsSection

variable {d : ℕ}

/-- Active root propagation: if `(a)_s` and `(f)_s` hold, and `|(H.θ_seq s).im| < δ_s`,
then `|(H.θ_seq (s - 1)).im| < δ_{s-1}`. -/
theorem abs_im_prev_lt_of_abs_im_lt (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ}
    {τ γ ε₀ : ℝ} (hγ : 0 < γ) (hω : IsDiophantine τ γ ω) {s : ℕ}
    (hA : ScalePropA H ω τ γ ε₀ s) (hF : ScalePropF H ω γ ε₀ s)
    (hδs : deltaSeq γ ε₀ s < 10 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))
    (hAct : |(H.θ_seq s).im| < deltaSeq γ ε₀ s) :
    |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1) := by
  by_contra hge; push Not at hge
  obtain ⟨hQp_emp, _, hQ_emp⟩ := qSet_eq_empty_of_deltaSeq_le_abs_im (H := H) (ω := ω) hge 0
  have hc1 : IsCaseC1At H ω τ γ ε₀ 0 (s - 1) := by
    rw [isCaseC1At_def, hQp_emp]; intro i hi; exact absurd hi (Set.notMem_empty i)
  have hP_emp : H.P_set 0 s = ∅ := ((hA.caseC1 hc1).2.1 0).trans hQ_emp
  obtain ⟨k, hk⟩ := exists_mem_resonantSet_of_abs_im_lt hd hγ hω (cumShift H.l_seq s) 0
    (H.θ_seq s) hAct
  rw [mem_resonantSet] at hk
  have hkP := hF 0 k hk.1 (min_lt_of_left_lt (hk.2.trans hδs))
  rw [hP_emp] at hkP; exact Set.notMem_empty k hkP

private lemma pred_inv_rpow_le {γ ε₀ : ℝ} (hγ : 0 < γ) (hγ_le1 : γ ≤ 1) (hε₀ : 0 < ε₀)
    {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : 0 ≤ p) :
    (deltaSeq γ ε₀ (s - 1)) ^ (-p) ≤ γ ^ (-p) * (deltaSeq γ ε₀ s) ^ (-p / 30) := by
  have hd_prev := deltaSeq_pos hγ hε₀ (s - 1)
  have hd_cur := deltaSeq_pos hγ hε₀ s
  have hrec : deltaSeq γ ε₀ s = γ * (deltaSeq γ ε₀ (s - 1) / γ) ^ (30 : ℕ) := by
    simpa [show s - 1 + 1 = s by omega] using deltaSeq_succ γ ε₀ (s - 1)
  have h1 : deltaSeq γ ε₀ s / γ = (deltaSeq γ ε₀ (s - 1) / γ) ^ (30 : ℕ) := by
    rw [hrec, mul_div_cancel_left₀ _ hγ.ne']
  have h2 : (deltaSeq γ ε₀ s / γ) ^ (-p / 30) = (deltaSeq γ ε₀ (s - 1) / γ) ^ (-p) := by
    rw [h1, ← Real.rpow_natCast _ 30, ← Real.rpow_mul (div_pos hd_prev hγ).le]; congr 1; ring
  have h3 : (deltaSeq γ ε₀ (s - 1)) ^ (-p) =
      γ ^ (-p) * (deltaSeq γ ε₀ s / γ) ^ (-p / 30) := by
    rw [h2, Real.div_rpow hd_prev.le hγ.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hγ _).ne']
  rw [h3, Real.div_rpow hd_cur.le hγ.le, div_eq_mul_inv]
  have hinv_le1 : ((γ ^ (-p / 30))⁻¹) ≤ 1 := by
    rw [show (-p / 30 : ℝ) = -(p / 30) by ring, Real.rpow_neg hγ.le, inv_inv]
    exact Real.rpow_le_one hγ.le hγ_le1 (by positivity)
  nlinarith [mul_nonneg (Real.rpow_nonneg hγ.le (-p)) (Real.rpow_nonneg hd_cur.le (-p / 30))]

/-- Uniform `(s - 1)`-good `0`- and `α₁`-Sobolev bounds on `X_p = Ω̃_p^s \ A_p^s` (`p ∈ P_s(0)`)
perturbed to any complex `w` with `torusComplexNorm w ≤ 4 * δ_s^(5/8)` and `|w.im| < R`. -/
theorem ind_good_X_bound (hd : 1 ≤ d) {R κ₁ κ₂ τ γ α₁ W : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hτ : 0 < τ) (hγ : 0 < γ) (hα₁ : 0 < α₁)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {φ : (Fin d → ℤ) → ℂ} (hW0 : 0 < W)
    (hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W)
    (hWα_sob : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W)
    {ε θ₀ : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2))
    {H : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀) {s : ℕ} (hs : 1 ≤ s)
    (hPrev : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε (v θ₀) τ γ ε₀ α₁ t)
    (hI : IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ W v) {p : Fin d → ℝ} (hp : p ∈ H.P_set 0 s)
    {w : ℂ} (hw_strip : w ∈ complexStrip R)
    (hw_norm : torusComplexNorm w ≤ 4 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8)) :
    let X_p := omegaTildeBlock H s p \ coreBlock H s p
    let BX0 := 2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)
    let BXα := (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
      (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3)
    IsInvertibleOn (X_p : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w (v θ₀)) ∧
      sobolevNorm 0 (greenOp (X_p : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w (v θ₀))) ≤
        ENNReal.ofReal BX0 ∧
      sobolevNorm α₁ (greenOp (X_p : Set (Fin d → ℤ)) (shiftedOp v ω φ ε w (v θ₀))) ≤
        ENNReal.ofReal BXα := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, hκ₁, hκ₂, _, _, _⟩
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hI.1.trans_le (min_le_left _ _)
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  have hPs := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  let X_p := omegaTildeBlock H s p \ coreBlock H s p
  have hX_good := hPs.propC.sdiff_good 0 p hp
  let B0_raw := cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)
  let Bα_raw := cXα κ₁ α₁ * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) *
    (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3)
  have hcX0_ge1 : 1 ≤ cX0 κ₁ := le_max_left _ _
  have hcXα_pos : 0 < cXα κ₁ α₁ := by
    rw [cXα_def]; exact mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (by positivity)
  have hB0_pos : 0 < B0_raw :=
    mul_pos (lt_of_lt_of_le one_pos hcX0_ge1) (Real.rpow_pos_of_pos (hδ_pos (s - 1)) _)
  have hraw : IsInvertibleOn (X_p : Set (Fin d → ℤ)) (shiftedOp v ω φ ε 0 (v θ₀)) ∧
      sobolevNorm 0 (greenOp (X_p : Set (Fin d → ℤ)) (shiftedOp v ω φ ε 0 (v θ₀))) ≤
        ENNReal.ofReal B0_raw ∧
      sobolevNorm α₁ (greenOp (X_p : Set (Fin d → ℤ)) (shiftedOp v ω φ ε 0 (v θ₀))) ≤
        ENNReal.ofReal Bα_raw := by
    rcases eq_or_lt_of_le hs with rfl | hs_gt1
    · simp only [Nat.sub_self] at hX_good B0_raw Bα_raw ⊢
      have hzg : zeroGoodSet ω (0 : ℂ) θ₀ (deltaSeq γ ε₀ 0) (X_p : Set (Fin d → ℤ)) := by
        simpa [hH0] using (isGoodAtScale_zero_iff_zeroGoodSet H ω γ ε₀ 0 X_p).mp hX_good
      have h0_mem : (0 : ℂ) ∈ complexStrip (R / 2) := ofReal_mem_complexStrip (by linarith) 0
      obtain ⟨hε_W, _⟩ := eps_mul_W_bounds hε₀ hW0 hε (hδ_lt1 0) hI.2.2.1.1
      have hsm_α : 2 * tameConst 2 α₁ * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W ≤ 1 / 2 := by
        calc 2 * tameConst 2 α₁ * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W
            = 2 * tameConst 2 α₁ * (‖ε‖ * W) * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by ring
          _ ≤ 2 * tameConst 2 α₁ * ((deltaSeq γ ε₀ 0) ^ (30 : ℕ) * W) * κ₁⁻¹ *
                (deltaSeq γ ε₀ 0)⁻¹ ^ 2 := by
              gcongr; exact mul_nonneg zero_le_two (tameConst_pos (by omega) α₁).le
          _ ≤ 1 / 2 := hI.2.2.2.1
      have hsm_0 : 2 * tameConst 2 0 * ‖ε‖ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2 * W ≤ 1 / 2 := by
        have ht0 : tameConst 2 0 ≤ tameConst 2 α₁ := tameConst_mono_right 2 (by omega) hα₁.le
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht0 zero_le_two) (norm_nonneg _))
          (inv_nonneg.mpr hκ₁.le)) (by positivity)) hW0.le).trans hsm_α
      obtain ⟨hinv0, hbd0⟩ := sobolevNorm_greenOp_zeroGood_le hv le_rfl h0_mem hθ₀ (hδ_pos 0)
        hW0.le hW0_sob hsm_0 hzg
      obtain ⟨_, hbdα⟩ := sobolevNorm_greenOp_zeroGood_le hv hα₁.le h0_mem hθ₀ (hδ_pos 0)
        hW0.le hWα_sob hsm_α hzg
      have hd0_inv2_le1 : (deltaSeq γ ε₀ 0)⁻¹ ^ 2 ≤ (deltaSeq γ ε₀ 0) ^ (-(32 : ℝ) / 15) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hδ_pos 0).le]
        exact Real.rpow_le_rpow_of_exponent_ge (hδ_pos 0) (hδ_lt1 0).le (by norm_num)
      have hd0_inv2_le2 : (deltaSeq γ ε₀ 0)⁻¹ ^ 2 ≤ (deltaSeq γ ε₀ 0) ^ (-(14 : ℝ) / 3) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hδ_pos 0).le]
        exact Real.rpow_le_rpow_of_exponent_ge (hδ_pos 0) (hδ_lt1 0).le (by norm_num)
      refine ⟨hinv0, hbd0.trans (ENNReal.ofReal_le_ofReal ?_),
        hbdα.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · dsimp only [B0_raw]; rw [cX0_def]
        exact mul_le_mul (le_max_right _ _) hd0_inv2_le1 (by positivity) (by positivity)
      · dsimp only [Bα_raw]; rw [cXα_def]
        rw [scaleN_zero, Nat.cast_one, Real.one_rpow, mul_one]
        have h201 : (1 : ℝ) ≤ (201 : ℝ) ^ α₁ := Real.one_le_rpow (by norm_num) hα₁.le
        have hm1 : 0 ≤ max 1 (zeroGoodConst α₁ * κ₁⁻¹) := zero_le_one.trans (le_max_left _ _)
        calc zeroGoodConst α₁ * κ₁⁻¹ * (deltaSeq γ ε₀ 0)⁻¹ ^ 2
            ≤ (max 1 (zeroGoodConst α₁ * κ₁⁻¹) * 1) * (deltaSeq γ ε₀ 0) ^ (-(14 : ℝ) / 3) := by
              rw [mul_one]; exact mul_le_mul (le_max_right _ _) hd0_inv2_le2 (by positivity)
                (by positivity)
          _ ≤ max 1 (zeroGoodConst α₁ * κ₁⁻¹) * (201 : ℝ) ^ α₁ *
                (deltaSeq γ ε₀ 0) ^ (-(14 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right
                (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h201 hm1)
                (Real.rpow_nonneg (hδ_pos 0).le _)
    · have hPprev := hPrev (s - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨hinv, _, hbd0, hbdα⟩ := hPprev.propE.good_set 0 X_p hX_good
      have hgeom := block_geom_uniform hd hτ hγ hε₀ hδ0_γ hI.2.1 (by omega : 1 ≤ s - 1)
        hPprev.propA
      have hz_le : (zetaSeq H (s - 1)) ^ α₁ ≤
          (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) := by
        calc (zetaSeq H (s - 1)) ^ α₁
            ≤ (201 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 3) ^ α₁ :=
              Real.rpow_le_rpow (by linarith [hgeom.2.1]) hgeom.2.2.2.1 hα₁.le
          _ = (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ 3,
                ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_cast
      refine ⟨by simpa using hinv, (by simpa using hbd0.le : _ ≤ _).trans
        (ENNReal.ofReal_le_ofReal ?_),
        (by simpa using (hbdα α₁ ⟨hα₁, le_rfl⟩).le : _ ≤ _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · dsimp only [B0_raw]; nlinarith [Real.rpow_pos_of_pos (hδ_pos (s - 1)) (-(32 : ℝ) / 15)]
      · dsimp only [Bα_raw]; rw [cXα_def]
        have h1 : (1 : ℝ) ≤ max 1 (zeroGoodConst α₁ * κ₁⁻¹) := le_max_left _ _
        have hdp : 0 ≤ (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3) :=
          Real.rpow_nonneg (hδ_pos (s - 1)).le _
        have hm1 : 0 ≤ (201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) := by positivity
        calc (zetaSeq H (s - 1)) ^ α₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3)
            ≤ (1 * ((201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁))) *
                (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hz_le hdp
          _ ≤ (max 1 (zeroGoodConst α₁ * κ₁⁻¹) *
                ((201 : ℝ) ^ α₁ * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁))) *
                (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hm1) hdp
          _ = _ := by ring
  have hsmall_w : κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (w - 0) * B0_raw ≤ 1 / 2 := by
    rw [sub_zero]
    have hsm_step := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (s - 1)
    rw [show s - 1 + 1 = s by omega] at hsm_step
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_norm (by positivity))
      hB0_pos.le).trans hsm_step
  have h0_strip : (0 : ℂ) ∈ complexStrip R := by
    simpa using ofReal_mem_complexStrip hR.le 0
  obtain ⟨hinv_w, h0_w, hα_w⟩ := greenOp_shiftedOp_complex_perturb hv hα₁.le
    hB0_pos.le ω φ ε (v θ₀) 0 w h0_strip hw_strip X_p hraw.1 hraw.2.1 hraw.2.2 hsmall_w
  exact ⟨hinv_w, h0_w.trans (ENNReal.ofReal_le_ofReal (by dsimp only [B0_raw]; linarith)),
    hα_w.trans (ENNReal.ofReal_le_ofReal (by dsimp only [Bα_raw]; exact le_of_eq (by ring)))⟩

/-- Collar separation `(1 / 2) * N_s^3 ≤ ‖i - y‖` for `i ∈ A_p^s` (`p ∈ P_s(0)`) and
`y ∉ Ω̃_p^s`. -/
lemma ind_collar_sep (hd : 1 ≤ d) {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0_γ : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {s : ℕ} (hs : 1 ≤ s) (hA : ScalePropA H ω τ γ ε₀ s) (hC : ScalePropC H ω γ ε₀ s)
    {p : Fin d → ℝ} (hp : p ∈ H.P_set 0 s) {i y : Fin d → ℤ}
    (hi : i ∈ coreBlock H s p) (hy : y ∉ omegaTildeBlock H s p) :
    (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ ‖i - y‖ := by
  have hiB : i ∈ omegaBlock H s p := intBlockOfTemplate_mono hC.A_sub_B p hi
  have hN1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) := Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ s)
  have h35 : (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
    pow_le_pow_right₀ hN1 (by omega)
  by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 (s - 1)
  · exact (by linarith : (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤
      (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 5).trans
      ((block_geom_c2 hd hτ hγ hε₀ hδ0_γ hN_grow hs hA hc2).2.2.2.2 0 p hp i hiB y hy)
  · exact (block_geom_c1 hd hτ hγ hε₀ hδ0_γ hN_grow hs hA
      ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 (s - 1)).mp hc2)).2.2.2.2 0 p hp i hiB y hy

private lemma e_two_lt_delta_five (hd : 1 ≤ d) {τ γ ε₀ α₁ R κ₁ κ₂ W : ℝ} {v : ℂ → ℂ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hα₁ : 0 < α₁) {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω)
    (hW0 : 0 < W) {ε : ℂ} (hε₀ : 0 < ε₀) (hε : ‖ε‖ ≤ ε₀)
    {s : ℕ} (hs : 1 ≤ s) (hI : IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ W v) :
    let BX0 := 2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)
    let BXα := (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
      (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3)
    let BY0 := max (cY1 γ τ) (cY2 γ τ) * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)
    let R_sep := (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3
    300 ^ α₁ * R_sep ^ (-α₁) * (‖ε‖ * W) * ((1 + ‖ε‖ * W * BX0) +
      (‖ε‖ * W) * BY0 * (1 + 2 * ‖ε‖ * W * BX0 + ‖ε‖ * W * BXα)) <
      (deltaSeq γ ε₀ s) ^ (5 : ℝ) := by
  intro BX0 BXα BY0 R_sep
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hI.1.trans_le (min_le_left _ _)
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  obtain ⟨_, hW_le1⟩ := eps_mul_W_bounds hε₀ hW0 hε (hδ_lt1 0) hI.2.2.1.1
  have hNs_pos : 0 < (scaleN τ γ ε₀ s : ℝ) := Nat.cast_pos.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ s)
  have hNsm1_ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ (s - 1))) (by positivity)
  have h600 : 300 ^ α₁ * R_sep ^ (-α₁) = (600 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (-(3 * α₁)) := by
    dsimp only [R_sep]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hNs_pos.le,
      show (1 / 2 : ℝ) ^ (-α₁) = (2 : ℝ) ^ α₁ by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg],
      ← mul_assoc, ← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
  have hcX0_nn : 0 ≤ cX0 κ₁ := zero_le_one.trans (le_max_left _ _)
  have hcXα_nn : 0 ≤ cXα κ₁ α₁ := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hX0_le : BX0 ≤ 2 * cX0 κ₁ * γ ^ (-(32 : ℝ) / 15) *
      (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 45) := by
    have h1 := pred_inv_rpow_le hγ hγ_le1 hε₀ hs (by norm_num : (0 : ℝ) ≤ 32 / 15)
    rw [show -(32 / 15 : ℝ) = -(32 : ℝ) / 15 by ring,
      show -(32 : ℝ) / 15 / 30 = -(16 : ℝ) / 225 by ring] at h1
    have h2 : (deltaSeq γ ε₀ s) ^ (-(16 : ℝ) / 225) ≤ (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 45) :=
      Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num)
    calc BX0 ≤ 2 * cX0 κ₁ * (γ ^ (-(32 : ℝ) / 15) * (deltaSeq γ ε₀ s) ^ (-(16 : ℝ) / 225)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hXα_le : BXα ≤ (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ * γ ^ (-(14 : ℝ) / 3) *
      (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 45) := by
    have h1 := pred_inv_rpow_le hγ hγ_le1 hε₀ hs (by norm_num : (0 : ℝ) ≤ 14 / 3)
    rw [show -(14 / 3 : ℝ) = -(14 : ℝ) / 3 by ring,
      show -(14 : ℝ) / 3 / 30 = -(7 : ℝ) / 45 by ring] at h1
    have hpref : 0 ≤ (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
        (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hcXα_nn)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact (mul_le_mul_of_nonneg_left h1 hpref).trans_eq (by ring)
  have hd_ge1 : (1 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 45) := by
    rw [show -(7 : ℝ) / 45 = -((7 : ℝ) / 45) by ring, Real.rpow_neg (hδ_pos s).le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos (hδ_pos s) _) |>.mpr
      (Real.rpow_le_one (hδ_pos s).le (hδ_lt1 s).le (by positivity))
  have hd910_ge1 : (1 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10) := by
    rw [show -(9 : ℝ) / 10 = -((9 : ℝ) / 10) by ring, Real.rpow_neg (hδ_pos s).le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos (hδ_pos s) _) |>.mpr
      (Real.rpow_le_one (hδ_pos s).le (hδ_lt1 s).le (by positivity))
  let C0 := 2 * cX0 κ₁ * γ ^ (-(32 : ℝ) / 15)
  let Cα := (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ * γ ^ (-(14 : ℝ) / 3)
  have hcY1_pos : 0 < cY1 γ τ := by
    rw [cY1_def]; exact mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hC0_nn : 0 ≤ C0 := mul_nonneg (mul_nonneg zero_le_two hcX0_nn) (Real.rpow_nonneg hγ.le _)
  have hCα_nn : 0 ≤ Cα := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    hcXα_nn) (Real.rpow_nonneg hγ.le _)
  have hCY_nn : 0 ≤ max (cY1 γ τ) (cY2 γ τ) := hcY1_pos.le.trans (le_max_left _ _)
  let K_N := (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁)
  let D7 := (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 45)
  let D9 := (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)
  have h1_le : 1 ≤ K_N * D7 := one_mul (1 : ℝ) ▸ mul_le_mul hNsm1_ge1 hd_ge1 zero_le_one
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hBX0_nn : 0 ≤ BX0 :=
    mul_nonneg (mul_nonneg zero_le_two hcX0_nn) (Real.rpow_nonneg (hδ_pos (s - 1)).le _)
  have hBXα_nn : 0 ≤ BXα := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    ENNReal.toReal_nonneg) hcXα_nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg (hδ_pos (s - 1)).le _)
  have hBY0_nn : 0 ≤ BY0 := mul_nonneg hCY_nn (Real.rpow_nonneg (hδ_pos s).le _)
  have hBX0_N : ‖ε‖ * W * BX0 ≤ C0 * (K_N * D7) :=
    ((mul_le_of_le_one_left hBX0_nn hW_le1).trans hX0_le).trans
      (mul_le_mul_of_nonneg_left (by nlinarith : D7 ≤ K_N * D7) hC0_nn)
  have hBXα_N : ‖ε‖ * W * BXα ≤ Cα * (K_N * D7) :=
    ((mul_le_of_le_one_left hBXα_nn hW_le1).trans hXα_le).trans_eq (by ring)
  have hBY_le : ‖ε‖ * W * BY0 ≤ max (cY1 γ τ) (cY2 γ τ) * D9 :=
    mul_le_of_le_one_left hBY0_nn hW_le1
  have hinner1 : 1 + ‖ε‖ * W * BX0 ≤ (1 + C0) * (K_N * D7) * D9 := by
    have hsum : 1 + ‖ε‖ * W * BX0 ≤ (1 + C0) * (K_N * D7) := by linarith
    exact hsum.trans (le_mul_of_one_le_right
      (mul_nonneg (add_nonneg zero_le_one hC0_nn) (zero_le_one.trans h1_le)) hd910_ge1)
  have hinner2 : (‖ε‖ * W) * BY0 * (1 + 2 * ‖ε‖ * W * BX0 + ‖ε‖ * W * BXα) ≤
      max (cY1 γ τ) (cY2 γ τ) * (1 + 2 * C0 + Cα) * (K_N * D7) * D9 := by
    have hpar : 1 + 2 * ‖ε‖ * W * BX0 + ‖ε‖ * W * BXα ≤ (1 + 2 * C0 + Cα) * (K_N * D7) := by
      have : 2 * ‖ε‖ * W * BX0 = 2 * (‖ε‖ * W * BX0) := by ring
      linarith
    calc (‖ε‖ * W) * BY0 * (1 + 2 * ‖ε‖ * W * BX0 + ‖ε‖ * W * BXα)
        ≤ (max (cY1 γ τ) (cY2 γ τ) * D9) * ((1 + 2 * C0 + Cα) * (K_N * D7)) :=
          mul_le_mul hBY_le hpar (by positivity)
            (mul_nonneg hCY_nn (Real.rpow_nonneg (hδ_pos s).le _))
      _ = _ := by ring
  have htot_br : (1 + ‖ε‖ * W * BX0) +
      (‖ε‖ * W) * BY0 * (1 + 2 * ‖ε‖ * W * BX0 + ‖ε‖ * W * BXα) ≤
      (1 + max (cY1 γ τ) (cY2 γ τ)) * (3 + 2 * C0 + Cα) * K_N * (D7 * D9) := by
    refine (add_le_add hinner1 hinner2).trans ?_
    rw [show (1 + C0) * (K_N * D7) * D9 +
        max (cY1 γ τ) (cY2 γ τ) * (1 + 2 * C0 + Cα) * (K_N * D7) * D9 =
        ((1 + C0) + max (cY1 γ τ) (cY2 γ τ) * (1 + 2 * C0 + Cα)) * K_N * (D7 * D9) by ring]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg (hδ_pos s).le _) (Real.rpow_nonneg (hδ_pos s).le _))
    nlinarith
  have hexp_d : D7 * D9 = (deltaSeq γ ε₀ s) ^ (-(19 : ℝ) / 18) := by
    dsimp only [D7, D9]; rw [← Real.rpow_add (hδ_pos s)]; congr 1; norm_num
  have hdec := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (s - 1)
  rw [show s - 1 + 1 = s by omega] at hdec
  refine lt_of_le_of_lt ?_ hdec
  rw [h600]
  have h1 := mul_le_mul_of_nonneg_left htot_br
    (by positivity : 0 ≤ (600 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (-(3 * α₁)) * (‖ε‖ * W))
  have h2 : (600 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (-(3 * α₁)) * (‖ε‖ * W) *
      ((1 + max (cY1 γ τ) (cY2 γ τ)) * (3 + 2 * C0 + Cα) * K_N * (D7 * D9)) ≤
      cDecay γ τ κ₁ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (-(3 * α₁)) *
        K_N * (deltaSeq γ ε₀ s) ^ (-(19 : ℝ) / 18) := by
    rw [hexp_d]
    have h2C0 : 2 * C0 = 4 * cX0 κ₁ * γ ^ (-(32 : ℝ) / 15) := by dsimp only [C0]; ring
    have hcD : (600 : ℝ) ^ α₁ * (1 + max (cY1 γ τ) (cY2 γ τ)) * (3 + 2 * C0 + Cα) =
        cDecay γ τ κ₁ α₁ := by rw [h2C0]; rfl
    have hcD_nn : 0 ≤ cDecay γ τ κ₁ α₁ := by rw [← hcD]; positivity
    have hr_nn : 0 ≤ cDecay γ τ κ₁ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (-(3 * α₁)) * K_N *
        (deltaSeq γ ε₀ s) ^ (-(19 : ℝ) / 18) :=
      mul_nonneg (mul_nonneg (mul_nonneg hcD_nn (Real.rpow_nonneg hNs_pos.le _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (hδ_pos s).le _)
    calc (600 : ℝ) ^ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (-(3 * α₁)) * (‖ε‖ * W) *
          ((1 + max (cY1 γ τ) (cY2 γ τ)) * (3 + 2 * C0 + Cα) * K_N *
            (deltaSeq γ ε₀ s) ^ (-(19 : ℝ) / 18))
        = (‖ε‖ * W) * (cDecay γ τ κ₁ α₁ * (scaleN τ γ ε₀ s : ℝ) ^ (-(3 * α₁)) *
            K_N * (deltaSeq γ ε₀ s) ^ (-(19 : ℝ) / 18)) := by rw [← hcD]; ring
      _ ≤ _ := mul_le_of_le_one_left hr_nn hW_le1
  exact (h1.trans_eq (by ring)).trans h2

private lemma blockOpMat_inv_from_greenOp {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) {ε E z : ℂ} {L : Fin d → ℤ}
    {Y : Finset (Fin d → ℝ)} {k : Fin d → ℝ} (hY : (Y : Set (Fin d → ℝ)) ⊆ shiftedLattice L)
    (hk : k ∈ shiftedLattice L) (hz : z ∈ complexStrip R) {B : ℝ} (hB : 0 ≤ B)
    (hinv : IsInvertibleOn (intBlockOfTemplate Y k : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E))
    (hbd : sobolevNorm 0 (greenOp (intBlockOfTemplate Y k : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (z - (realDotOmega k ω : ℂ)) E)) ≤ ENNReal.ofReal B) :
    IsUnit (blockOpMat Y v ω E ε (liftHopping φ) z).det ∧
      matZeroNorm (blockOpMat Y v ω E ε (liftHopping φ) z)⁻¹ ≤ B := by
  let z' := z - (realDotOmega k ω : ℂ); let Y_int := intBlockOfTemplate Y k
  have hper := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1
  have hz' : z' ∈ complexStrip R := by simpa [z', mem_complexStrip] using mem_complexStrip.mp hz
  have hvb : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (z' + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, fun _ ⟨n, h⟩ ↦ h ▸ norm_le_stripSupNorm hper hv.continuousOn
      (by simpa [mem_complexStrip] using mem_complexStrip.mp hz')⟩
  have hz_eq : z' + (realDotOmega k ω : ℂ) = z := by simp [z']
  have himg := image_shiftToReal_intBlockOfTemplate hY hk
  have hdet_img : IsUnit (blockOpMat (Y_int.image (shiftToReal k)) v ω E ε (liftHopping φ)
      (z' + (realDotOmega k ω : ℂ))).det := by
    rw [← det_toSubMatrix_shiftedOp_eq_det_blockOpMat k Y_int v ω ε z' E hφ hvb]
    exact (isInvertibleOn_iff_isUnit_det Y_int _).mp hinv
  have hcong := blockOpMat_congr_det_inv himg v ω E ε (liftHopping φ) z
  refine ⟨by rw [← hcong.1, ← hz_eq]; exact hdet_img, ?_⟩
  rw [← hcong.2, ← hz_eq]
  have heq := sobolevNorm_zero_greenOp_shiftedOp_eq_blockOpMat k Y_int v ω ε z' E hφ hvb hdet_img
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp (heq ▸ hbd)

private lemma intBlock_image_translate {T : Finset (Fin d → ℝ)} {k u : Fin d → ℝ}
    {L : Fin d → ℤ} (hTu : (T.image (· + u) : Set (Fin d → ℝ)) ⊆ shiftedLattice L)
    (hk : k ∈ shiftedLattice L) :
    intBlockOfTemplate T (k + u) = intBlockOfTemplate (T.image (· + u)) k ∧
    (intBlockOfTemplate T (k + u)).image (shiftToReal k) = T.image (· + u) := by
  have heq : intBlockOfTemplate T (k + u) = intBlockOfTemplate (T.image (· + u)) k := by
    ext n; simp only [mem_intBlockOfTemplate, Finset.mem_image]
    refine ⟨fun h ↦ ⟨intToReal n - (k + u), h,
        by ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring⟩,
      fun ⟨x, hx, hxu⟩ ↦ ?_⟩
    suffices intToReal n - (k + u) = x by rwa [this]
    calc intToReal n - (k + u) = (intToReal n - k) - u := by abel
      _ = (x + u) - u := by rw [hxu]
      _ = x := by abel
  exact ⟨heq, heq ▸ image_shiftToReal_intBlockOfTemplate hTu hk⟩

/-- Single-block invertibility, `0`-norm, and `< δ_s^5` Schur perturbation in Case `(C1)_s`. -/
theorem ind_c1_schur_diff_le (hd : 1 ≤ d) {R κ₁ κ₂ τ γ α₁ W : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hτ : 0 < τ) (hγ : 0 < γ) (hα₁ : 0 < α₁)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W)
    (hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W)
    (hWα_sob : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W)
    {ε θ₀ : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2))
    {H H' : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀) {s : ℕ} (hs : 1 ≤ s)
    (hPrev : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε (v θ₀) τ γ ε₀ α₁ t)
    (hAct : |(H.θ_seq s).im| < deltaSeq γ ε₀ s)
    (hag : H.AgreesUpTo H' s) (hA_next : ScalePropA H' ω τ γ ε₀ (s + 1))
    (hC_next : ScalePropC H' ω γ ε₀ (s + 1)) (hc1 : IsCaseC1At H ω τ γ ε₀ 0 s)
    (hAn_eq : H'.A_tpl (s + 1) = H.A_tpl s)
    (hI : IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ W v)
    {z : ℂ} (hz : z ∈ closedBall (H.θ_seq s) ((deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19))) :
    let Bt_n := H'.Btilde_tpl (s + 1); let A_n := H'.A_tpl (s + 1)
    let S_big := schurComplement (blockOpMat ((Bt_n \ A_n) ∪ A_n) v ω (v θ₀) ε (liftHopping φ) z)
    let S_prev := schurComplement (blockOpMat ((H.Btilde_tpl s \ A_n) ∪ A_n) v ω (v θ₀) ε
      (liftHopping φ) z)
    z ∈ complexStrip R ∧
    IsUnit (blockOpMat (Bt_n \ A_n) v ω (v θ₀) ε (liftHopping φ) z).det ∧
    matZeroNorm (blockOpMat (Bt_n \ A_n) v ω (v θ₀) ε (liftHopping φ) z)⁻¹ ≤
      cY1 γ τ * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10) ∧
    (∀ u, (rectMatDiagSup (S_big - S_prev) u : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ∧
    matZeroNorm (S_big - S_prev) ≤ (A_n.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ) := by
  intro Bt_n A_n S_big S_prev
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hI.1.trans_le (min_le_left _ _)
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  have hPs := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  have hcap_s := hasResonantCapture_of_propAF hPs.propA hPs.propF (hδ_pos s)
  have hz_strip : z ∈ complexStrip R := by
    rw [mem_complexStrip]
    have hzim := (Complex.abs_im_le_norm (z - H.θ_seq s)).trans
      (by simpa [mem_closedBall, dist_eq_norm] using hz)
    have hsub := abs_sub_abs_le_abs_sub z.im (H.θ_seq s).im
    rw [← Complex.sub_im] at hsub
    have h1 : (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) ≤ R / 4 := by
      have := hI.2.2.2.2.1 s; linarith
    have hR0 : 0 < R := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1
    have hθ_im := mem_complexStrip.mp hPs.propD.θ_mem
    have hab_le : |z.im| ≤ |(H.θ_seq s).im| + (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) := by linarith
    linarith
  have hb0 := blocks_and_q_eq_of_agreesUpTo le_rfl hag ω γ ε₀ 0
  have hc1' : IsCaseC1At H' ω τ γ ε₀ 0 (s + 1 - 1) := by
    rw [Nat.add_sub_cancel, isCaseC1At_def, ← hb0.2.2.2.2.2.1, ← hb0.2.2.2.2.2.2.2.2.2]; exact hc1
  obtain ⟨hl_s, hPn_eq, _, _, _, hBtn_rad⟩ := hA_next.caseC1 hc1'
  rw [Nat.add_sub_cancel] at hl_s hPn_eq hBtn_rad
  have hcum_eq : cumShift H'.l_seq (s + 1) = cumShift H.l_seq s := by
    rw [cumShift_succ, hl_s, add_zero, cumShift_eq_of_agreesUpTo le_rfl hag]
  obtain ⟨_, hk_ne⟩ := qPlus_qMinus_nonempty_of_abs_im_lt_deltaSeq hd hγ hω hcap_s (hδ_pos s)
    (hδ_lt1 s) hAct 0
  obtain ⟨k, hk_qm⟩ := hk_ne
  have hk_Pn : k ∈ H'.P_set 0 (s + 1) := by
    rw [hPn_eq 0, ← hb0.2.2.2.2.2.2.2.1]; exact Or.inr hk_qm
  have hk_Ps : k ∈ H.P_set 0 s := hk_qm.1
  have hk_L : k ∈ shiftedLattice (cumShift H'.l_seq (s + 1)) := hA_next.P_sub 0 hk_Pn
  let Y_int := omegaTildeBlock H' (s + 1) k \ coreBlock H' (s + 1) k
  let X_int := omegaTildeBlock H s k \ coreBlock H s k
  let A_int := coreBlock H s k
  have hY_eq : Y_int = intBlockOfTemplate (Bt_n \ A_n) k := intBlockOfTemplate_sdiff _ _ _
  have hX_eq : X_int = intBlockOfTemplate (H.Btilde_tpl s \ H.A_tpl s) k :=
    intBlockOfTemplate_sdiff _ _ _
  have hA_eq' : coreBlock H' (s + 1) k = A_int := by
    dsimp only [A_int]; rw [coreBlock_def, coreBlock_def, hAn_eq]
  have hA_pos : 0 < A_int.card := by
    dsimp only [A_int]; rw [coreBlock_def, card_intBlockOfTemplate
      ((Finset.coe_subset.mpr hPs.propC.A_sub_B).trans hPs.propA.B_sub)
      (hPs.propA.P_sub 0 hk_Ps)]
    exact hPs.propC.one_le_card
  have hXY_sub : X_int ⊆ Y_int := by
    obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp hA_pos
    have hn₀_s : n₀ ∈ omegaTildeBlock H s k :=
      intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) k hn₀
    have hn₀_n : n₀ ∈ omegaTildeBlock H' (s + 1) k := by
      rw [← hA_eq'] at hn₀
      exact intBlockOfTemplate_mono (hC_next.A_sub_B.trans hA_next.B_sub_Btilde) k hn₀
    have hBt_inc := hA_next.nest_Btilde 0 k hk_Pn s (Nat.lt_succ_self s) k
      (hag.P_eq 0 s le_rfl ▸ hk_Ps)
      ⟨n₀, Finset.mem_inter.mpr ⟨hn₀_n, hb0.2.1 ▸ hn₀_s⟩⟩
    rw [← hb0.2.1] at hBt_inc
    exact Finset.sdiff_subset_sdiff hBt_inc (hA_eq' ▸ Finset.Subset.rfl)
  have hY_good : IsGoodAtScale H ω γ ε₀ s 0 Y_int := (IsGoodAtScale.congr le_rfl hag).mpr
    (by simpa [Nat.add_sub_cancel] using hC_next.sdiff_good 0 k hk_Pn)
  have hbC1_pos : 0 < bC1Ind γ τ := by rw [bC1Ind_def]; positivity
  have hsup_Y : goodResonantSup H ω 0 s Y_int ≤
      (bC1Ind γ τ)⁻¹ * (deltaSeq γ ε₀ s) ^ (-(23 : ℝ) / 30) := by
    refine goodResonantSup_le
      (mul_nonneg (inv_nonneg.mpr hbC1_pos.le) (Real.rpow_nonneg (hδ_pos s).le _))
      fun k' hk' hsub ↦ ?_
    have hk'_ne : k' ≠ k := fun h ↦ by
      subst h
      obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp hA_pos
      exact (Finset.mem_sdiff.mp (hsub (intBlockOfTemplate_mono
        (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) k' hn₀))).2 (hA_eq' ▸ hn₀)
    obtain ⟨n_w, hnw_s⟩ := omegaTildeBlock_nonempty_of_propAC (Or.inr ⟨hPs.propA, hPs.propC⟩) hk'
    have hnw_n : n_w ∈ omegaTildeBlock H' (s + 1) k := (Finset.mem_sdiff.mp (hsub hnw_s)).1
    have hNs_le : 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 < (scaleN τ γ ε₀ (s + 1) : ℝ) / 10 := hI.2.1 s
    have hN1_ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) :=
      Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ (s + 1))
    have hN1_3 : (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 :=
      le_self_pow₀ hN1_ge1 (by omega)
    have hr_s : ‖intToReal n_w - k'‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 +
        50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 :=
      norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0_γ hPs.propA (mem_omegaTildeBlock.mp hnw_s)
    have hprev_g : 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 < (scaleN τ γ ε₀ s : ℝ) / 10 := by
      have hg := hI.2.1 (s - 1); rwa [show s - 1 + 1 = s by omega] at hg
    have hNs_15 : (scaleN τ γ ε₀ s : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
      le_self_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ s)) (by omega)
    have hr_n : ‖intToReal n_w - k‖ ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 +
        50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := hBtn_rad _ (mem_omegaTildeBlock.mp hnw_n)
    obtain ⟨m_d, hmd⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice
      (hPs.propA.P_sub 0 hk') (hPs.propA.P_sub 0 hk_Ps)
    have hmd_ne : m_d ≠ 0 := fun h0 ↦ hk'_ne (sub_eq_zero.mp (by rw [← hmd, h0]; ext; simp))
    have hmd_rad : ‖m_d‖ ≤ 3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by
      rw [← norm_intToReal, hmd, show k' - k = (intToReal n_w - k) - (intToReal n_w - k') by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hdio_m := hI.2.2.2.2.2.2.2.2.2.2.2.2.1 s
    have hminus_lb : bC1Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 10) ≤
        torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) - H.θ_seq s) := by
      rw [show ((0 + realDotOmega k' ω : ℝ) : ℂ) - H.θ_seq s =
          (dotOmega m_d ω : ℂ) + (((0 + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) by
        have hd_eq : realDotOmega k' ω = dotOmega m_d ω + realDotOmega k ω := by
          rw [← realDotOmega_intCast, ← intToReal_def, hmd, ← realDotOmega_add, sub_add_cancel]
        rw [zero_add, zero_add, hd_eq, Complex.ofReal_add]; ring]
      exact dio_ball_lb hτ hγ hω hmd_ne hmd_rad hdio_m.1 hdio_m.2 hk_qm.2.le
    have hplus_lb : (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) ≤
        torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) + H.θ_seq s) := by
      by_contra hlt; push Not at hlt
      have hgt := dist_gt_QtildePlus_QMinus_of_isCaseC1At hd hγ hω hcap_s (hδ_pos s) (hδ_lt1 s)
        hc1 hk_qm ⟨hk', hlt⟩
      rw [show k - k' = -(k' - k) by abel, norm_neg, ← hmd, norm_intToReal] at hgt; linarith
    have hm_pos : 0 < bC1Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 10) :=
      mul_pos hbC1_pos (Real.rpow_pos_of_pos (hδ_pos s) _)
    have hp_pos : 0 < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (hδ_pos s) _
    calc (torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
          (torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) + H.θ_seq s))⁻¹
        ≤ (bC1Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 10))⁻¹ *
            ((deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))⁻¹ :=
          mul_le_mul (inv_anti₀ hm_pos hminus_lb) (inv_anti₀ hp_pos hplus_lb)
            (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (inv_nonneg.mpr hm_pos.le)
      _ = (bC1Ind γ τ)⁻¹ * (deltaSeq γ ε₀ s) ^ (-(23 : ℝ) / 30) := by
          rw [mul_inv, ← Real.rpow_neg (hδ_pos s).le, ← Real.rpow_neg (hδ_pos s).le, mul_assoc,
            ← Real.rpow_add (hδ_pos s)]; congr 2; norm_num
  obtain ⟨hY_inv0, hY_bd0, _, _⟩ := hPs.propE.good_set 0 Y_int hY_good
  let BY_base := (cY1 γ τ / 2) * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)
  have hcY1_pos : 0 < cY1 γ τ := by
    rw [cY1_def]; exact mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hcY2_pos : 0 < cY2 γ τ := by
    rw [cY2_def]; exact mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hBY_pos : 0 < BY_base := mul_pos (half_pos hcY1_pos) (Real.rpow_pos_of_pos (hδ_pos s) _)
  have hY_base_le : sobolevNorm 0 (greenOp (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε 0 (v θ₀))) ≤ ENNReal.ofReal BY_base := by
    refine (by simpa using hY_bd0.le : _ ≤ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax_le : max 1 (goodResonantSup H ω 0 s Y_int) ≤
        max 1 (bC1Ind γ τ)⁻¹ * (deltaSeq γ ε₀ s) ^ (-(23 : ℝ) / 30) := by
      have hd_ge1 : (1 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (-(23 : ℝ) / 30) := by
        rw [show -(23 : ℝ) / 30 = -((23 : ℝ) / 30) by ring, Real.rpow_neg (hδ_pos s).le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos (hδ_pos s) _) |>.mpr
          (Real.rpow_le_one (hδ_pos s).le (hδ_lt1 s).le (by positivity))
      refine max_le ?_ (hsup_Y.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (hδ_pos s).le _)))
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ max 1 (bC1Ind γ τ)⁻¹ * (deltaSeq γ ε₀ s) ^ (-(23 : ℝ) / 30) :=
          mul_le_mul (le_max_left _ _) hd_ge1 zero_le_one (zero_le_one.trans (le_max_left _ _))
    calc (deltaSeq γ ε₀ s) ^ (-(2 : ℝ) / 15) * max 1 (goodResonantSup H ω 0 s Y_int)
        ≤ (deltaSeq γ ε₀ s) ^ (-(2 : ℝ) / 15) *
            (max 1 (bC1Ind γ τ)⁻¹ * (deltaSeq γ ε₀ s) ^ (-(23 : ℝ) / 30)) :=
          mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg (hδ_pos s).le _)
      _ = BY_base := by
          dsimp only [BY_base]; rw [cY1_def]
          rw [mul_left_comm, ← Real.rpow_add (hδ_pos s),
            show -(2 : ℝ) / 15 + -(23 : ℝ) / 30 = -(9 : ℝ) / 10 by norm_num]; ring
  let w := z - (realDotOmega k ω : ℂ)
  have hw_strip : w ∈ complexStrip R := by
    simpa [w, mem_complexStrip] using mem_complexStrip.mp hz_strip
  have hw_18 : torusComplexNorm w ≤ 2 * (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) := by
    have hzn : ‖z - H.θ_seq s‖ ≤ (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    have hk_le : torusComplexNorm (((0 + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) <
        (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) :=
      hk_qm.2.trans ((Real.rpow_one _).symm.trans_lt
        (Real.rpow_lt_rpow_of_exponent_gt (hδ_pos s) (hδ_lt1 s) (by norm_num)))
    rw [show w = (z - H.θ_seq s) - (((0 + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) by
      dsimp only [w]; push_cast; ring]
    linarith [torusComplexNorm_sub_le (z - H.θ_seq s)
      (((0 + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s), torusComplexNorm_le_norm (z - H.θ_seq s)]
  have hw_58 : torusComplexNorm w ≤ 4 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) := by
    have hzn : ‖z - H.θ_seq s‖ ≤ (deltaSeq γ ε₀ s) ^ ((18 : ℝ) / 19) := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    rw [show w = (z - H.θ_seq s) - (((0 + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) by
      dsimp only [w]; push_cast; ring]
    linarith [torusComplexNorm_sub_le (z - H.θ_seq s)
      (((0 + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s), torusComplexNorm_le_norm (z - H.θ_seq s),
      hk_qm.2, hI.2.2.2.2.2.2.2.2.1 s]
  have hY_sm : κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (w - 0) * BY_base ≤ 1 / 2 := by
    rw [sub_zero]
    have hkappa_nn : 0 ≤ κ₂ * (1 / 2 + 2 * R) :=
      mul_nonneg ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.1.le
        (by linarith [((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_18 hkappa_nn)
      hBY_pos.le).trans (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s)
  have h0_strip : (0 : ℂ) ∈ complexStrip R := by
    simpa using ofReal_mem_complexStrip
      ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1.le 0
  obtain ⟨hY_inv_w, hY_bd_w, _⟩ := greenOp_shiftedOp_complex_perturb hv le_rfl
    hBY_pos.le ω φ ε (v θ₀) 0 w h0_strip hw_strip Y_int hY_inv0 hY_base_le hY_base_le hY_sm
  have hBY_eq : 2 * BY_base = cY1 γ τ * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10) := by
    dsimp only [BY_base]; ring
  rw [hBY_eq] at hY_bd_w
  have hY_sub_n : ((Bt_n \ A_n : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆
      shiftedLattice (cumShift H'.l_seq (s + 1)) :=
    (Finset.coe_subset.mpr Finset.sdiff_subset).trans hA_next.Btilde_sub
  obtain ⟨hY_det, hY_mat_inv⟩ := blockOpMat_inv_from_greenOp hv hφ
    hY_sub_n hk_L hz_strip
    (mul_nonneg hcY1_pos.le (Real.rpow_nonneg (hδ_pos s).le _))
    (hY_eq ▸ hY_inv_w) (hY_eq ▸ hY_bd_w)
  obtain ⟨hX_inv_w, hX_0_w, hX_α_w⟩ := ind_good_X_bound hd hv hτ hγ hα₁ hω hW0 hW0_sob hWα_sob
    hε₀ hε hθ₀ hH0 hs hPrev hI hk_Ps hw_strip hw_58
  let BY_u := max (cY1 γ τ) (cY2 γ τ) * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)
  have hY_bd_u : sobolevNorm 0 (greenOp (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε w (v θ₀))) ≤ ENNReal.ofReal BY_u :=
    hY_bd_w.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (hδ_pos s).le _)))
  have hdisj_YA : Disjoint Y_int A_int := by
    rw [← hA_eq']; exact Finset.sdiff_disjoint
  have hdist : ∀ i ∈ A_int, ∀ y ∈ Y_int \ X_int,
      (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ ‖i - y‖ := fun i hi y hy ↦ by
    have hy_not : y ∉ omegaTildeBlock H s k := fun hy_in ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hy_in, by
        have hy_nA := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
        rwa [hA_eq'] at hy_nA⟩)
    exact ind_collar_sep hd hτ hγ hε₀ hδ0_γ hI.2.1 hs hPs.propA hPs.propC hk_Ps hi hy_not
  have hBY_u_nn : 0 ≤ BY_u :=
    mul_nonneg (hcY1_pos.le.trans (le_max_left _ _)) (Real.rpow_nonneg (hδ_pos s).le _)
  have hcX0_nn : 0 ≤ cX0 κ₁ := zero_le_one.trans (le_max_left _ _)
  have hcXα_nn : 0 ≤ cXα κ₁ α₁ :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hBX0_nn : 0 ≤ 2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15) :=
    mul_nonneg (mul_nonneg zero_le_two hcX0_nn) (Real.rpow_nonneg (hδ_pos _).le _)
  have hBXα_nn : 0 ≤ (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
      (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hcXα_nn)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (hδ_pos _).le _)
  have hdiff := schurComplement_single_block_diff_le hXY_sub hdisj_YA k hv ω (v θ₀) ε hφ hα₁.le
    hW0.le hBX0_nn hBXα_nn hBY_u_nn
    (by have := scaleN_pos hτ hγ hε₀ hδ0_γ s; positivity) hW0_sob hWα_sob hz_strip
    hX_inv_w hY_inv_w hX_0_w hX_α_w hY_bd_u hdist
  have hE1_lt : 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) ^ 2 * BY_u *
      (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
        ‖ε‖ * W * ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
          (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))) <
      (deltaSeq γ ε₀ s) ^ (5 : ℝ) := by
    have he2 := e_two_lt_delta_five hd hτ hγ hα₁ hω hW0 hε₀ hε hs hI
    refine lt_of_le_of_lt ?_ he2
    have hnn : 0 ≤ 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
        (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (mul_nonneg (norm_nonneg _) hW0.le))
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (norm_nonneg _) hW0.le) hBX0_nn))
    have hsub : 0 ≤ 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
        (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
          (‖ε‖ * W) * BY_u * (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ *
            (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) + ‖ε‖ * W *
            ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
              (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))))
        - 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) ^ 2 * BY_u *
          (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
            ‖ε‖ * W * ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
              (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) *
              (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))) := by
      have heq : 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
          (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
            (‖ε‖ * W) * BY_u * (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ *
              (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) + ‖ε‖ * W *
              ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
                (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) *
                (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))))
          - 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) ^ 2 * BY_u *
            (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
              ‖ε‖ * W * ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
                (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3)))
          = 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
            (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15))) := by ring
      rw [heq]; exact hnn
    exact sub_nonneg.mp hsub
  have himg_Y : Y_int.image (shiftToReal k) = Bt_n \ A_n := by
    rw [hY_eq]; exact image_shiftToReal_intBlockOfTemplate hY_sub_n hk_L
  have himg_X : X_int.image (shiftToReal k) = H.Btilde_tpl s \ A_n := by
    rw [hX_eq, ← hAn_eq]; exact image_shiftToReal_intBlockOfTemplate
      ((Finset.coe_subset.mpr Finset.sdiff_subset).trans hPs.propA.Btilde_sub)
      (hPs.propA.P_sub 0 hk_Ps)
  have himg_A : A_int.image (shiftToReal k) = A_n := by
    rw [← hA_eq', coreBlock_def]; exact image_shiftToReal_intBlockOfTemplate
      ((Finset.coe_subset.mpr (hC_next.A_sub_B.trans hA_next.B_sub_Btilde)).trans
        hA_next.Btilde_sub) hk_L
  have hdiff' : (∀ u, (rectMatDiagSup (S_big - S_prev) u : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ∧
      matZeroNorm (S_big - S_prev) ≤ (A_n.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ) := by
    dsimp only at hdiff; rw [himg_Y, himg_X, himg_A] at hdiff
    exact ⟨fun u ↦ (hdiff.1 u).trans hE1_lt.le,
      hdiff.2.trans (mul_le_mul_of_nonneg_left hE1_lt.le (sq_nonneg _))⟩
  exact ⟨hz_strip, hY_det, hY_mat_inv, hdiff'.1, hdiff'.2⟩

/-- Two-block direct-sum invertibility, `0`-norm, and `< δ_s^5` Schur perturbation in `(C2)_s`. -/
theorem ind_c2_schur_diff_le (hd : 1 ≤ d) {R κ₁ κ₂ τ γ α₁ W : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hτ : 0 < τ) (hγ : 0 < γ) (hα₁ : 0 < α₁)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {φ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (hW0 : 0 < W)
    (hW0_sob : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W)
    (hWα_sob : sobolevNorm α₁ (hoppingOp φ) ≤ ENNReal.ofReal W)
    {ε θ₀ : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε : ‖ε‖ ≤ ε₀) (hθ₀ : θ₀ ∈ complexStrip (R / 2))
    {H H' : ScaleHierarchy d} (hH0 : H.θ_seq 0 = θ₀) {s : ℕ} (hs : 1 ≤ s)
    (hPrev : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε (v θ₀) τ γ ε₀ α₁ t)
    (hag : H.AgreesUpTo H' s) (hA_next : ScalePropA H' ω τ γ ε₀ (s + 1))
    (hC_next : ScalePropC H' ω γ ε₀ (s + 1)) (hc2 : IsCaseC2At H ω τ γ ε₀ 0 s)
    (hAn_eq : H'.A_tpl (s + 1) = (H.A_tpl s).image (· - halfVec (H'.l_seq s)) ∪
      (H.A_tpl s).image (· + halfVec (H'.l_seq s)))
    (hI : IndEpsPack τ γ ε₀ α₁ R κ₁ κ₂ W v) {c_s : ℝ}
    (hc_val : c_s = 0 ∨ c_s = 1 / 2)
    (hc_close : torusComplexNorm ((realDotOmega (halfVec (H'.l_seq s)) ω : ℂ) + H.θ_seq s -
      (c_s : ℂ)) < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))
    (hc_P : ∀ k ∈ H'.P_set 0 (s + 1),
      torusRealNorm (realDotOmega k ω - c_s) < 3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))
    {z : ℂ} (hz : z ∈ closedBall (c_s : ℂ) ((deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8))) :
    let l_s := H'.l_seq s; let Bt_n := H'.Btilde_tpl (s + 1); let A_n := H'.A_tpl (s + 1)
    z ∈ complexStrip R ∧
    IsUnit (blockOpMat (Bt_n \ A_n) v ω (v θ₀) ε (liftHopping φ) z).det ∧
    matZeroNorm (blockOpMat (Bt_n \ A_n) v ω (v θ₀) ε (liftHopping φ) z)⁻¹ ≤
      cY2 γ τ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15) ∧
    (l_s = 0 →
      let S_big := schurComplement (blockOpMat ((Bt_n \ A_n) ∪ A_n) v ω (v θ₀) ε (liftHopping φ) z)
      let S_prev := schurComplement (blockOpMat ((H.Btilde_tpl s \ A_n) ∪ A_n) v ω (v θ₀) ε
        (liftHopping φ) z)
      (∀ u, (rectMatDiagSup (S_big - S_prev) u : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ∧
      matZeroNorm (S_big - S_prev) ≤ (A_n.card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ∧
    (∀ _hne : l_s ≠ 0,
      ∃ hdisj_A : Disjoint ((H.A_tpl s).image (· + (-halfVec l_s)))
          ((H.A_tpl s).image (· + halfVec l_s)),
        let Am_r := (H.A_tpl s).image (· + (-halfVec l_s))
        let Ap_r := (H.A_tpl s).image (· + halfVec l_s)
        let Xm_r := (H.Btilde_tpl s \ H.A_tpl s).image (· + (-halfVec l_s))
        let Xp_r := (H.Btilde_tpl s \ H.A_tpl s).image (· + halfVec l_s)
        let S_big := schurComplement (blockOpMat ((Bt_n \ (Am_r ∪ Ap_r)) ∪ (Am_r ∪ Ap_r))
          v ω (v θ₀) ε (liftHopping φ) z)
        let S_m := schurComplement (blockOpMat (Xm_r ∪ Am_r) v ω (v θ₀) ε (liftHopping φ) z)
        let S_p := schurComplement (blockOpMat (Xp_r ∪ Ap_r) v ω (v θ₀) ε (liftHopping φ) z)
        (∀ u, (rectMatDiagSup (S_big - unionFromBlocks hdisj_A S_m 0 0 S_p) u : ℝ) ≤
          (deltaSeq γ ε₀ s) ^ (5 : ℝ)) ∧
        matZeroNorm (S_big - unionFromBlocks hdisj_A S_m 0 0 S_p) ≤
          ((Am_r ∪ Ap_r).card : ℝ) ^ 2 * (deltaSeq γ ε₀ s) ^ (5 : ℝ)) := by
  intro l_s Bt_n A_n
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hI.1.trans_le (min_le_left _ _)
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  have hPs := hPrev s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩)
  have hz_strip : z ∈ complexStrip R := by
    rw [mem_complexStrip]
    have hzim : |z.im| ≤ (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) := by
      simpa [mem_closedBall, dist_eq_norm] using (Complex.abs_im_le_norm (z - (c_s : ℂ))).trans
        (by simpa [mem_closedBall, dist_eq_norm] using hz)
    have h1 : (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) ≤ R / 4 := by
      have := hI.2.2.2.2.2.1 s; linarith
    have hR0 : 0 < R := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1
    linarith
  have hb0 := blocks_and_q_eq_of_agreesUpTo le_rfl hag ω γ ε₀ 0
  have hc2' : IsCaseC2At H' ω τ γ ε₀ 0 (s + 1 - 1) := by
    rw [Nat.add_sub_cancel, isCaseC2At_def, ← hb0.2.2.2.2.2.1, ← hb0.2.2.2.2.2.2.2.2.2]; exact hc2
  obtain ⟨_, hex_ij, hPn_eq, _, _, _, _, hBtn_rad⟩ := hA_next.caseC2 hc2'
  rw [Nat.add_sub_cancel] at hex_ij hPn_eq hBtn_rad
  obtain ⟨i₀, hi₀_n, _, _, _⟩ := hex_ij 0
  rw [← hb0.2.2.2.2.2.1] at hi₀_n
  let k := i₀ - halfVec l_s
  have hk_Pn : k ∈ H'.P_set 0 (s + 1) := by
    rw [hPn_eq 0, Set.mem_ofPred_eq, ← hb0.2.2.2.2.2.1]
    exact Or.inr (by simpa [k, l_s, sub_add_cancel] using hi₀_n)
  have hk_L : k ∈ shiftedLattice (cumShift H'.l_seq (s + 1)) := hA_next.P_sub 0 hk_Pn
  have hcum_s : cumShift H'.l_seq (s + 1) = cumShift H.l_seq s + l_s := by
    rw [cumShift_succ, cumShift_eq_of_agreesUpTo le_rfl hag]
  let o_m := k - halfVec l_s; let o_p := k + halfVec l_s
  have hom_L : o_m ∈ shiftedLattice (cumShift H.l_seq s) := by
    obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp (hcum_s ▸ hk_L)
    exact mem_shiftedLattice_iff_halfVec.mpr ⟨m, by
      ext i; simp only [o_m, hm, Pi.sub_apply, Pi.add_apply, intToReal_apply, halfVec_apply]
      push_cast; ring⟩
  have hop_L : o_p ∈ shiftedLattice (cumShift H.l_seq s) := by
    obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp (hcum_s ▸ hk_L)
    exact mem_shiftedLattice_iff_halfVec.mpr ⟨m + l_s, by
      ext i; simp only [o_p, hm, Pi.add_apply, intToReal_apply, halfVec_apply]
      push_cast; ring⟩
  have h2c_int : ∃ n_c : ℤ, 2 * (c_s : ℂ) = (n_c : ℂ) := by
    rcases hc_val with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by norm_num⟩]
  obtain ⟨n_c, hn_c⟩ := h2c_int
  have hop_res : torusComplexNorm (((0 + realDotOmega o_p ω : ℝ) : ℂ) + H.θ_seq s) <
      4 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
    rw [show ((0 + realDotOmega o_p ω : ℝ) : ℂ) + H.θ_seq s =
        (((realDotOmega k ω - c_s : ℝ) : ℂ) +
          ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ))) + (n_c : ℂ) by
      dsimp only [o_p]; rw [realDotOmega_add_local, ← hn_c]; push_cast; ring,
      torusComplexNorm_add_int]
    have h1 := torusComplexNorm_add_le ((realDotOmega k ω - c_s : ℝ) : ℂ)
      ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ))
    rw [torusComplexNorm_ofReal] at h1; linarith [hc_P k hk_Pn, hc_close]
  have hom_res : torusComplexNorm (((0 + realDotOmega o_m ω : ℝ) : ℂ) - H.θ_seq s) <
      4 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
    rw [show ((0 + realDotOmega o_m ω : ℝ) : ℂ) - H.θ_seq s =
        ((realDotOmega k ω - c_s : ℝ) : ℂ) -
          ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)) by
      have ho_m : o_m = k + -halfVec l_s := sub_eq_add_neg k (halfVec l_s)
      rw [ho_m, realDotOmega_add_local, realDotOmega_neg_local]; push_cast; ring]
    have h1 := torusComplexNorm_sub_le ((realDotOmega k ω - c_s : ℝ) : ℂ)
      ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ))
    rw [torusComplexNorm_ofReal] at h1; linarith [hc_P k hk_Pn, hc_close]
  have hd23_pos : 0 < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (hδ_pos s) _
  have hop_Ps : o_p ∈ H.P_set 0 s :=
    hPs.propF 0 o_p hop_L (min_lt_of_left_lt (hop_res.trans (by linarith)))
  have hom_Ps : o_m ∈ H.P_set 0 s :=
    hPs.propF 0 o_m hom_L (min_lt_of_right_lt (hom_res.trans (by linarith)))
  let Y_int := omegaTildeBlock H' (s + 1) k \ coreBlock H' (s + 1) k
  let Am_r := (H.A_tpl s).image (· + (-halfVec l_s))
  let Ap_r := (H.A_tpl s).image (· + halfVec l_s)
  have hAn_union : A_n = Am_r ∪ Ap_r := by
    dsimp only [A_n, Am_r, Ap_r]; rw [hAn_eq]; simp only [sub_eq_add_neg]; rfl
  have hAn_sub : (A_n : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H'.l_seq (s + 1)) :=
    (Finset.coe_subset.mpr (hC_next.A_sub_B.trans hA_next.B_sub_Btilde)).trans hA_next.Btilde_sub
  have hAm_sub : (Am_r : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H'.l_seq (s + 1)) :=
    (Finset.coe_subset.mpr (hAn_union ▸ Finset.subset_union_left)).trans hAn_sub
  have hAp_sub : (Ap_r : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H'.l_seq (s + 1)) :=
    (Finset.coe_subset.mpr (hAn_union ▸ Finset.subset_union_right)).trans hAn_sub
  have hAm_int : coreBlock H s o_m = intBlockOfTemplate Am_r k ∧
      (coreBlock H s o_m).image (shiftToReal k) = Am_r := by
    simpa only [coreBlock_def, o_m, sub_eq_add_neg] using intBlock_image_translate hAm_sub hk_L
  have hAp_int : coreBlock H s o_p = intBlockOfTemplate Ap_r k ∧
      (coreBlock H s o_p).image (shiftToReal k) = Ap_r := by
    simpa only [coreBlock_def, o_p] using intBlock_image_translate hAp_sub hk_L
  have hcore_union : coreBlock H' (s + 1) k = coreBlock H s o_m ∪ coreBlock H s o_p := by
    calc coreBlock H' (s + 1) k
        = intBlockOfTemplate A_n k := coreBlock_def H' (s + 1) k
      _ = intBlockOfTemplate (Am_r ∪ Ap_r) k := congrArg (fun S ↦ intBlockOfTemplate S k) hAn_union
      _ = intBlockOfTemplate Am_r k ∪ intBlockOfTemplate Ap_r k := by ext; simp
      _ = coreBlock H s o_m ∪ coreBlock H s o_p := by rw [← hAm_int.1, ← hAp_int.1]
  have hY_eq : Y_int = intBlockOfTemplate (Bt_n \ A_n) k := intBlockOfTemplate_sdiff _ _ _
  have hY_good : IsGoodAtScale H ω γ ε₀ s 0 Y_int := (IsGoodAtScale.congr le_rfl hag).mpr
    (by simpa [Nat.add_sub_cancel] using hC_next.sdiff_good 0 k hk_Pn)
  have hbY2_pos : 0 < bY2Ind γ τ := by
    rw [bY2Ind_def]; exact div_pos (Real.rpow_pos_of_pos hγ _) (by positivity)
  have hsup_Y : goodResonantSup H ω 0 s Y_int ≤
      (bY2Ind γ τ)⁻¹ ^ 2 * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 3) := by
    refine goodResonantSup_le
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hδ_pos s).le _))
      fun k' hk' hsub ↦ ?_
    have hk'_ne (p : Fin d → ℝ) (hp : p ∈ H.P_set 0 s)
        (hcp : coreBlock H s p ⊆ coreBlock H' (s + 1) k) : k' ≠ p := fun h ↦ by
      subst h
      have hcard_pos : 0 < (coreBlock H s k').card := by
        rw [coreBlock_def, card_intBlockOfTemplate
          ((Finset.coe_subset.mpr hPs.propC.A_sub_B).trans hPs.propA.B_sub)
          (hPs.propA.P_sub 0 hp)]
        exact hPs.propC.one_le_card
      obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp hcard_pos
      exact (Finset.mem_sdiff.mp (hsub (intBlockOfTemplate_mono
        (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) k' hn₀))).2 (hcp hn₀)
    have hne_m := hk'_ne o_m hom_Ps (hcore_union ▸ Finset.subset_union_left)
    have hne_p := hk'_ne o_p hop_Ps (hcore_union ▸ Finset.subset_union_right)
    obtain ⟨n_w, hnw_s⟩ := omegaTildeBlock_nonempty_of_propAC (Or.inr ⟨hPs.propA, hPs.propC⟩) hk'
    have hnw_n : n_w ∈ omegaTildeBlock H' (s + 1) k := (Finset.mem_sdiff.mp (hsub hnw_s)).1
    have hNs_le : 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 < (scaleN τ γ ε₀ (s + 1) : ℝ) / 10 := hI.2.1 s
    have hN1_ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) :=
      Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ (s + 1))
    have hN1_5 : (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
      le_self_pow₀ hN1_ge1 (by omega)
    have hN1_35 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
      pow_le_pow_right₀ hN1_ge1 (by omega)
    have hr_s : ‖intToReal n_w - k'‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 +
        50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 :=
      norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0_γ hPs.propA (mem_omegaTildeBlock.mp hnw_s)
    have hprev_g : 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 < (scaleN τ γ ε₀ s : ℝ) / 10 := by
      have hg := hI.2.1 (s - 1); rwa [show s - 1 + 1 = s by omega] at hg
    have hNs_15 : (scaleN τ γ ε₀ s : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
      le_self_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ s)) (by omega)
    have hr_n : ‖intToReal n_w - k‖ ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 +
        50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := hBtn_rad _ (mem_omegaTildeBlock.mp hnw_n)
    have hN1_500 := scaleN_gt_five_hundred hτ hγ hε₀ hδ0_γ hI.2.1 (Nat.succ_pos s)
    have h50_le : 50 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      calc 50 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3
          ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by ring
    have hls_rad : ‖halfVec l_s‖ ≤ 50 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by
      have hlr := (hA_next.caseC2 hc2').1; rw [Nat.add_sub_cancel] at hlr
      rw [norm_halfVec]; linarith
    obtain ⟨m_m, hmm⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice
      (hPs.propA.P_sub 0 hk') hom_L
    obtain ⟨m_p, hmp⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice
      (hPs.propA.P_sub 0 hk') hop_L
    have hmm_ne : m_m ≠ 0 := fun h0 ↦ hne_m (sub_eq_zero.mp (by rw [← hmm, h0]; ext; simp))
    have hmp_ne : m_p ≠ 0 := fun h0 ↦ hne_p (sub_eq_zero.mp (by rw [← hmp, h0]; ext; simp))
    have hNs_pos : (0 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by positivity
    have hmm_rad : ‖m_m‖ ≤ 3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      rw [← norm_intToReal, hmm,
        show k' - o_m = ((intToReal n_w - k) - (intToReal n_w - k')) + halfVec l_s by
          dsimp only [o_m]; abel]
      exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
    have hmp_rad : ‖m_p‖ ≤ 3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      rw [← norm_intToReal, hmp,
        show k' - o_p = ((intToReal n_w - k) - (intToReal n_w - k')) - halfVec l_s by
          dsimp only [o_p]; abel]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
    have hdio_5 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s
    have hminus_lb : bY2Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) ≤
        torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) - H.θ_seq s) := by
      rw [show ((0 + realDotOmega k' ω : ℝ) : ℂ) - H.θ_seq s =
          (dotOmega m_m ω : ℂ) + (((0 + realDotOmega o_m ω : ℝ) : ℂ) - H.θ_seq s) by
        have hd_eq : realDotOmega k' ω = dotOmega m_m ω + realDotOmega o_m ω := by
          rw [← realDotOmega_intCast, ← intToReal_def, hmm, ← realDotOmega_add, sub_add_cancel]
        rw [zero_add, zero_add, hd_eq, Complex.ofReal_add]; ring]
      exact dio_ball_lb hτ hγ hω hmm_ne hmm_rad hdio_5.1 hdio_5.2 hom_res.le
    have hplus_lb : bY2Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) ≤
        torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) + H.θ_seq s) := by
      rw [show ((0 + realDotOmega k' ω : ℝ) : ℂ) + H.θ_seq s =
          (dotOmega m_p ω : ℂ) + (((0 + realDotOmega o_p ω : ℝ) : ℂ) + H.θ_seq s) by
        have hd_eq : realDotOmega k' ω = dotOmega m_p ω + realDotOmega o_p ω := by
          rw [← realDotOmega_intCast, ← intToReal_def, hmp, ← realDotOmega_add, sub_add_cancel]
        rw [zero_add, zero_add, hd_eq, Complex.ofReal_add]; ring]
      exact dio_ball_lb hτ hγ hω hmp_ne hmp_rad hdio_5.1 hdio_5.2 hop_res.le
    have hby_pos : 0 < bY2Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) :=
      mul_pos hbY2_pos (Real.rpow_pos_of_pos (hδ_pos s) _)
    calc (torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
          (torusComplexNorm (((0 + realDotOmega k' ω : ℝ) : ℂ) + H.θ_seq s))⁻¹
        ≤ (bY2Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6))⁻¹ *
            (bY2Ind γ τ * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6))⁻¹ :=
          mul_le_mul (inv_anti₀ hby_pos hminus_lb) (inv_anti₀ hby_pos hplus_lb)
            (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (inv_nonneg.mpr hby_pos.le)
      _ = (bY2Ind γ τ)⁻¹ ^ 2 * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 3) := by
          rw [mul_inv, ← Real.rpow_neg (hδ_pos s).le,
            show -(1 : ℝ) / 3 = -((1 : ℝ) / 6) + -((1 : ℝ) / 6) by norm_num,
            Real.rpow_add (hδ_pos s)]; ring
  obtain ⟨hY_inv0, hY_bd0, _, _⟩ := hPs.propE.good_set 0 Y_int hY_good
  let BY_base := (cY2 γ τ / 2) * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15)
  have hcY1_pos : 0 < cY1 γ τ := by
    rw [cY1_def]; exact mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hcY2_pos : 0 < cY2 γ τ := by
    rw [cY2_def]; exact mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hBY_pos : 0 < BY_base := mul_pos (half_pos hcY2_pos) (Real.rpow_pos_of_pos (hδ_pos s) _)
  have hY_base_le : sobolevNorm 0 (greenOp (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε 0 (v θ₀))) ≤ ENNReal.ofReal BY_base := by
    refine (by simpa using hY_bd0.le : _ ≤ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax_le : max 1 (goodResonantSup H ω 0 s Y_int) ≤
        max 1 ((bY2Ind γ τ)⁻¹ ^ 2) * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 3) := by
      have hd_ge1 : (1 : ℝ) ≤ (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 3) := by
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (hδ_pos s).le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos (hδ_pos s) _) |>.mpr
          (Real.rpow_le_one (hδ_pos s).le (hδ_lt1 s).le (by positivity))
      refine max_le ?_ (hsup_Y.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)))
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ max 1 ((bY2Ind γ τ)⁻¹ ^ 2) * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 3) :=
          mul_le_mul (le_max_left _ _) hd_ge1 zero_le_one (zero_le_one.trans (le_max_left _ _))
    calc (deltaSeq γ ε₀ s) ^ (-(2 : ℝ) / 15) * max 1 (goodResonantSup H ω 0 s Y_int)
        ≤ (deltaSeq γ ε₀ s) ^ (-(2 : ℝ) / 15) *
            (max 1 ((bY2Ind γ τ)⁻¹ ^ 2) * (deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg (hδ_pos s).le _)
      _ = BY_base := by
          dsimp only [BY_base]; rw [cY2_def]
          rw [mul_left_comm, ← Real.rpow_add (hδ_pos s),
            show -(2 : ℝ) / 15 + -(1 : ℝ) / 3 = -(7 : ℝ) / 15 by norm_num]; ring
  let w := z - (realDotOmega k ω : ℂ)
  have hw_strip : w ∈ complexStrip R := by
    simpa [w, mem_complexStrip] using mem_complexStrip.mp hz_strip
  have hw_58 : torusComplexNorm w ≤ 4 * (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) := by
    have hzn : ‖z - (c_s : ℂ)‖ ≤ (deltaSeq γ ε₀ s) ^ ((5 : ℝ) / 8) := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    rw [show w = (z - (c_s : ℂ)) - ((realDotOmega k ω - c_s : ℝ) : ℂ) by
      dsimp only [w]; push_cast; ring]
    have htri := torusComplexNorm_sub_le (z - (c_s : ℂ)) ((realDotOmega k ω - c_s : ℝ) : ℂ)
    rw [torusComplexNorm_ofReal] at htri
    linarith [torusComplexNorm_le_norm (z - (c_s : ℂ)), hc_P k hk_Pn,
      hI.2.2.2.2.2.2.2.2.2.1 s]
  have hY_sm : κ₂ * (1 / 2 + 2 * R) * torusComplexNorm (w - 0) * BY_base ≤ 1 / 2 := by
    rw [sub_zero]
    have hkappa_nn : 0 ≤ κ₂ * (1 / 2 + 2 * R) :=
      mul_nonneg ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.1.le
        (by linarith [((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_58 hkappa_nn)
      hBY_pos.le).trans (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s)
  have h0_strip : (0 : ℂ) ∈ complexStrip R := by
    simpa using ofReal_mem_complexStrip ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).1.le 0
  obtain ⟨hY_inv_w, hY_bd_w, _⟩ := greenOp_shiftedOp_complex_perturb hv le_rfl
    hBY_pos.le ω φ ε (v θ₀) 0 w h0_strip hw_strip Y_int hY_inv0 hY_base_le hY_base_le hY_sm
  have hBY_eq : 2 * BY_base = cY2 γ τ * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 15) := by
    dsimp only [BY_base]; ring
  rw [hBY_eq] at hY_bd_w
  have hY_sub_n : ((Bt_n \ A_n : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆
      shiftedLattice (cumShift H'.l_seq (s + 1)) :=
    (Finset.coe_subset.mpr (Finset.sdiff_subset (s := Bt_n) (t := A_n))).trans hA_next.Btilde_sub
  obtain ⟨hY_det, hY_mat_inv⟩ := blockOpMat_inv_from_greenOp hv hφ
    hY_sub_n hk_L hz_strip (mul_nonneg hcY2_pos.le (Real.rpow_nonneg (hδ_pos s).le _))
    (hY_eq ▸ hY_inv_w) (hY_eq ▸ hY_bd_w)
  let BY_u := max (cY1 γ τ) (cY2 γ τ) * (deltaSeq γ ε₀ s) ^ (-(9 : ℝ) / 10)
  have hBY_u_nn : 0 ≤ BY_u :=
    mul_nonneg (hcY1_pos.le.trans (le_max_left _ _)) (Real.rpow_nonneg (hδ_pos s).le _)
  have hcX0_nn : 0 ≤ cX0 κ₁ := zero_le_one.trans (le_max_left _ _)
  have hcXα_nn : 0 ≤ cXα κ₁ α₁ :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  have hBX0_nn : 0 ≤ 2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15) :=
    mul_nonneg (mul_nonneg zero_le_two hcX0_nn) (Real.rpow_nonneg (hδ_pos _).le _)
  have hBXα_nn : 0 ≤ (3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
      (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hcXα_nn)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (hδ_pos _).le _)
  have hY_bd_u : sobolevNorm 0 (greenOp (Y_int : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε w (v θ₀))) ≤ ENNReal.ofReal BY_u := by
    refine hY_bd_w.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge (hδ_pos s) (hδ_lt1 s).le (by norm_num))
      (Real.rpow_nonneg (hδ_pos s).le _) (hcY1_pos.le.trans (le_max_left _ _))
  have hsub_Bt (p : Fin d → ℝ) (hp : p ∈ H.P_set 0 s)
      (hcp : coreBlock H s p ⊆ coreBlock H' (s + 1) k) :
      omegaTildeBlock H s p ⊆ omegaTildeBlock H' (s + 1) k := by
    have hcard_pos : 0 < (coreBlock H s p).card := by
      rw [coreBlock_def, card_intBlockOfTemplate
        ((Finset.coe_subset.mpr hPs.propC.A_sub_B).trans hPs.propA.B_sub)
        (hPs.propA.P_sub 0 hp)]
      exact hPs.propC.one_le_card
    obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp hcard_pos
    have hn₀_s : n₀ ∈ omegaTildeBlock H s p :=
      intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) p hn₀
    have hn₀_n : n₀ ∈ omegaTildeBlock H' (s + 1) k :=
      intBlockOfTemplate_mono (hC_next.A_sub_B.trans hA_next.B_sub_Btilde) k (hcp hn₀)
    have hBt_inc := hA_next.nest_Btilde 0 k hk_Pn s (Nat.lt_succ_self s) p
      (hag.P_eq 0 s le_rfl ▸ hp) ⟨n₀, Finset.mem_inter.mpr ⟨hn₀_n, hb0.2.1 ▸ hn₀_s⟩⟩
    rwa [← hb0.2.1] at hBt_inc
  have hBt_m := hsub_Bt o_m hom_Ps (hcore_union ▸ Finset.subset_union_left)
  have hBt_p := hsub_Bt o_p hop_Ps (hcore_union ▸ Finset.subset_union_right)
  refine ⟨hz_strip, hY_det, hY_mat_inv, fun hl0 ↦ ?_, fun hl_ne ↦ ?_⟩
  · have hhalf0 : halfVec l_s = 0 := by ext i; simp [hl0]
    have hom_eq : o_m = k := by simp [o_m, hhalf0]
    have hAn_s : A_n = H.A_tpl s := by
      rw [hAn_union]; dsimp only [Am_r, Ap_r]
      simp [hhalf0]
    let X_int := omegaTildeBlock H s k \ coreBlock H s k
    let A_int := coreBlock H s k
    have hA_eq' : coreBlock H' (s + 1) k = A_int := by
      rw [coreBlock_def, show H'.A_tpl (s + 1) = A_n from rfl, hAn_s]; rfl
    have hXY_sub : X_int ⊆ Y_int :=
      Finset.sdiff_subset_sdiff (hom_eq ▸ hBt_m) (hA_eq' ▸ Finset.Subset.rfl)
    obtain ⟨hX_inv_w, hX_0_w, hX_α_w⟩ := ind_good_X_bound hd hv hτ hγ hα₁ hω hW0 hW0_sob hWα_sob
      hε₀ hε hθ₀ hH0 hs hPrev hI (hom_eq ▸ hom_Ps) hw_strip hw_58
    have hdisj_YA : Disjoint Y_int A_int := hA_eq' ▸ Finset.sdiff_disjoint
    have hdist : ∀ i ∈ A_int, ∀ y ∈ Y_int \ X_int,
        (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ ‖i - y‖ := fun i hi y hy ↦ by
      have hy_not : y ∉ omegaTildeBlock H s k := fun hy_in ↦
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hy_in, by
          have hy_nA := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
          rwa [hA_eq'] at hy_nA⟩)
      exact ind_collar_sep hd hτ hγ hε₀ hδ0_γ hI.2.1 hs hPs.propA hPs.propC (hom_eq ▸ hom_Ps)
        hi hy_not
    have hdiff := schurComplement_single_block_diff_le hXY_sub hdisj_YA k hv ω (v θ₀) ε hφ hα₁.le
      hW0.le hBX0_nn hBXα_nn hBY_u_nn
      (by have := scaleN_pos hτ hγ hε₀ hδ0_γ s; positivity) hW0_sob hWα_sob hz_strip
      hX_inv_w hY_inv_w hX_0_w hX_α_w hY_bd_u hdist
    have he2 := e_two_lt_delta_five hd hτ hγ hα₁ hω hW0 hε₀ hε hs hI
    have hE1_lt : 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) ^ 2 *
        BY_u * (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
          ‖ε‖ * W * ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
            (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) * (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))) <
        (deltaSeq γ ε₀ s) ^ (5 : ℝ) := by
      refine lt_of_le_of_lt ?_ he2
      have hnn : 0 ≤ 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
          (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (mul_nonneg (norm_nonneg _) hW0.le))
          (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (norm_nonneg _) hW0.le) hBX0_nn))
      have hsub : 0 ≤ 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
          (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
            (‖ε‖ * W) * BY_u * (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ *
              (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) + ‖ε‖ * W *
              ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
                (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) *
                (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))))
          - 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) ^ 2 * BY_u *
            (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
              ‖ε‖ * W * ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
                (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) *
                (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))) := by
        have heq : 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
            (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
              (‖ε‖ * W) * BY_u * (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ *
                (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) + ‖ε‖ * W *
                ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
                  (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) *
                  (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3))))
            - 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) ^ 2 * BY_u *
              (1 + 2 * ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15)) +
                ‖ε‖ * W * ((3 / 2) * (pertConst α₁).toReal * cXα κ₁ α₁ *
                  (scaleN τ γ ε₀ (s - 1) : ℝ) ^ (3 * α₁) *
                  (deltaSeq γ ε₀ (s - 1)) ^ (-(14 : ℝ) / 3)))
            = 300 ^ α₁ * ((1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3) ^ (-α₁) * (‖ε‖ * W) *
              (1 + ‖ε‖ * W * (2 * cX0 κ₁ * (deltaSeq γ ε₀ (s - 1)) ^ (-(32 : ℝ) / 15))) := by ring
        rw [heq]; exact hnn
      exact sub_nonneg.mp hsub
    have himg_Y : Y_int.image (shiftToReal k) = Bt_n \ A_n := by
      rw [hY_eq]; exact image_shiftToReal_intBlockOfTemplate hY_sub_n hk_L
    have himg_X : X_int.image (shiftToReal k) = H.Btilde_tpl s \ A_n := by
      rw [show X_int = intBlockOfTemplate (H.Btilde_tpl s \ H.A_tpl s) k from
        intBlockOfTemplate_sdiff _ _ _, hAn_s]
      exact image_shiftToReal_intBlockOfTemplate
        ((Finset.coe_subset.mpr Finset.sdiff_subset).trans hPs.propA.Btilde_sub)
        (hPs.propA.P_sub 0 (hom_eq ▸ hom_Ps))
    have himg_A : A_int.image (shiftToReal k) = A_n := by
      rw [← hA_eq', coreBlock_def]; exact image_shiftToReal_intBlockOfTemplate
        ((Finset.coe_subset.mpr (hC_next.A_sub_B.trans hA_next.B_sub_Btilde)).trans
          hA_next.Btilde_sub) hk_L
    dsimp only at hdiff; rw [himg_Y, himg_X, himg_A] at hdiff
    exact ⟨fun u ↦ (hdiff.1 u).trans hE1_lt.le,
      hdiff.2.trans (mul_le_mul_of_nonneg_left hE1_lt.le (sq_nonneg _))⟩
  · have hom_ne_op : o_m ≠ o_p := fun h ↦ hl_ne <| by
      ext i; have hi := congrFun h i
      simp only [o_m, o_p, Pi.sub_apply, Pi.add_apply, halfVec_apply] at hi
      exact_mod_cast (by linarith : (l_s i : ℝ) = 0)
    have hsep_mp : ∀ u ∈ omegaTildeBlock H s o_m, ∀ v' ∈ omegaTildeBlock H s o_p,
        (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ ‖u - v'‖ := fun u hu v' hv' ↦ by
      have h10 := hPs.propA.sep 0 o_m hom_Ps o_p hop_Ps hom_ne_op u hu v' hv'
      have hzt_lb : 2 * (scaleN τ γ ε₀ s : ℝ) ^ 3 - 1 ≤ zetaTildeSeq H s := by
        have hN1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) :=
          Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ s)
        have h35 : (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
          pow_le_pow_right₀ hN1 (by omega)
        by_cases hc2_s : IsCaseC2At H ω τ γ ε₀ 0 (s - 1)
        · linarith [(block_geom_c2 hd hτ hγ hε₀ hδ0_γ hI.2.1 hs hPs.propA hc2_s).2.2.1]
        · exact (block_geom_c1 hd hτ hγ hε₀ hδ0_γ hI.2.1 hs hPs.propA
            ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 (s - 1)).mp hc2_s)).2.2.1
      have hN3_ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 3 :=
        one_le_pow₀ (Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ s))
      linarith
    have hdisj_Bt : Disjoint (omegaTildeBlock H s o_m) (omegaTildeBlock H s o_p) :=
      Finset.disjoint_left.mpr fun n hnm hnp ↦ by
        have h0 := hsep_mp n hnm n hnp; rw [sub_self, norm_zero] at h0
        have hNp : 0 < (scaleN τ γ ε₀ s : ℝ) := Nat.cast_pos.mpr (scaleN_pos hτ hγ hε₀ hδ0_γ s)
        linarith [pow_pos hNp 3]
    have hdisj_A : Disjoint Am_r Ap_r := by
      rw [← hAm_int.2, ← hAp_int.2]
      exact Finset.disjoint_left.mpr fun x hxm hxp ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxm
        obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hxp
        obtain rfl := shiftToReal_injective k heq
        exact Finset.disjoint_left.mp hdisj_Bt
          (intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) o_m hu)
          (intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) o_p hv')
    refine ⟨hdisj_A, ?_⟩
    let Xm_int := omegaTildeBlock H s o_m \ coreBlock H s o_m
    let Xp_int := omegaTildeBlock H s o_p \ coreBlock H s o_p
    let Am_int := coreBlock H s o_m; let Ap_int := coreBlock H s o_p
    have hXm_sub_Y : Xm_int ⊆ Y_int := Finset.subset_iff.mpr fun n hn ↦ by
      obtain ⟨hnm, hncm⟩ := Finset.mem_sdiff.mp hn
      refine Finset.mem_sdiff.mpr ⟨hBt_m hnm, fun hcn ↦ ?_⟩
      rcases Finset.mem_union.mp (hcore_union ▸ hcn) with h1 | h2
      · exact hncm h1
      · exact Finset.disjoint_left.mp hdisj_Bt hnm
          (intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) o_p h2)
    have hXp_sub_Y : Xp_int ⊆ Y_int := Finset.subset_iff.mpr fun n hn ↦ by
      obtain ⟨hnp, hncp⟩ := Finset.mem_sdiff.mp hn
      refine Finset.mem_sdiff.mpr ⟨hBt_p hnp, fun hcn ↦ ?_⟩
      rcases Finset.mem_union.mp (hcore_union ▸ hcn) with h1 | h2
      · exact Finset.disjoint_right.mp hdisj_Bt hnp
          (intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) o_m h1)
      · exact hncp h2
    have hdisj_YA : Disjoint Y_int (Am_int ∪ Ap_int) := hcore_union ▸ Finset.sdiff_disjoint
    obtain ⟨hXm_inv, hXm_0, hXm_α⟩ := ind_good_X_bound hd hv hτ hγ hα₁ hω hW0 hW0_sob hWα_sob
      hε₀ hε hθ₀ hH0 hs hPrev hI hom_Ps hw_strip hw_58
    obtain ⟨hXp_inv, hXp_0, hXp_α⟩ := ind_good_X_bound hd hv hτ hγ hα₁ hω hW0 hW0_sob hWα_sob
      hε₀ hε hθ₀ hH0 hs hPrev hI hop_Ps hw_strip hw_58
    have hdist_m : ∀ i ∈ Am_int, ∀ y ∈ Y_int \ Xm_int,
        (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ ‖i - y‖ := fun i hi y hy ↦ by
      have hy_not : y ∉ omegaTildeBlock H s o_m := fun hy_in ↦
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hy_in, fun hcm ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
            (hcore_union ▸ Finset.mem_union_left _ hcm)⟩)
      exact ind_collar_sep hd hτ hγ hε₀ hδ0_γ hI.2.1 hs hPs.propA hPs.propC hom_Ps hi hy_not
    have hdist_p : ∀ i ∈ Ap_int, ∀ y ∈ Y_int \ Xp_int,
        (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ ‖i - y‖ := fun i hi y hy ↦ by
      have hy_not : y ∉ omegaTildeBlock H s o_p := fun hy_in ↦
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mpr ⟨hy_in, fun hcp ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
            (hcore_union ▸ Finset.mem_union_right _ hcp)⟩)
      exact ind_collar_sep hd hτ hγ hε₀ hδ0_γ hI.2.1 hs hPs.propA hPs.propC hop_Ps hi hy_not
    have hXmAm_eq : Xm_int ∪ Am_int = omegaTildeBlock H s o_m :=
      Finset.sdiff_union_of_subset
        (intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) o_m)
    have hXpAp_eq : Xp_int ∪ Ap_int = omegaTildeBlock H s o_p :=
      Finset.sdiff_union_of_subset
        (intBlockOfTemplate_mono (hPs.propC.A_sub_B.trans hPs.propA.B_sub_Btilde) o_p)
    have hcross : ∀ u ∈ Xm_int ∪ Am_int, ∀ v' ∈ Xp_int ∪ Ap_int,
        (1 / 2) * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ ‖u - v'‖ := by
      rw [hXmAm_eq, hXpAp_eq]; exact hsep_mp
    have hdisj_A_int : Disjoint (Am_int.image (shiftToReal k)) (Ap_int.image (shiftToReal k)) := by
      rwa [hAm_int.2, hAp_int.2]
    have hdiff := schurComplement_two_block_directSum_diff_le hXm_sub_Y hXp_sub_Y hdisj_YA k
      hdisj_A_int hv ω (v θ₀) ε hφ hα₁.le hW0.le hBX0_nn hBXα_nn hBY_u_nn
      (by have := scaleN_pos hτ hγ hε₀ hδ0_γ s; positivity) hW0_sob hWα_sob hz_strip
      hXm_inv hXp_inv hY_inv_w hXm_0 hXm_α hXp_0 hXp_α hY_bd_u hdist_m hdist_p hcross
    have he2 := e_two_lt_delta_five hd hτ hγ hα₁ hω hW0 hε₀ hε hs hI
    have himg_Y : Y_int.image (shiftToReal k) = Bt_n \ (Am_r ∪ Ap_r) := by
      rw [hY_eq, ← hAn_union]; exact image_shiftToReal_intBlockOfTemplate hY_sub_n hk_L
    have himg_Xm : Xm_int.image (shiftToReal k) =
        (H.Btilde_tpl s \ H.A_tpl s).image (· + (-halfVec l_s)) := by
      have hX_sub_n : ((H.Btilde_tpl s \ H.A_tpl s).image (· + (-halfVec l_s)) : Set (Fin d → ℝ)) ⊆
          shiftedLattice (cumShift H'.l_seq (s + 1)) := fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        rw [hcum_s, ← sub_eq_add_neg]
        exact sub_halfVec_mem_shiftedLattice (hPs.propA.Btilde_sub (Finset.sdiff_subset hy))
      simpa [Xm_int, omegaTildeBlock_def, coreBlock_def, intBlockOfTemplate_sdiff, o_m,
        sub_eq_add_neg] using (intBlock_image_translate hX_sub_n hk_L).2
    have himg_Xp : Xp_int.image (shiftToReal k) =
        (H.Btilde_tpl s \ H.A_tpl s).image (· + halfVec l_s) := by
      have hX_sub_n : ((H.Btilde_tpl s \ H.A_tpl s).image (· + halfVec l_s) : Set (Fin d → ℝ)) ⊆
          shiftedLattice (cumShift H'.l_seq (s + 1)) := fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        rw [hcum_s]
        exact add_halfVec_mem_shiftedLattice (hPs.propA.Btilde_sub (Finset.sdiff_subset hy))
      simpa [Xp_int, omegaTildeBlock_def, coreBlock_def, intBlockOfTemplate_sdiff, o_p] using
        (intBlock_image_translate hX_sub_n hk_L).2
    dsimp only at hdiff he2
    revert hdisj_A_int hdiff
    rw [hAm_int.2, hAp_int.2, himg_Y, himg_Xm, himg_Xp]
    intro hdisj_A' hdiff'
    exact ⟨fun u ↦ (hdiff'.1 u).trans he2.le,
      hdiff'.2.trans (mul_le_mul_of_nonneg_left he2.le (sq_nonneg _))⟩

end Step1IndBoundsSection

end Papers.arxiv_2408_01913
