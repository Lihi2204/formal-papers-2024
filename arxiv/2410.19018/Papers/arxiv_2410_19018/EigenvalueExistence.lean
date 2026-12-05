module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19018.SpectralDerivative
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Infinitely Many Real Eigenvalues and Case Studies

Formalization of the spectral existence analysis and bilayer case studies in Section 4 of
Guillermo Federico Umbricht, Diana Rubio, and Domingo Alberto Tarzia, *Bilayer one-dimensional
Convection-Diffusion-Reaction-Source problem. Analytical and numerical solution*,
`arXiv:2410.19018v1` (DOI: `10.1016/j.ijthermalsci.2024.109471`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19018.PhysicalParams.exists_infinite_real_eigenvalues`: intermediate-value
  and root-derivative sign proof that infinitely many real eigenvalues `\lambda` exist whenever
  `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`.
- `Papers.arxiv_2410_19018.feAlCase1Params`,
  `Papers.arxiv_2410_19018.cuPbCase2Params`: Section 4 Case 1 (`Fe–Al`, Table `\ref{PPC1}`) and
  Case 2 (`Cu–Pb`, Table `\ref{PPC2}`) bilayer configurations.
- `Papers.arxiv_2410_19018.feAlCase1_exists_infinite_eigenvalues`,
  `Papers.arxiv_2410_19018.cuPbCase2_exists_infinite_eigenvalues`: existence of unboundedly
  large real eigenvalues and coupled Sturm-Liouville eigenpairs for Cases 1 and 2.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 4 (`\eqref{Tangbis}`--`\eqref{OtroAuxbis}`, Case 1, Case 2, Tables `\ref{PPC1}`--
    `\ref{PPC2}`, lines 560--714): `exists_infinite_real_eigenvalues`, `feAlCase1Params`,
    `cuPbCase2Params`, `feAlCase1_exists_infinite_eigenvalues`,
    `cuPbCase2_exists_infinite_eigenvalues`.
-/

namespace Papers.arxiv_2410_19018

public section

namespace PhysicalParams
/-! ### Existence of Infinitely Many Real Eigenvalues (`Section \ref{Autovalores}`) -/

private lemma ivt_root_of_opp_signs {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hopp : (f a ≤ 0 ∧ 0 ≤ f b) ∨ (f b ≤ 0 ∧ 0 ≤ f a)) :
    ∃ c ∈ Set.Icc a b, f c = 0 := by
  rcases hopp with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact intermediate_value_Icc hab hf ⟨ha, hb⟩
  · exact intermediate_value_Icc' hab hf ⟨hb, ha⟩

private lemma root_of_specP_opp_signs (p : PhysicalParams) {L₀ a b : ℝ}
    (ha_ge : L₀ ≤ a) (hab : a < b)
    (hcontC : ContinuousOn p.charFn (Set.Icc a b))
    (hcontP : ContinuousOn p.specP (Set.Icc a b))
    (hcos_neg : ∀ y ∈ Set.Ioo a b, Real.cos (p.omega2 y * (1 - p.lBar)) < 0)
    (hsign : ∀ x : ℝ, L₀ ≤ x →
      0 < x ^ 2 + p.psi1 ∧ 0 < x ^ 2 + p.psi2 ∧
      (p.specP x = 0 → p.specQ x < 0 → 0 < p.specPDeriv x) ∧
      (p.specP x = 0 → 0 < p.specQ x → p.specPDeriv x < 0))
    (hchar_PQ : ∀ x, p.charFn x =
      p.specP x * Real.sin (p.omega2 x * (1 - p.lBar)) +
        p.specQ x * Real.cos (p.omega2 x * (1 - p.lBar)))
    (ha_val : p.charFn a = p.specP a) (hb_val : p.charFn b = -p.specP b)
    {s : ℝ} (hspm : s = 1 ∨ s = -1)
    (ha_neg : s * p.charFn a < 0) (hb_neg : s * p.charFn b < 0) :
    ∃ r ∈ Set.Icc a b, p.charFn r = 0 := by
  have hP1 : s * p.specP a < 0 := by rwa [ha_val] at ha_neg
  have hP3 : 0 < s * p.specP b := by
    have h1 : s * (-p.specP b) < 0 := by rwa [hb_val] at hb_neg
    linarith only [h1]
  let S := {x ∈ Set.Icc a b | 0 ≤ s * p.specP x}
  have hS_ne : S.Nonempty := ⟨b, ⟨le_of_lt hab, le_refl _⟩, le_of_lt hP3⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  have hP_s_cont : ContinuousOn (fun x ↦ s * p.specP x) (Set.Icc a b) :=
    continuousOn_const.mul hcontP
  have hS_closed : IsClosed S :=
    hP_s_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set d := sInf S
  have hd_mem : d ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hd_ne1 : d ≠ a := by intro h; rw [h] at hd_mem; linarith only [hd_mem.2, hP1]
  have hd_gt1 : a < d := lt_of_le_of_ne hd_mem.1.1 (Ne.symm hd_ne1)
  have hd_s_eq0 : s * p.specP d = 0 := by
    by_contra hne0
    have hd_pos : 0 < s * p.specP d := lt_of_le_of_ne hd_mem.2 (Ne.symm hne0)
    obtain ⟨r, hr, hr0⟩ := ivt_root_of_opp_signs (le_of_lt hd_gt1)
      (hP_s_cont.mono (Set.Icc_subset_Icc_right hd_mem.1.2))
      (Or.inl ⟨le_of_lt hP1, le_of_lt hd_pos⟩)
    have hr_mem : r ∈ S := ⟨⟨hr.1, le_trans hr.2 hd_mem.1.2⟩, le_of_eq hr0.symm⟩
    have hrd : r = d := le_antisymm hr.2 (csInf_le hS_bdd hr_mem)
    rw [hrd] at hr0
    exact hne0 hr0
  have hs_ne : s ≠ 0 := by rcases hspm with rfl | rfl <;> norm_num
  have hd_eq0 : p.specP d = 0 := (mul_eq_zero.mp hd_s_eq0).resolve_left hs_ne
  have hd_ne3 : d ≠ b := by
    intro h; rw [h] at hd_eq0; simp only [hd_eq0, mul_zero] at hP3; linarith only [hP3]
  have hd_lt3 : d < b := lt_of_le_of_ne hd_mem.1.2 hd_ne3
  have hd_ge : L₀ ≤ d := le_trans ha_ge hd_mem.1.1
  have hds := hsign d hd_ge
  by_cases hcd_nn : 0 ≤ s * p.charFn d
  · have hopp : (p.charFn a ≤ 0 ∧ 0 ≤ p.charFn d) ∨ (p.charFn d ≤ 0 ∧ 0 ≤ p.charFn a) := by
      rcases hspm with rfl | rfl
      · exact Or.inl ⟨by linarith only [ha_neg], by linarith only [hcd_nn]⟩
      · exact Or.inr ⟨by linarith only [hcd_nn], by linarith only [ha_neg]⟩
    obtain ⟨r, hr, hroot⟩ := ivt_root_of_opp_signs (le_of_lt hd_gt1)
      (hcontC.mono (Set.Icc_subset_Icc_right hd_mem.1.2)) hopp
    exact ⟨r, ⟨hr.1, le_trans hr.2 hd_mem.1.2⟩, hroot⟩
  · have hcd_neg : s * p.charFn d < 0 := lt_of_not_ge hcd_nn
    have hcosd := hcos_neg d ⟨hd_gt1, hd_lt3⟩
    have hcd_eq : p.charFn d = p.specQ d * Real.cos (p.omega2 d * (1 - p.lBar)) := by
      rw [hchar_PQ, hd_eq0]; ring
    have hQd_pos : 0 < s * p.specQ d := by
      have hmul : 0 < (s * p.specQ d) * (-Real.cos (p.omega2 d * (1 - p.lBar))) := by
        have heq : (s * p.specQ d) * (-Real.cos (p.omega2 d * (1 - p.lBar))) =
            -(s * p.charFn d) := by
          rw [hcd_eq]; ring
        linarith only [heq, hcd_neg]
      exact pos_of_mul_pos_left hmul (by linarith only [hcosd])
    have hs_deriv_neg : s * p.specPDeriv d < 0 := by
      rcases hspm with rfl | rfl
      · have hd := hds.2.2.2 hd_eq0 (by linarith only [hQd_pos])
        linarith only [hd]
      · have hd := hds.2.2.1 hd_eq0 (by linarith only [hQd_pos])
        linarith only [hd]
    have hderiv := (p.hasDerivAt_specP hds.1 hds.2.1).const_mul s
    have hev := (hderiv.tendsto_slope_zero_left).eventually (Iio_mem_nhds hs_deriv_neg)
    obtain ⟨u, hu_neg, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
    have hu_lt0 : u < 0 := hu_neg
    set t := -min ((-u) / 2) ((d - a) / 2)
    have ht_pos_neg : 0 < min ((-u) / 2) ((d - a) / 2) :=
      lt_min (half_pos (neg_pos.mpr hu_lt0)) (half_pos (sub_pos.mpr hd_gt1))
    have ht_neg : t < 0 := neg_lt_zero.mpr ht_pos_neg
    have hu_lt_t : u < t := by
      dsimp only [t]; linarith only [min_le_left ((-u) / 2) ((d - a) / 2), hu_lt0]
    have hslope : t⁻¹ • (s * p.specP (d + t) - s * p.specP d) < 0 := hu ⟨hu_lt_t, ht_neg⟩
    rw [smul_eq_mul, hd_s_eq0, sub_zero] at hslope
    have hy_pos : 0 < s * p.specP (d + t) := by
      by_contra hle
      exact absurd (mul_nonneg_of_nonpos_of_nonpos (le_of_lt (inv_lt_zero.mpr ht_neg))
        (not_lt.mp hle)) (not_le.mpr hslope)
    have hy_gt_a : a < d + t := by
      dsimp only [t]; linarith only [min_le_right ((-u) / 2) ((d - a) / 2), hd_gt1]
    have hy_lt_d : d + t < d := by linarith only [ht_neg]
    have hy_mem : d + t ∈ S :=
      ⟨⟨le_of_lt hy_gt_a, le_trans (le_of_lt hy_lt_d) hd_mem.1.2⟩, le_of_lt hy_pos⟩
    exact absurd (csInf_le hS_bdd hy_mem) (not_le.mpr hy_lt_d)

/-- **Section 4 Existence of Infinitely Many Real Eigenvalues (`Section \ref{Autovalores}`)**:
Whenever `1 + \bar{R} Pe₁ / \bar{\alpha} > 0` (in particular whenever `\beta₁ ≥ 0`), for every
bound `M : ℝ` there exists a real eigenvalue `\lambda > M` solving the characteristic equation
and yielding a coupled bilayer Sturm-Liouville eigenpair `(spatialMode1, regSpatialMode2)`. -/
theorem exists_infinite_real_eigenvalues (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) (M : ℝ) :
    ∃ lam : ℝ, M < lam ∧
      0 < lam ^ 2 + p.psi1 ∧
      0 < lam ^ 2 + p.psi2 ∧
      p.charFn lam = 0 ∧
      p.IsSturmLiouvilleEigenpair lam (p.spatialMode1 lam) (p.regSpatialMode2 lam) := by
  rcases p.specPDeriv_sign_of_root hdet with ⟨L₀, hL₀, hsign⟩
  have h1ml : 0 < 1 - p.lBar := sub_pos.mpr p.lBar_lt_one
  let L₁ := max L₀ (max M 0 + 1)
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le hL₀ (le_max_left _ _)
  have hML₁ : M < L₁ := by
    have hM0 : M ≤ max M 0 := le_max_left M 0
    have hM1 : max M 0 + 1 ≤ L₁ := le_max_right _ _
    linarith only [hM0, hM1]
  have hL₁_p2 : 0 < L₁ ^ 2 + p.psi2 := (hsign L₁ (le_max_left _ _)).2.1
  obtain ⟨k, hk⟩ := exists_nat_gt (p.omega2 L₁ * (1 - p.lBar) / (2 * Real.pi))
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_gt : p.omega2 L₁ * (1 - p.lBar) < (k : ℝ) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp hk
  let base : ℝ := (k : ℝ) * (2 * Real.pi)
  let pt : ℕ → ℝ := fun m ↦
    Real.sqrt (((base + (m : ℝ) * (Real.pi / 2)) / (1 - p.lBar)) ^ 2 - p.psi2)
  have hbase_nn : 0 ≤ base := by positivity
  have hpt_prop : ∀ m : ℕ, L₁ < pt m ∧ p.omega2 (pt m) * (1 - p.lBar) =
      base + (m : ℝ) * (Real.pi / 2) := by
    intro m
    let θ := base + (m : ℝ) * (Real.pi / 2)
    have hθ_gt : p.omega2 L₁ * (1 - p.lBar) < θ := by
      dsimp only [θ, base]
      have : 0 ≤ (m : ℝ) * (Real.pi / 2) := by positivity
      linarith only [hk_gt, this]
    have hθ_pos : 0 < θ := lt_of_lt_of_le
      (mul_pos (p.omega2_pos hL₁_p2) h1ml) (le_of_lt hθ_gt)
    have hq_gt : p.omega2 L₁ < θ / (1 - p.lBar) := (lt_div_iff₀ h1ml).mpr hθ_gt
    have hq_sq : L₁ ^ 2 + p.psi2 < (θ / (1 - p.lBar)) ^ 2 := by
      have hsq : p.omega2 L₁ ^ 2 < (θ / (1 - p.lBar)) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_pos (p.omega2_pos hL₁_p2), abs_of_pos (div_pos hθ_pos h1ml)]
          exact hq_gt)
      rwa [p.omega2_sq (le_of_lt hL₁_p2)] at hsq
    have hrad_gt : L₁ ^ 2 < (θ / (1 - p.lBar)) ^ 2 - p.psi2 := by linarith only [hq_sq]
    have hrad_pos : 0 < (θ / (1 - p.lBar)) ^ 2 - p.psi2 :=
      lt_trans (sq_pos_of_pos hL₁_pos) hrad_gt
    have hpt_gt : L₁ < pt m := by
      dsimp only [pt, θ]
      rw [← Real.sqrt_sq (le_of_lt hL₁_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg L₁) hrad_gt
    refine ⟨hpt_gt, ?_⟩
    have hω_eq : p.omega2 (pt m) = θ / (1 - p.lBar) := by
      rw [p.omega2_def]
      dsimp only [pt, θ]
      rw [Real.sq_sqrt (le_of_lt hrad_pos), sub_add_cancel,
        Real.sqrt_sq (le_of_lt (div_pos hθ_pos h1ml))]
    rw [hω_eq, div_mul_cancel₀ _ (ne_of_gt h1ml)]
  have hpt_mono : ∀ m : ℕ, pt m ≤ pt (m + 1) := fun m ↦ by
    dsimp only [pt]
    apply Real.sqrt_le_sqrt
    refine sub_le_sub_right ?_ p.psi2
    have hnum : base + (m : ℝ) * (Real.pi / 2) ≤ base + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
      push_cast; linarith only [Real.pi_pos]
    have hnn : 0 ≤ (base + (m : ℝ) * (Real.pi / 2)) / (1 - p.lBar) :=
      div_nonneg (add_nonneg hbase_nn (by positivity)) (le_of_lt h1ml)
    exact pow_le_pow_left₀ hnn (div_le_div_of_nonneg_right hnum (le_of_lt h1ml)) 2
  have ha01 : pt 0 ≤ pt 1 := hpt_mono 0
  have ha12 : pt 1 ≤ pt 2 := hpt_mono 1
  have ha23 : pt 2 ≤ pt 3 := hpt_mono 2
  have ha02 : pt 0 ≤ pt 2 := le_trans ha01 ha12
  have ha13 : pt 1 ≤ pt 3 := le_trans ha12 ha23
  have ha03 : pt 0 ≤ pt 3 := le_trans ha02 ha23
  have hcont03 : ContinuousOn p.charFn (Set.Icc (pt 0) (pt 3)) := by
    have h0 := hsign (pt 0) (le_trans (le_max_left _ _) (le_of_lt (hpt_prop 0).1))
    exact p.charFn_continuousOn h0.1 h0.2.1
      (le_of_lt (lt_trans hL₁_pos (hpt_prop 0).1))
  have hchar_PQ := p.charFn_eq_specP_specQ
  have h1_val : p.charFn (pt 1) = p.specP (pt 1) := by
    rw [hchar_PQ, (hpt_prop 1).2]
    have harg : base + (1 : ℕ) * (Real.pi / 2) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      dsimp only [base]; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have h3_val : p.charFn (pt 3) = -p.specP (pt 3) := by
    rw [hchar_PQ, (hpt_prop 3).2]
    have harg : base + (3 : ℕ) * (Real.pi / 2) =
        (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      dsimp only [base]; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have finish : ∀ c ∈ Set.Icc (pt 0) (pt 3), p.charFn c = 0 →
      ∃ lam : ℝ, M < lam ∧ 0 < lam ^ 2 + p.psi1 ∧ 0 < lam ^ 2 + p.psi2 ∧
        p.charFn lam = 0 ∧
        p.IsSturmLiouvilleEigenpair lam (p.spatialMode1 lam) (p.regSpatialMode2 lam) := by
    intro c hc hroot
    have hc_gt_L₁ : L₁ < c := lt_of_lt_of_le (hpt_prop 0).1 hc.1
    have hc_large := hsign c (le_trans (le_max_left _ _) (le_of_lt hc_gt_L₁))
    exact ⟨c, lt_trans hML₁ hc_gt_L₁, hc_large.1, hc_large.2.1, hroot,
      p.isSturmLiouvilleEigenpair_of_charFn_eq_zero hc_large.1 hc_large.2.1 hroot⟩
  by_cases h01 : (p.charFn (pt 0) ≤ 0 ∧ 0 ≤ p.charFn (pt 1)) ∨
      (p.charFn (pt 1) ≤ 0 ∧ 0 ≤ p.charFn (pt 0))
  · obtain ⟨c, hc, hroot⟩ :=
      ivt_root_of_opp_signs ha01 (hcont03.mono (Set.Icc_subset_Icc_right ha13)) h01
    exact finish c ⟨hc.1, le_trans hc.2 ha13⟩ hroot
  by_cases h12 : (p.charFn (pt 1) ≤ 0 ∧ 0 ≤ p.charFn (pt 2)) ∨
      (p.charFn (pt 2) ≤ 0 ∧ 0 ≤ p.charFn (pt 1))
  · obtain ⟨c, hc, hroot⟩ :=
      ivt_root_of_opp_signs ha12 (hcont03.mono (Set.Icc_subset_Icc ha01 ha23)) h12
    exact finish c ⟨le_trans ha01 hc.1, le_trans hc.2 ha23⟩ hroot
  by_cases h23 : (p.charFn (pt 2) ≤ 0 ∧ 0 ≤ p.charFn (pt 3)) ∨
      (p.charFn (pt 3) ≤ 0 ∧ 0 ≤ p.charFn (pt 2))
  · obtain ⟨c, hc, hroot⟩ :=
      ivt_root_of_opp_signs ha23 (hcont03.mono (Set.Icc_subset_Icc_left ha02)) h23
    exact finish c ⟨le_trans ha02 hc.1, hc.2⟩ hroot
  have h13_lt : pt 1 < pt 3 := by
    have hθ : p.omega2 (pt 1) * (1 - p.lBar) < p.omega2 (pt 3) * (1 - p.lBar) := by
      rw [(hpt_prop 1).2, (hpt_prop 3).2]
      linarith only [Real.pi_pos]
    have hω_lt : p.omega2 (pt 1) < p.omega2 (pt 3) := (mul_lt_mul_iff_left₀ h1ml).mp hθ
    rw [p.omega2_def, p.omega2_def] at hω_lt
    have hsq : (pt 1) ^ 2 < (pt 3) ^ 2 := by
      by_contra hge
      have hle : (pt 3) ^ 2 ≤ (pt 1) ^ 2 := le_of_not_gt hge
      have := Real.sqrt_le_sqrt
        (show (pt 3) ^ 2 + p.psi2 ≤ (pt 1) ^ 2 + p.psi2 by linarith only [hle])
      linarith only [hω_lt, this]
    have h1_nn : 0 ≤ pt 1 := le_of_lt (lt_trans hL₁_pos (hpt_prop 1).1)
    have h3_nn : 0 ≤ pt 3 := le_of_lt (lt_trans hL₁_pos (hpt_prop 3).1)
    nlinarith only [hsq, h1_nn, h3_nn]
  have hP_cont : ContinuousOn p.specP (Set.Icc (pt 1) (pt 3)) := by
    intro y hy
    have hy_ge : L₀ ≤ y := le_trans (le_max_left _ _)
      (le_of_lt (lt_of_lt_of_le (hpt_prop 0).1 (le_trans ha01 hy.1)))
    have hys := hsign y hy_ge
    exact (p.hasDerivAt_specP hys.1 hys.2.1).continuousAt.continuousWithinAt
  have hcos_neg : ∀ y ∈ Set.Ioo (pt 1) (pt 3), Real.cos (p.omega2 y * (1 - p.lBar)) < 0 := by
    intro y hy
    have hy_ge : L₀ ≤ y := le_trans (le_max_left _ _)
      (le_of_lt (lt_of_lt_of_le (hpt_prop 0).1 (le_trans ha01 (le_of_lt hy.1))))
    have hyp2 := (hsign y hy_ge).2.1
    have h1_ge : L₀ ≤ pt 1 := le_trans (le_max_left _ _) (le_of_lt (hpt_prop 1).1)
    have h1_nn : 0 ≤ pt 1 := le_of_lt (lt_trans hL₁_pos (hpt_prop 1).1)
    have hy_nn : 0 ≤ y := le_of_lt (lt_of_lt_of_le hL₀ hy_ge)
    have hω_gt : p.omega2 (pt 1) < p.omega2 y := by
      rw [p.omega2_def, p.omega2_def]
      apply Real.sqrt_lt_sqrt (le_of_lt (hsign (pt 1) h1_ge).2.1)
      have hsq : (pt 1) ^ 2 < y ^ 2 := sq_lt_sq' (by linarith only [h1_nn, hy.1]) hy.1
      linarith only [hsq]
    have hω_lt : p.omega2 y < p.omega2 (pt 3) := by
      rw [p.omega2_def, p.omega2_def]
      apply Real.sqrt_lt_sqrt (le_of_lt hyp2)
      have hsq : y ^ 2 < (pt 3) ^ 2 := sq_lt_sq' (by linarith only [hy_nn, hy.2]) hy.2
      linarith only [hsq]
    have hθ_gt : base + Real.pi / 2 < p.omega2 y * (1 - p.lBar) := by
      have h1eq : p.omega2 (pt 1) * (1 - p.lBar) = base + Real.pi / 2 := by
        rw [(hpt_prop 1).2]; dsimp only [base]; ring
      rw [← h1eq]; exact mul_lt_mul_of_pos_right hω_gt h1ml
    have hθ_lt : p.omega2 y * (1 - p.lBar) < base + 3 * Real.pi / 2 := by
      have h3eq : p.omega2 (pt 3) * (1 - p.lBar) = base + 3 * Real.pi / 2 := by
        rw [(hpt_prop 3).2]; dsimp only [base]; ring
      rw [← h3eq]; exact mul_lt_mul_of_pos_right hω_lt h1ml
    have hshift : p.omega2 y * (1 - p.lBar) =
        (p.omega2 y * (1 - p.lBar) - base) + (k : ℝ) * (2 * Real.pi) := by
      dsimp only [base]; ring
    rw [hshift, Real.cos_add_nat_mul_two_pi]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith only [hθ_gt]) (by linarith only [hθ_lt])
  have h1_ge : L₀ ≤ pt 1 := le_trans (le_max_left _ _) (le_of_lt (hpt_prop 1).1)
  have hcont13 : ContinuousOn p.charFn (Set.Icc (pt 1) (pt 3)) :=
    hcont03.mono (Set.Icc_subset_Icc_left ha01)
  rcases lt_trichotomy (p.charFn (pt 1)) 0 with h1_neg | h1_zero | h1_pos
  · have h2_neg : p.charFn (pt 2) < 0 :=
      lt_of_not_ge fun h2_ge ↦ h12 (Or.inl ⟨le_of_lt h1_neg, h2_ge⟩)
    have h3_neg : p.charFn (pt 3) < 0 :=
      lt_of_not_ge fun h3_ge ↦ h23 (Or.inl ⟨le_of_lt h2_neg, h3_ge⟩)
    obtain ⟨r, hr, hroot⟩ := p.root_of_specP_opp_signs h1_ge h13_lt hcont13 hP_cont hcos_neg
      hsign hchar_PQ h1_val h3_val (Or.inl rfl) (by linarith only [h1_neg])
      (by linarith only [h3_neg])
    exact finish r ⟨le_trans ha01 hr.1, hr.2⟩ hroot
  · exact finish (pt 1) ⟨ha01, ha13⟩ h1_zero
  · have h2_pos : 0 < p.charFn (pt 2) :=
      lt_of_not_ge fun h2_le ↦ h12 (Or.inr ⟨h2_le, le_of_lt h1_pos⟩)
    have h3_pos : 0 < p.charFn (pt 3) :=
      lt_of_not_ge fun h3_le ↦ h23 (Or.inr ⟨h3_le, le_of_lt h2_pos⟩)
    obtain ⟨r, hr, hroot⟩ := p.root_of_specP_opp_signs h1_ge h13_lt hcont13 hP_cont hcos_neg
      hsign hchar_PQ h1_val h3_val (Or.inr rfl) (by linarith only [h1_pos])
      (by linarith only [h3_pos])
    exact finish r ⟨le_trans ha01 hr.1, hr.2⟩ hroot

end PhysicalParams

/-! ### Section 4 Case Studies (`Fe–Al` Table `\ref{PPC1}` and `Cu–Pb` Table `\ref{PPC2}`) -/

/-- Case 1 (`Fe–Al` bilayer, Table `\ref{PPC1}`):
`α₁ = 0.20451e-4`, `α₂ = 0.84010e-4`, `κ₁ = 73`, `κ₂ = 204`, `L = 1`, `l = 0.4`,
`h₁ = 12`, `h₂ = 10`, `β₁ = 0.001`, `β₂ = 0.002`, `ν₁ = 10`, `ν₂ = 20`, `R = 0.05`. -/
@[expose] noncomputable def feAlCase1Params : PhysicalParams where
  L := 1
  l := 2 / 5
  α₁ := 0.20451e-4
  α₂ := 0.84010e-4
  β₁ := 1 / 1000
  β₂ := 2 / 1000
  ν₁ := 10
  ν₂ := 20
  κ₁ := 73
  κ₂ := 204
  h₁ := 12
  h₂ := 10
  ρ₁ := 73 / 0.20451e-4
  ρ₂ := 204 / 0.84010e-4
  C₁ := 1
  C₂ := 1
  R := 1 / 20
  T_r := 1
  hL := one_pos
  hl₀ := by norm_num
  hlL := by norm_num
  hα₁ := by norm_num
  hα₂ := by norm_num
  hκ₁ := by norm_num
  hκ₂ := by norm_num
  hρ₁ := by norm_num
  hρ₂ := by norm_num
  hC₁ := one_pos
  hC₂ := one_pos
  hR := by norm_num
  hTr := one_pos
  hdiff₁ := by norm_num
  hdiff₂ := by norm_num

/-- Case 2 (`Cu–Pb` bilayer, Table `\ref{PPC2}`):
`α₁ = 1.12530e-4`, `α₂ = 0.23673e-4`, `κ₁ = 386`, `κ₂ = 35`, `L = 2`, `l = 0.8`,
`h₁ = 10`, `h₂ = 12`, `β₁ = 0.002`, `β₂ = 0.001`, `ν₁ = 1`, `ν₂ = 2`, `R = 0.07`. -/
@[expose] noncomputable def cuPbCase2Params : PhysicalParams where
  L := 2
  l := 4 / 5
  α₁ := 1.12530e-4
  α₂ := 0.23673e-4
  β₁ := 2 / 1000
  β₂ := 1 / 1000
  ν₁ := 1
  ν₂ := 2
  κ₁ := 386
  κ₂ := 35
  h₁ := 10
  h₂ := 12
  ρ₁ := 386 / 1.12530e-4
  ρ₂ := 35 / 0.23673e-4
  C₁ := 1
  C₂ := 1
  R := 7 / 100
  T_r := 1
  hL := by norm_num
  hl₀ := by norm_num
  hlL := by norm_num
  hα₁ := by norm_num
  hα₂ := by norm_num
  hκ₁ := by norm_num
  hκ₂ := by norm_num
  hρ₁ := by norm_num
  hρ₂ := by norm_num
  hC₁ := one_pos
  hC₂ := one_pos
  hR := by norm_num
  hTr := one_pos
  hdiff₁ := by norm_num
  hdiff₂ := by norm_num

/-- **Section 4 Case 1 (`Fe–Al`) Spectral Existence**:
For every bound `M : ℝ`, Case 1 (`feAlCase1Params`) admits a real eigenvalue `\lambda > M`. -/
theorem feAlCase1_exists_infinite_eigenvalues (M : ℝ) :
    ∃ lam : ℝ, M < lam ∧
      feAlCase1Params.charFn lam = 0 ∧
      feAlCase1Params.IsSturmLiouvilleEigenpair lam
        (feAlCase1Params.spatialMode1 lam) (feAlCase1Params.regSpatialMode2 lam) := by
  have hdet : 0 < 1 + feAlCase1Params.RBar * feAlCase1Params.pe1 / feAlCase1Params.alphaBar := by
    rw [PhysicalParams.RBar_def, PhysicalParams.pe1_def, PhysicalParams.alphaBar_def]
    simp only [feAlCase1Params]
    norm_num
  obtain ⟨lam, hM, _, _, hroot, heig⟩ :=
    feAlCase1Params.exists_infinite_real_eigenvalues hdet M
  exact ⟨lam, hM, hroot, heig⟩

/-- **Section 4 Case 2 (`Cu–Pb`) Spectral Existence**:
For every bound `M : ℝ`, Case 2 (`cuPbCase2Params`) admits a real eigenvalue `\lambda > M`. -/
theorem cuPbCase2_exists_infinite_eigenvalues (M : ℝ) :
    ∃ lam : ℝ, M < lam ∧
      cuPbCase2Params.charFn lam = 0 ∧
      cuPbCase2Params.IsSturmLiouvilleEigenpair lam
        (cuPbCase2Params.spatialMode1 lam) (cuPbCase2Params.regSpatialMode2 lam) := by
  have hdet : 0 < 1 + cuPbCase2Params.RBar * cuPbCase2Params.pe1 / cuPbCase2Params.alphaBar := by
    rw [PhysicalParams.RBar_def, PhysicalParams.pe1_def, PhysicalParams.alphaBar_def]
    simp only [cuPbCase2Params]
    norm_num
  obtain ⟨lam, hM, _, _, hroot, heig⟩ :=
    cuPbCase2Params.exists_infinite_real_eigenvalues hdet M
  exact ⟨lam, hM, hroot, heig⟩

end

end Papers.arxiv_2410_19018
