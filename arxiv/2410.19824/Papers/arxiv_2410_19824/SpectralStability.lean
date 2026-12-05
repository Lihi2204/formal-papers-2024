module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19824.PruferShooting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Stability Dichotomy for Wind-Switch Traveling Fronts

Formalization of Proposition 2 (Section 6.2, `main.tex:438-480`) of Chandrasekhar, Jones, Barker,
and Linn (`arXiv:2410.19824v1`):

1. **Case 1 (`type1_no_nonneg_eigenvalue`, `main.tex:441-476`)**: for convergent-wind Type 1
   intersections (`β < α`), the comparison solution `φ₀` initialized at `(u'(0), u''(0⁻))` stays
   strictly positive and grows unboundedly at `+∞`, ruling out any eigenvalue `ω ≥ 0` via
   Sturm–Picone comparison and weighted Wronskian monotonicity.
2. **Case 2 (`type2_exists_pos_eigenvalue`, `main.tex:477-480`)**: for divergent-wind Type 2
   intersections (`α < β`), `φ₀` crosses zero on `(0, ∞)`; Prüfer phase shooting on `[-R, R]`
   across `ω ∈ (0, Ω_max]` yields a positive Dirichlet ground state on `[-R, R]` for all large `R`,
   and passing to a subsequence `R_n → ∞` produces a strictly positive decaying eigenfunction with
   unstable eigenvalue `ω > 0`.

## Main declarations

* `Papers.arxiv_2410_19824.type1_no_nonneg_eigenvalue`
* `Papers.arxiv_2410_19824.type2_exists_pos_eigenvalue`

## Source correspondence

* Section 6.2, Proposition 2 (`main.tex:438-439`), Case 1 (`main.tex:441-476`):
  `type1_no_nonneg_eigenvalue`.
* Section 6.2, Proposition 2 (`main.tex:438-439`), Case 2 (`main.tex:477-480`):
  `type2_exists_pos_eigenvalue`.

## Formalization Notes

* Section 6.2 (`main.tex:437`) swaps `α < β` and `β < α` in the introductory sentence; Case 1
  (`α > β`) is Type 1 (spectrally stable) and Case 2 (`α < β`) is Type 2 (spectrally unstable).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Proposition 2, Case 1: Type 1 Fronts Are Spectrally Stable -/

section Type1Stability

/-- **Proposition 2, Case 1 (`β < α`, Type 1 intersections)**: a convergent-wind traveling front
admits no eigenvalue `ω ≥ 0` in the closed right half-plane. -/
theorem type1_no_nonneg_eigenvalue {f : ℝ → ℝ} {u₁ u₂ α β c ω : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : IsType1Intersection α β)
    (hu : IsWindSwitchFront f u₂ α β c u) (hω : 0 ≤ ω) :
    ¬ IsLinearizedEigenvalue f α β c u ω := by
  rintro ⟨p, hp, ⟨z_ne, hp_ne⟩, hp_bot, hp_top, hdp_bot, hdp_top⟩
  let φ₀ := phiZero f α β c u
  have hφ₀_sol : IsLinearizedEigenSol f α β c 0 u φ₀ :=
    (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c 0 (deriv u 0)
      (-(c - α) * deriv u 0 - f (u 0))).1
  obtain ⟨hφ₀_pos, hφ₀_top⟩ := phiZero_pos_and_tendsto_atTop_of_type1 hf hαβ hu
  obtain ⟨hbot1, hbot2⟩ := tendsto_slWeight_mul_deriv_front_atBot hf hu
  have hW_bot : Tendsto (fun z ↦ slWeight α β c z *
      (φ₀ z * deriv p z - deriv φ₀ z * p z)) atBot (𝓝 0) := by
    have hev : (fun z ↦ slWeight α β c z * (φ₀ z * deriv p z - deriv φ₀ z * p z)) =ᶠ[atBot]
        fun z ↦ (slWeight α β c z * deriv u z) * deriv p z -
          (slWeight α β c z * deriv (deriv u) z) * p z := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
      have hφeq : EqOn φ₀ (deriv u) (Iio 0) := fun t ht ↦
        phiZero_eq_deriv_of_nonpos hf.2.2.1 hu ht.le
      have hdφ : deriv φ₀ z = deriv (deriv u) z :=
        Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hz) fun t ht ↦ hφeq ht)
      rw [hφeq hz, hdφ]; ring
    exact (((hbot1.mul hdp_bot).sub (hbot2.mul hp_bot)).congr' hev.symm).trans_eq (by ring_nf)
  have hp_sl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous hp
  have hφ_sl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous hφ₀_sol
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · let W : ℝ → ℝ := fun z ↦ slWeight α β c z * (φ₀ z * deriv p z - deriv φ₀ z * p z)
    have hW_const : ∀ z : ℝ, W z = W 0 := fun z ↦ by
      have h := hφ_sl.scalarWronskian_eq hp_sl ordConnected_univ (mem_univ 0) (mem_univ z)
      rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply] at h
      dsimp [W]; linarith
    have hW0 : W 0 = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun z ↦ (hW_const z).symm) hW_bot
    let k : ℝ := p 0 / φ₀ 0
    have hp_eq : p = fun z ↦ k * φ₀ z := funext fun z ↦
      (ODE.eq_on_Icc_of_isSturmLiouvilleSolOn
        (continuous_slWeight α β c).continuousOn
        (continuous_slPotential hf.2.2.1 hu.1.continuous α β c 0).continuousOn
        (hp_sl.mono (subset_univ _)) ((hφ_sl.const_mul k).mono (subset_univ _))
        (a := min z 0) (b := max z 0) (t₀ := 0)
        ⟨min_le_right z 0, le_max_right z 0⟩
        (by dsimp [k]; rw [div_mul_cancel₀ _ (hφ₀_pos 0).ne'])
        (by
          have h0 : φ₀ 0 * deriv p 0 - deriv φ₀ 0 * p 0 = 0 := by
            have := hW0; dsimp [W] at this
            rw [slWeight_of_nonpos α β c le_rfl] at this
            exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
          dsimp [k]; rw [div_mul_eq_mul_div, eq_div_iff (hφ₀_pos 0).ne']; linarith [h0])
        z ⟨min_le_left z 0, le_max_left z 0⟩).1
    have hk_ne : k ≠ 0 := fun hk ↦ hp_ne (by rw [hp_eq]; simp [hk])
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · exact not_tendsto_atBot_of_tendsto_nhds hp_top
        (by rw [hp_eq]; exact hφ₀_top.const_mul_atTop_of_neg hk_neg)
    · exact not_tendsto_atTop_of_tendsto_nhds hp_top
        (by rw [hp_eq]; exact hφ₀_top.const_mul_atTop hk_pos)
  · have hno_zero : ∀ z : ℝ, p z ≠ 0 := by
      by_contra hex; push Not at hex
      have hpair : ∀ {a b : ℝ}, a < b → p a = 0 → p b = 0 → False := fun {a b} hab hpa hpb ↦ by
        have hp_nontriv : ∃ t ∈ Icc a b, p t ≠ 0 := by
          by_contra hall; push Not at hall
          have hzero_all := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn
            (continuous_slWeight α β c).continuousOn
            (continuous_slPotential hf.2.2.1 hu.1.continuous α β c ω).continuousOn
            (hp_sl.mono (subset_univ _))
            ((ODE.isSturmLiouvilleSolOn_zero fun t _ ↦ slWeight_pos α β c t).mono (subset_univ _))
            (a := min a z_ne) (b := max b z_ne) (t₀ := a)
            ⟨min_le_left a z_ne, (le_max_left b z_ne).trans' hab.le⟩
            (hall a ⟨le_rfl, hab.le⟩)
            (by
              have hd0 : deriv p a = 0 := by
                have hd_w : HasDerivWithinAt p 0 (Icc a b) a :=
                  (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr
                    (fun t ht ↦ hall t ht) (hall a ⟨le_rfl, hab.le⟩)
                exact (uniqueDiffOn_Icc hab a ⟨le_rfl, hab.le⟩).eq_deriv (Icc a b)
                  (hp.1 a).hasDerivAt.hasDerivWithinAt hd_w
              simp [hd0])
            z_ne ⟨min_le_right a z_ne, le_max_right b z_ne⟩
          exact hp_ne hzero_all.1
        obtain ⟨t₁, ht₁_mem, hpt₁⟩ := hp_nontriv
        obtain ⟨t₀, _, hφt₀⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hab
          (continuous_slWeight α β c).continuousOn
          (continuous_slPotential hf.2.2.1 hu.1.continuous α β c ω).continuousOn
          (continuous_slWeight α β c).continuousOn
          (continuous_slPotential hf.2.2.1 hu.1.continuous α β c 0).continuousOn
          (fun _ _ ↦ le_rfl)
          (fun t _ ↦ by
            rw [slPotential_apply, slPotential_apply]; nlinarith [slWeight_pos α β c t])
          (hp_sl.mono (subset_univ _)) (hφ_sl.mono (subset_univ _)) hpa hpb
          ⟨t₁, ht₁_mem, by
            rw [slPotential_apply, slPotential_apply]; nlinarith [slWeight_pos α β c t₁], hpt₁⟩
        exact (hφ₀_pos t₀).ne' hφt₀
      obtain ⟨z₀, hpz₀⟩ := hex
      have hne_z₀ : z_ne ≠ z₀ := fun h ↦ hp_ne (h ▸ hpz₀)
      let sgn : ℝ := if 0 < p z_ne then 1 else -1
      have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
      let q : ℝ → ℝ := fun z ↦ sgn * p z
      have hq_sol : IsLinearizedEigenSol f α β c ω u q := hp.const_mul sgn
      have hq_sl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous hq_sol
      have hq_zne_pos : 0 < q z_ne := by
        dsimp [q, sgn]; split_ifs with h
        · simpa using h
        · have hlt : p z_ne < 0 := lt_of_le_of_ne (not_lt.mp h) hp_ne
          linarith
      have hqz₀ : q z₀ = 0 := by dsimp [q]; rw [hpz₀, mul_zero]
      let Wq : ℝ → ℝ := fun z ↦ slWeight α β c z * (φ₀ z * deriv q z - deriv φ₀ z * q z)
      have hWq_bot : Tendsto Wq atBot (𝓝 0) := by
        have heq : Wq = fun z ↦ sgn * (slWeight α β c z * (φ₀ z * deriv p z - deriv φ₀ z * p z)) :=
          funext fun z ↦ by
            have hdq : deriv q z = sgn * deriv p z := deriv_const_mul _ (hp.1 z)
            dsimp [Wq, q]; rw [hdq]; ring
        rw [heq]; simpa using hW_bot.const_mul sgn
      have hWq_d := wronskian_phiZero_hasDerivAt hf.2.2.1 hu hq_sol
      rcases lt_or_gt_of_ne hne_z₀ with hlt | hgt
      · let S : Set ℝ := {t ∈ Icc z_ne z₀ | q t = 0}
        have hS_bdd : BddBelow S := ⟨z_ne, fun _ ht ↦ ht.1.1⟩
        let b := sInf S
        have hb_mem : b ∈ S :=
          (isClosed_Icc.inter (isClosed_eq hq_sol.1.continuous continuous_const)).csInf_mem
            ⟨z₀, ⟨hlt.le, le_rfl⟩, hqz₀⟩ hS_bdd
        have hb_gt : z_ne < b := lt_of_le_of_ne hb_mem.1.1 fun h ↦ by
          have := hb_mem.2; rw [← h] at this; linarith
        have hq_pos_left : ∀ t ∈ Ioo z_ne b, 0 < q t := fun t ht ↦ by
          have hne : q t ≠ 0 := fun h0 ↦
            (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans hb_mem.1.2⟩, h0⟩).not_gt ht.2
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · obtain ⟨r, hr, hqr⟩ := intermediate_value_Icc' ht.1.le hq_sol.1.continuous.continuousOn
              ⟨hneg.le, hq_zne_pos.le⟩
            have hmem_S : r ∈ S := ⟨⟨hr.1, hr.2.trans (ht.2.le.trans hb_mem.1.2)⟩, hqr⟩
            exact absurd ((csInf_le hS_bdd hmem_S).not_gt (hr.2.trans_lt ht.2)) not_false
          · exact hpos
        have hq_no_left : ∀ t < b, q t ≠ 0 := fun t ht h0 ↦
          hpair ht (mul_eq_zero.mp h0 |>.resolve_left hsgn_ne)
            (mul_eq_zero.mp hb_mem.2 |>.resolve_left hsgn_ne)
        have hq_pos_all : ∀ t < b, 0 < q t := fun t ht ↦ by
          by_contra hle; push Not at hle
          have hneg_t : q t < 0 := lt_of_le_of_ne hle (hq_no_left t ht)
          obtain ⟨r, hr, hqr⟩ := intermediate_value_Icc (show t ≤ z_ne by
            by_contra hgt'; push Not at hgt'; linarith [hq_pos_left t ⟨hgt', ht⟩])
            hq_sol.1.continuous.continuousOn ⟨hneg_t.le, hq_zne_pos.le⟩
          exact hq_no_left r (hr.2.trans_lt hb_gt) hqr
        have hdq_b_neg : deriv q b < 0 := by
          have hne_d : deriv q b ≠ 0 := fun hd0 ↦ by
            have hzero_all := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn
              (continuous_slWeight α β c).continuousOn
              (continuous_slPotential hf.2.2.1 hu.1.continuous α β c ω).continuousOn
              (hq_sl.mono (subset_univ _))
              ((ODE.isSturmLiouvilleSolOn_zero fun t _ ↦ slWeight_pos α β c t).mono (subset_univ _))
              (a := z_ne) (b := b) (t₀ := b) ⟨hb_gt.le, le_rfl⟩ hb_mem.2
              (by simp [hd0]) z_ne ⟨le_rfl, hb_gt.le⟩
            linarith [hzero_all.1]
          have hnp : deriv q b ≤ 0 := le_of_tendsto
            ((hasDerivAt_iff_tendsto_slope.mp (hq_sol.1 b).hasDerivAt).mono_left
              (nhdsWithin_mono b (s := Iio b) (t := {b}ᶜ) fun x hx ↦ ne_of_lt hx))
            ((eventually_of_mem (Ioo_mem_nhdsLT hb_gt) fun t ht ↦ by
              rw [slope_def_field, hb_mem.2, sub_zero]
              exact div_nonpos_of_nonneg_of_nonpos (hq_pos_left t ht).le (sub_neg.mpr ht.2).le))
          exact lt_of_le_of_ne hnp hne_d
        have hWqb_neg : Wq b < 0 := by
          dsimp [Wq]; rw [hb_mem.2, mul_zero, sub_zero]
          exact mul_neg_of_pos_of_neg (slWeight_pos α β c b)
            (mul_neg_of_pos_of_neg (hφ₀_pos b) hdq_b_neg)
        have hWq_mono : MonotoneOn Wq (Iic b) :=
          monotoneOn_of_deriv_nonneg (convex_Iic b)
            (fun t _ ↦ (hWq_d t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hWq_d t).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Iic] at ht; rw [(hWq_d t).deriv]
              exact mul_nonneg
                (mul_nonneg (mul_nonneg hω_pos.le (slWeight_pos α β c t).le) (hφ₀_pos t).le)
                (hq_pos_all t ht).le)
        have hev : ∀ᶠ t in atBot, Wq t ≤ Wq b :=
          (eventually_le_atBot b).mono fun t ht ↦ hWq_mono ht (le_rfl : b ∈ Iic b) ht
        linarith [le_of_tendsto hWq_bot hev]
      · let S : Set ℝ := {t ∈ Icc z₀ z_ne | q t = 0}
        have hS_bdd : BddAbove S := ⟨z_ne, fun _ ht ↦ ht.1.2⟩
        let b := sSup S
        have hb_mem : b ∈ S :=
          (isClosed_Icc.inter (isClosed_eq hq_sol.1.continuous continuous_const)).csSup_mem
            ⟨z₀, ⟨le_rfl, hgt.le⟩, hqz₀⟩ hS_bdd
        have hb_lt : b < z_ne := lt_of_le_of_ne hb_mem.1.2 fun h ↦ by
          have := hb_mem.2; rw [h] at this; linarith
        have hq_pos_right : ∀ t ∈ Ioo b z_ne, 0 < q t := fun t ht ↦ by
          have hne : q t ≠ 0 := fun h0 ↦
            (le_csSup hS_bdd ⟨⟨hb_mem.1.1.trans ht.1.le, ht.2.le⟩, h0⟩).not_gt ht.1
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · obtain ⟨r, hr, hqr⟩ := intermediate_value_Icc ht.2.le hq_sol.1.continuous.continuousOn
              ⟨hneg.le, hq_zne_pos.le⟩
            have hmem_S : r ∈ S := ⟨⟨hb_mem.1.1.trans (ht.1.le.trans hr.1), hr.2⟩, hqr⟩
            exact absurd ((le_csSup hS_bdd hmem_S).not_gt (ht.1.trans_le hr.1)) not_false
          · exact hpos
        have hq_no_left : ∀ t < b, q t ≠ 0 := fun t ht h0 ↦
          hpair ht (mul_eq_zero.mp h0 |>.resolve_left hsgn_ne)
            (mul_eq_zero.mp hb_mem.2 |>.resolve_left hsgn_ne)
        have hdq_b_pos : 0 < deriv q b := by
          have hne_d : deriv q b ≠ 0 := fun hd0 ↦ by
            have hzero_all := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn
              (continuous_slWeight α β c).continuousOn
              (continuous_slPotential hf.2.2.1 hu.1.continuous α β c ω).continuousOn
              (hq_sl.mono (subset_univ _))
              ((ODE.isSturmLiouvilleSolOn_zero fun t _ ↦ slWeight_pos α β c t).mono (subset_univ _))
              (a := b) (b := z_ne) (t₀ := b) ⟨le_rfl, hb_lt.le⟩ hb_mem.2
              (by simp [hd0]) z_ne ⟨hb_lt.le, le_rfl⟩
            linarith [hzero_all.1]
          have hnn : 0 ≤ deriv q b := ge_of_tendsto
            ((hasDerivAt_iff_tendsto_slope.mp (hq_sol.1 b).hasDerivAt).mono_left
              (nhdsWithin_mono b (s := Ioi b) (t := {b}ᶜ) fun x hx ↦ ne_of_gt hx))
            (eventually_of_mem (Ioo_mem_nhdsGT hb_lt) fun t ht ↦ by
              rw [slope_def_field, hb_mem.2, sub_zero]
              exact div_nonneg (hq_pos_right t ht).le (sub_pos.mpr ht.1).le)
          exact lt_of_le_of_ne hnn hne_d.symm
        have hq_neg_left : ∀ t < b, q t < 0 := fun t ht ↦ by
          by_contra hge; push Not at hge
          have hpos_t : 0 < q t := lt_of_le_of_ne hge (hq_no_left t ht).symm
          obtain ⟨r, hr, hqr⟩ :=
            ((hasDerivAt_iff_tendsto_slope.mp (hq_sol.1 b).hasDerivAt).mono_left
              (nhdsWithin_mono b (s := Iio b) (t := {b}ᶜ) fun x hx ↦ ne_of_lt hx) |>.eventually
              (Ioi_mem_nhds hdq_b_pos) |>.and (Ioo_mem_nhdsLT ht)).exists
          rw [slope_def_field, hb_mem.2, sub_zero] at hr
          have hqr_neg : q r < 0 :=
            ((div_pos_iff.mp hr).resolve_left fun h' ↦ (sub_neg.mpr hqr.2).not_gt h'.2).1
          obtain ⟨s, hs, hqs⟩ := intermediate_value_Icc' hqr.1.le hq_sol.1.continuous.continuousOn
            ⟨hqr_neg.le, hpos_t.le⟩
          exact hq_no_left s (hs.2.trans_lt hqr.2) hqs
        have hWqb_pos : 0 < Wq b := by
          dsimp [Wq]; rw [hb_mem.2, mul_zero, sub_zero]
          exact mul_pos (slWeight_pos α β c b) (mul_pos (hφ₀_pos b) hdq_b_pos)
        have hWq_anti : AntitoneOn Wq (Iic b) :=
          antitoneOn_of_deriv_nonpos (convex_Iic b)
            (fun t _ ↦ (hWq_d t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hWq_d t).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Iic] at ht; rw [(hWq_d t).deriv]
              exact mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg (mul_nonneg hω_pos.le (slWeight_pos α β c t).le) (hφ₀_pos t).le)
                (hq_neg_left t ht).le)
        have hev : ∀ᶠ t in atBot, Wq b ≤ Wq t :=
          (eventually_le_atBot b).mono fun t ht ↦ hWq_anti ht (le_rfl : b ∈ Iic b) ht
        linarith [ge_of_tendsto hWq_bot hev]
    let sgn : ℝ := if 0 < p 0 then 1 else -1
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    let q : ℝ → ℝ := fun z ↦ sgn * p z
    have hq_pos : ∀ z : ℝ, 0 < q z := fun z ↦ by
      dsimp [q, sgn]; split_ifs with h
      · simpa using (by
          by_contra hle; push Not at hle
          rcases le_or_gt z 0 with hz | hz
          · obtain ⟨r, _, hpr⟩ := intermediate_value_Icc hz hp.1.continuous.continuousOn
              ⟨hle, h.le⟩
            exact hno_zero r hpr
          · obtain ⟨r, _, hpr⟩ := intermediate_value_Icc' hz.le hp.1.continuous.continuousOn
              ⟨hle, h.le⟩
            exact hno_zero r hpr)
      · have hp0_neg : p 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (hno_zero 0)
        have hpz_neg : p z < 0 := by
          by_contra hge; push Not at hge
          rcases le_or_gt z 0 with hz | hz
          · obtain ⟨r, _, hpr⟩ := intermediate_value_Icc' hz hp.1.continuous.continuousOn
              ⟨hp0_neg.le, hge⟩
            exact hno_zero r hpr
          · obtain ⟨r, _, hpr⟩ := intermediate_value_Icc hz.le hp.1.continuous.continuousOn
              ⟨hp0_neg.le, hge⟩
            exact hno_zero r hpr
        linarith
    have hq_sol : IsLinearizedEigenSol f α β c ω u q := hp.const_mul sgn
    let Wq : ℝ → ℝ := fun z ↦ slWeight α β c z * (φ₀ z * deriv q z - deriv φ₀ z * q z)
    have hWq_bot : Tendsto Wq atBot (𝓝 0) := by
      have heq : Wq = fun z ↦ sgn * (slWeight α β c z * (φ₀ z * deriv p z - deriv φ₀ z * p z)) :=
        funext fun z ↦ by
          have hdq : deriv q z = sgn * deriv p z := deriv_const_mul _ (hp.1 z)
          dsimp [Wq, q]; rw [hdq]; ring
      rw [heq]; simpa using hW_bot.const_mul sgn
    have hWq_d := wronskian_phiZero_hasDerivAt hf.2.2.1 hu hq_sol
    have hWq_smono : StrictMono Wq :=
      strictMono_of_deriv_pos fun z ↦ by
        rw [(hWq_d z).deriv]
        exact mul_pos (mul_pos (mul_pos hω_pos (slWeight_pos α β c z)) (hφ₀_pos z)) (hq_pos z)
    have hWq_pos : ∀ z : ℝ, 0 < Wq z := fun z ↦ by
      obtain ⟨t, ht⟩ := (eventually_lt_atBot z).exists
      have ht_nonneg : 0 ≤ Wq t := le_of_tendsto hWq_bot
        ((eventually_lt_atBot t).mono fun s hs ↦ (hWq_smono hs).le)
      linarith [hWq_smono ht]
    have hquot_mono : MonotoneOn (fun z ↦ q z / φ₀ z) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (hq_sol.1.continuous.continuousOn.div hφ₀_sol.1.continuous.continuousOn
          fun z _ ↦ (hφ₀_pos z).ne')
        (fun z _ ↦ (((hq_sol.1 z).hasDerivAt).div ((hφ₀_sol.1 z).hasDerivAt)
          (hφ₀_pos z).ne').differentiableAt.differentiableWithinAt)
        (fun z _ ↦ by
          have hd := ((hq_sol.1 z).hasDerivAt).div ((hφ₀_sol.1 z).hasDerivAt) (hφ₀_pos z).ne'
          rw [show deriv (fun z ↦ q z / φ₀ z) z = deriv (q / φ₀) z from rfl, hd.deriv]
          have hW := hWq_pos z
          have hw_ne := (slWeight_pos α β c z).ne'
          have hφ_ne := (hφ₀_pos z).ne'
          have heq : (deriv q z * φ₀ z - q z * deriv φ₀ z) / φ₀ z ^ 2 =
              Wq z / (slWeight α β c z * φ₀ z ^ 2) := by
            dsimp [Wq]; field_simp [hw_ne, hφ_ne]
          rw [heq]
          exact div_nonneg hW.le (mul_nonneg (slWeight_pos α β c z).le (sq_nonneg _)))
    have hq_lower : ∀ z ≥ (0 : ℝ), (q 0 / φ₀ 0) * φ₀ z ≤ q z := fun z hz ↦ by
      have hge : q 0 / φ₀ 0 ≤ q z / φ₀ z := hquot_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
      exact (le_div_iff₀ (hφ₀_pos z)).mp hge
    have hq_top_inf : Tendsto q atTop atTop :=
      tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono hq_lower)
        (hφ₀_top.const_mul_atTop (div_pos (hq_pos 0) (hφ₀_pos 0)))
    have hq_top_zero : Tendsto q atTop (𝓝 0) := by
      dsimp [q]; simpa using hp_top.const_mul sgn
    exact not_tendsto_atTop_of_tendsto_nhds hq_top_zero hq_top_inf

end Type1Stability

/-! ### 2. Proposition 2, Case 2: Type 2 Fronts Are Spectrally Unstable -/

section Type2Instability

private lemma phiZero_exists_zero_of_type2 {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : α < β)
    (hu : IsWindSwitchFront f u₂ α β c u) :
    ∃ z₀ z₁ : ℝ, 0 < z₀ ∧ z₀ < z₁ ∧
      (∀ z ≤ z₀, z < z₀ → 0 < phiZero f α β c u z) ∧
      phiZero f α β c u z₀ = 0 ∧ phiZero f α β c u z₁ < 0 := by
  let φ := phiZero f α β c u
  let ψ := deriv u
  have hφ_sol := (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c 0 (ψ 0)
    (-(c - α) * ψ 0 - f (u 0))).1
  have hφ0_pos : 0 < φ 0 := by
    change 0 < phiZero f α β c u 0
    rw [phiZero_eq_deriv_of_nonpos hf.2.2.1 hu le_rfl]; exact hu.2.2.2.2.2.1 0
  obtain ⟨T₁, C₁, _, lam, _, κ, hT₁_ge, hC₁, _, hκ, hlam_eq, _, hψ_up, _⟩ :=
    exists_exp_decay_deriv_front_atTop hf hu
  have hT₁_pos : 0 < T₁ := by linarith
  let W₀ : ℝ := (β - α) * (ψ 0) ^ 2
  have hW₀_pos : 0 < W₀ := mul_pos (sub_pos.mpr hαβ) (sq_pos_of_pos (hu.2.2.2.2.2.1 0))
  have hq_upper : ∀ z ≥ T₁,
      φ z / ψ z ≤ φ T₁ / ψ T₁ -
        (W₀ / (2 * κ * C₁ ^ 2)) * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) := fun z hz ↦ by
    have hcont_rhs : ContinuousOn (fun t ↦ W₀ / (slWeight α β c t * (ψ t) ^ 2)) (Icc T₁ z) :=
      continuousOn_const.div
        ((continuous_slWeight α β c).continuousOn.mul (hu.2.1.continuousOn.pow 2))
        fun t _ ↦ mul_ne_zero (slWeight_pos α β c t).ne'
          (pow_ne_zero 2 (hu.2.2.2.2.2.1 t).ne')
    have hcont_lhs : ContinuousOn
        (fun t ↦ ((α - β) * (ψ 0) ^ 2) / (slWeight α β c t * (ψ t) ^ 2)) (Icc T₁ z) :=
      continuousOn_const.div
        ((continuous_slWeight α β c).continuousOn.mul (hu.2.1.continuousOn.pow 2))
        fun t _ ↦ mul_ne_zero (slWeight_pos α β c t).ne'
          (pow_ne_zero 2 (hu.2.2.2.2.2.1 t).ne')
    have hint_q : ∫ t in T₁..z, (-W₀) / (slWeight α β c t * (ψ t) ^ 2) =
        φ z / ψ z - φ T₁ / ψ T₁ := by
      have heq : (fun t ↦ (-W₀) / (slWeight α β c t * (ψ t) ^ 2)) =
          fun t ↦ ((α - β) * (ψ 0) ^ 2) / (slWeight α β c t * (ψ t) ^ 2) := funext fun t ↦ by
        dsimp [W₀]; ring
      rw [heq]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ phiZero_quot_hasDerivAt_right hf.2.2.1 hu
          (hT₁_pos.trans_le (uIcc_of_le hz ▸ ht).1))
        (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) hz)
    have hint_exp : ∫ t in T₁..z, (W₀ / C₁ ^ 2) * Real.exp (2 * κ * t) =
        (W₀ / (2 * κ * C₁ ^ 2)) * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) := by
      have hd_e : ∀ t ∈ uIcc T₁ z,
          HasDerivAt (fun r ↦ (W₀ / (2 * κ * C₁ ^ 2)) * Real.exp (2 * κ * r))
            ((W₀ / C₁ ^ 2) * Real.exp (2 * κ * t)) t := fun t _ ↦ by
        refine (((Real.hasDerivAt_exp (2 * κ * t)).comp t
          ((hasDerivAt_id t).const_mul (2 * κ))).const_mul (W₀ / (2 * κ * C₁ ^ 2))).congr_deriv ?_
        field_simp [hκ.ne', hC₁.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e
        (Continuous.intervalIntegrable (by fun_prop) T₁ z)]; ring
    have hle_int := intervalIntegral.integral_mono_on
      (f := fun t ↦ (W₀ / C₁ ^ 2) * Real.exp (2 * κ * t))
      (g := fun t ↦ W₀ / (slWeight α β c t * (ψ t) ^ 2))
      hz (Continuous.intervalIntegrable (by fun_prop) T₁ z)
      (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hz)
      fun t ht ↦ by
        have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
        rw [slWeight_of_pos α β c ht_pos]
        have hden : Real.exp ((c - β) * t) * (ψ t) ^ 2 ≤ C₁ ^ 2 * Real.exp (-2 * κ * t) := by
          calc Real.exp ((c - β) * t) * (ψ t) ^ 2
              ≤ Real.exp ((c - β) * t) * (C₁ * Real.exp (lam * t)) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (hu.2.2.2.2.2.1 t).le (hψ_up t ht.1) 2)
                  (Real.exp_pos _).le
            _ = C₁ ^ 2 * Real.exp (((c - β) + 2 * lam) * t) := by
                rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
                push_cast; ring_nf
            _ = C₁ ^ 2 * Real.exp (-2 * κ * t) := by rw [hlam_eq]
        have hpos_den : 0 < Real.exp ((c - β) * t) * (ψ t) ^ 2 :=
          mul_pos (Real.exp_pos _) (sq_pos_of_pos (hu.2.2.2.2.2.1 t))
        calc (W₀ / C₁ ^ 2) * Real.exp (2 * κ * t)
            = W₀ / (C₁ ^ 2 * Real.exp (-2 * κ * t)) := by
              rw [div_mul_eq_mul_div,
                div_eq_div_iff (pow_ne_zero 2 hC₁.ne')
                  (mul_ne_zero (pow_ne_zero 2 hC₁.ne') (Real.exp_pos _).ne'),
                mul_assoc, mul_left_comm (Real.exp (2 * κ * t)), ← Real.exp_add]
              simp
          _ ≤ W₀ / (Real.exp ((c - β) * t) * (ψ t) ^ 2) :=
              div_le_div_of_nonneg_left hW₀_pos.le hpos_den hden
    have hint_neg : ∫ t in T₁..z, (-W₀) / (slWeight α β c t * (ψ t) ^ 2) =
        -(∫ t in T₁..z, W₀ / (slWeight α β c t * (ψ t) ^ 2)) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext t; exact neg_div _ _
    have hneg_le := neg_le_neg hle_int
    rw [← hint_neg, hint_q] at hneg_le
    linarith
  let A : ℝ := W₀ / (2 * κ * C₁ ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hquot_atBot : Tendsto (fun z ↦ φ z / ψ z) atTop atBot := by
    refine tendsto_atTop_atBot.mpr fun B ↦ ?_
    let M : ℝ := max (|φ T₁ / ψ T₁| + |B| + 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hexp_lim : Tendsto (fun z : ℝ ↦ Real.exp (2 * κ * z)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * κ))
    obtain ⟨Z, hZ⟩ := eventually_atTop.mp
      (tendsto_atTop.mp hexp_lim (Real.exp (2 * κ * T₁) + M / A + 1))
    refine ⟨max T₁ Z, fun z hz ↦ ?_⟩
    have h1 := hq_upper z ((le_max_left T₁ Z).trans hz)
    have h2 : Real.exp (2 * κ * T₁) + M / A + 1 ≤ Real.exp (2 * κ * z) :=
      hZ z ((le_max_right T₁ Z).trans hz)
    have h3 : M ≤ A * (Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁)) := by
      have hlt : M / A < Real.exp (2 * κ * z) - Real.exp (2 * κ * T₁) := by linarith
      have := (div_lt_iff₀ hA).mp hlt
      linarith
    have h4 : φ T₁ / ψ T₁ ≤ |φ T₁ / ψ T₁| := le_abs_self _
    have h5 : -|B| ≤ B := neg_abs_le B
    have h6 : |φ T₁ / ψ T₁| + |B| + 1 ≤ M := le_max_left _ _
    dsimp [A] at h3
    linarith
  obtain ⟨z₁, hz₁⟩ := eventually_atTop.mp (tendsto_atBot.mp hquot_atBot (-1))
  let z₁' := max T₁ z₁
  have hz₁'_ge : T₁ ≤ z₁' := le_max_left T₁ z₁
  have hz₁'_neg_q : φ z₁' / ψ z₁' ≤ -1 := hz₁ z₁' (le_max_right T₁ z₁)
  have hz₁'_pos : 0 < z₁' := by linarith
  have hz₁'_neg : φ z₁' < 0 := by
    have hψ : 0 < ψ z₁' := hu.2.2.2.2.2.1 z₁'
    have h1 := (div_le_iff₀ hψ).mp hz₁'_neg_q
    linarith
  let S : Set ℝ := {z ∈ Icc 0 z₁' | φ z ≤ 0}
  have hS_bdd : BddBelow S := ⟨0, fun _ hz ↦ hz.1.1⟩
  let z₀ := sInf S
  have hz₀_mem : z₀ ∈ S :=
    (isClosed_Icc.inter (isClosed_le hφ_sol.1.continuous continuous_const)).csInf_mem
      ⟨z₁', ⟨hz₁'_pos.le, le_rfl⟩, hz₁'_neg.le⟩ hS_bdd
  have hz₀_pos : 0 < z₀ := lt_of_le_of_ne hz₀_mem.1.1 fun h ↦ by
    have := hz₀_mem.2; rw [← h] at this; linarith
  have hz₀_lt_z₁' : z₀ < z₁' := by
    have hev := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((hφ_sol.1.continuous.continuousAt (x := z₁')).tendsto.eventually
        (Iio_mem_nhds hz₁'_neg))).and (Ioo_mem_nhdsLT hz₁'_pos))
    obtain ⟨z', hz'_neg, hz'_ioo⟩ := hev.exists
    exact lt_of_le_of_lt (csInf_le hS_bdd ⟨⟨hz'_ioo.1.le, hz'_ioo.2.le⟩, hz'_neg.le⟩) hz'_ioo.2
  have hφ_pos_ioo : ∀ z ∈ Ioo 0 z₀, 0 < φ z := fun z hz ↦ not_le.mp fun hle ↦
    (csInf_le hS_bdd ⟨⟨hz.1.le, hz.2.le.trans hz₀_mem.1.2⟩, hle⟩).not_gt hz.2
  have hne_nhds : (𝓝[Ioo 0 z₀] z₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hz₀_pos.ne]
    exact right_mem_Icc.mpr hz₀_pos.le
  have hφz₀ : φ z₀ = 0 := le_antisymm hz₀_mem.2
    (ge_of_tendsto ((hφ_sol.1.continuous.continuousAt (x := z₀)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo 0 z₀)))
      (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (hφ_pos_ioo z hz).le))
  refine ⟨z₀, z₁', hz₀_pos, hz₀_lt_z₁', fun z _ hlt ↦ ?_, hφz₀, hz₁'_neg⟩
  rcases le_or_gt z 0 with hle | hgt
  · exact (phiZero_eq_deriv_of_nonpos hf.2.2.1 hu hle).symm ▸ hu.2.2.2.2.2.1 z
  · exact hφ_pos_ioo z ⟨hgt, hlt⟩

private lemma exists_dirichlet_ground_state_on_Icc {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : α < β)
    (hu : IsWindSwitchFront f u₂ α β c u) :
    ∃ (R₀ Ω_max : ℝ), 1 ≤ R₀ ∧ 0 < Ω_max ∧
      ∀ R ≥ R₀, ∃ ω ∈ Ioo 0 Ω_max, ∃ p : ℝ → ℝ,
        IsLinearizedEigenSol f α β c ω u p ∧
        p (-R) = 0 ∧ p R = 0 ∧ (∀ z ∈ Ioo (-R) R, 0 < p z) ∧
        0 < deriv p (-R) ∧ deriv p R < 0 := by
  obtain ⟨z₀, z₁, hz₀_pos, hz₀_lt_z₁, _, _, hz₁_neg⟩ := phiZero_exists_zero_of_type2 hf hαβ hu
  obtain ⟨xM, _, hxM⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr (by linarith [hf.1, hf.2.1])⟩ : (Icc 0 u₂).Nonempty)
    (hf.2.2.1.continuous_deriv le_rfl).continuousOn
  let Ω_max : ℝ := max (deriv f xM) 0 + 1
  have hΩ_pos : 0 < Ω_max := by dsimp [Ω_max]; linarith [le_max_right (deriv f xM) 0]
  have hΩ_gt_df : ∀ z : ℝ, deriv f (u z) + 1 ≤ Ω_max := fun z ↦ by
    have huz : u z ∈ Icc 0 u₂ := Ioo_subset_Icc_self (hu.2.2.2.2.1 z)
    have hle : deriv f (u z) ≤ deriv f xM := hxM huz
    dsimp [Ω_max]; linarith [le_max_left (deriv f xM) 0]
  have hphase_top : ∀ R > (0 : ℝ), pruferPhase f α β c u Ω_max (-R) R < Real.pi := fun R hR ↦ by
    refine pruferPhase_lt_pi_of_ne_zero hf.2.2.1 hu.1.continuous α β c Ω_max (-R) R
      (by linarith) fun t ht hyt ↦ ?_
    set y := dirichletSol f α β c u Ω_max (-R)
    set y₁ := dirichletQuasi f α β c u Ω_max (-R)
    set V : ℝ → ℝ := fun s ↦ y s * y₁ s
    have hsl := isSturmLiouvilleSolOn_dirichletSol hf.2.2.1 hu.1.continuous α β c Ω_max (-R)
    have hV_smono : StrictMono V := strictMono_of_deriv_pos fun s ↦ by
      have hy_d : HasDerivAt y (y₁ s / slWeight α β c s) s := by
        simpa [hasDerivWithinAt_univ] using hsl.hasDerivWithinAt_left (mem_univ s)
      have hy₁_d : HasDerivAt y₁ (-(slPotential f α β c Ω_max u s * y s)) s := by
        simpa [hasDerivWithinAt_univ] using hsl.hasDerivWithinAt_right (mem_univ s)
      have hVd := (hy_d.fun_mul hy₁_d).congr_deriv (by
        have heq : y₁ s / slWeight α β c s * y₁ s + y s * -(slPotential f α β c Ω_max u s * y s) =
            y₁ s ^ 2 / slWeight α β c s + (-slPotential f α β c Ω_max u s) * y s ^ 2 := by ring
        exact heq)
      rw [hVd.deriv]
      have hq_neg : slWeight α β c s ≤ -slPotential f α β c Ω_max u s := by
        rw [slPotential_apply]; nlinarith [slWeight_pos α β c s, hΩ_gt_df s]
      have hsum_pos := dirichletSol_sq_add_quasi_sq_pos hf.2.2.1 hu.1.continuous α β c Ω_max (-R) s
      rcases lt_or_ge 0 (y s ^ 2) with hy2 | hy2
      · have h1 : 0 < (-slPotential f α β c Ω_max u s) * y s ^ 2 :=
          mul_pos (lt_of_lt_of_le (slWeight_pos α β c s) hq_neg) hy2
        have h2 : 0 ≤ y₁ s ^ 2 / slWeight α β c s :=
          div_nonneg (sq_nonneg _) (slWeight_pos α β c s).le
        linarith
      · have hy0 : y s = 0 := sq_eq_zero_iff.mp (le_antisymm hy2 (sq_nonneg _))
        have hy₁_pos : 0 < y₁ s ^ 2 := by
          have : y s ^ 2 = 0 := by rw [hy0]; ring
          linarith
        have h1 : 0 < y₁ s ^ 2 / slWeight α β c s := div_pos hy₁_pos (slWeight_pos α β c s)
        have h2 : 0 ≤ (-slPotential f α β c Ω_max u s) * y s ^ 2 :=
          mul_nonneg ((slWeight_pos α β c s).le.trans hq_neg) (sq_nonneg _)
        linarith
    have hV_negR : V (-R) = 0 := by
      have hself := dirichletState_self hf.2.2.1 hu.1.continuous α β c Ω_max (-R)
      have hy0 : y (-R) = 0 := congrArg Prod.fst hself
      simp [V, hy0]
    have hV_pos : 0 < V t := hV_negR ▸ hV_smono ht.1
    dsimp [V] at hV_pos; rw [hyt, zero_mul] at hV_pos; exact lt_irrefl 0 hV_pos
  obtain ⟨hbot1, _⟩ := tendsto_slWeight_mul_deriv_front_atBot hf hu
  have hprod_bot : Tendsto (fun t ↦ slWeight α β c t * deriv u t ^ 2) atBot (𝓝 0) := by
    have hev : (fun t ↦ slWeight α β c t * deriv u t ^ 2) =
        fun t ↦ (slWeight α β c t * deriv u t) * deriv u t := funext fun t ↦ by ring
    rw [hev]; simpa using hbot1.mul hu.2.2.2.2.2.2.2.2.1
  obtain ⟨M, hM⟩ := eventually_atBot.mp
    ((eventually_le_atBot (0 : ℝ)).and (hprod_bot.eventually (Iio_mem_nhds zero_lt_one)))
  have hM_le : M ≤ 0 := (hM M le_rfl).1
  set ψ₁ : ℝ → ℝ := slSol f α β c u 0 0 1
  set K₀ : ℝ := |ψ₁ z₁ / deriv u 0| + 1
  set R₀ : ℝ := max (max 1 (z₁ + 1)) (-M + K₀ / (-phiZero f α β c u z₁) + 1)
  have hR₀_ge1 : 1 ≤ R₀ := (le_max_left 1 (z₁ + 1)).trans (le_max_left _ _)
  refine ⟨R₀, Ω_max, hR₀_ge1, hΩ_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hz₁_lt_R : z₁ < R := by
    have := (le_max_right 1 (z₁ + 1)).trans ((le_max_left _ _).trans hR)
    linarith
  have hR_ge_M : -M ≤ R := by
    have h1 := (le_max_right (max 1 (z₁ + 1)) (-M + K₀ / (-phiZero f α β c u z₁) + 1)).trans hR
    have h2 : 0 < K₀ / (-phiZero f α β c u z₁) :=
      div_pos (by dsimp [K₀]; positivity) (neg_pos.mpr hz₁_neg)
    linarith
  set y0 := dirichletSol f α β c u 0 (-R)
  set y0₁ := dirichletQuasi f α β c u 0 (-R)
  set φ := phiZero f α β c u
  have hy0_sl := isSturmLiouvilleSolOn_dirichletSol hf.2.2.1 hu.1.continuous α β c 0 (-R)
  have hφ_sol := (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c 0 (deriv u 0)
    (-(c - α) * deriv u 0 - f (u 0))).1
  have hφ_sl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous hφ_sol
  have hself0 := dirichletState_self hf.2.2.1 hu.1.continuous α β c 0 (-R)
  have hy0_negR : y0 (-R) = 0 := congrArg Prod.fst hself0
  have hy0₁_negR : y0₁ (-R) = 1 := congrArg Prod.snd hself0
  have hW_const : ∀ t : ℝ, y0₁ t * φ t - y0 t * (slWeight α β c t * deriv φ t) = deriv u (-R) :=
    fun t ↦ by
      have hW := hy0_sl.scalarWronskian_eq hφ_sl ordConnected_univ (mem_univ (-R)) (mem_univ t)
      rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply] at hW
      change y0 t * (slWeight α β c t * deriv φ t) - y0₁ t * φ t =
        y0 (-R) * (slWeight α β c (-R) * deriv φ (-R)) - y0₁ (-R) * φ (-R) at hW
      rw [hy0_negR, hy0₁_negR] at hW
      have hφ_negR : φ (-R) = deriv u (-R) :=
        phiZero_eq_deriv_of_nonpos hf.2.2.1 hu (by linarith)
      rw [hφ_negR] at hW
      linarith
  set I_R : ℝ := ∫ t in (-R)..0, (slWeight α β c t * deriv u t ^ 2)⁻¹
  have hy0_zero : y0 0 = deriv u 0 * deriv u (-R) * I_R := by
    have hφ_pos_icc : ∀ t ∈ Icc (-R) 0, 0 < φ t := fun t ht ↦ by
      have h1 : φ t = deriv u t := phiZero_eq_deriv_of_nonpos hf.2.2.1 hu ht.2
      rw [h1]; exact hu.2.2.2.2.2.1 t
    have hcont_g : ContinuousOn (fun t ↦ deriv u (-R) * (slWeight α β c t * deriv u t ^ 2)⁻¹)
        (Icc (-R) 0) :=
      continuousOn_const.mul
        (((continuous_slWeight α β c).continuousOn.mul (hu.2.1.continuousOn.pow 2)).inv₀
          fun t _ ↦ mul_ne_zero (slWeight_pos α β c t).ne'
            (pow_ne_zero 2 (hu.2.2.2.2.2.1 t).ne'))
    have hd_quot : ∀ t ∈ uIcc (-R) 0,
        HasDerivAt (fun s ↦ y0 s / φ s)
          (deriv u (-R) * (slWeight α β c t * deriv u t ^ 2)⁻¹) t := fun t ht ↦ by
      have ht_icc : t ∈ Icc (-R) 0 := (uIcc_of_le (by linarith)).subset ht
      have hy_d : HasDerivAt y0 (y0₁ t / slWeight α β c t) t := by
        simpa [hasDerivWithinAt_univ] using hy0_sl.hasDerivWithinAt_left (mem_univ t)
      refine (hy_d.div (hφ_sol.1 t).hasDerivAt (hφ_pos_icc t ht_icc).ne').congr_deriv ?_
      have hφt : φ t = deriv u t := phiZero_eq_deriv_of_nonpos hf.2.2.1 hu ht_icc.2
      have hW := hW_const t
      have hw_ne := (slWeight_pos α β c t).ne'
      have hψ_ne := (hu.2.2.2.2.2.1 t).ne'
      calc (y0₁ t / slWeight α β c t * φ t - y0 t * deriv φ t) / φ t ^ 2
          = (y0₁ t * φ t - y0 t * (slWeight α β c t * deriv φ t)) /
              (slWeight α β c t * φ t ^ 2) := by field_simp [hw_ne, (hφ_pos_icc t ht_icc).ne']
        _ = deriv u (-R) * (slWeight α β c t * deriv u t ^ 2)⁻¹ := by
            rw [hW, hφt, div_eq_mul_inv]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_quot
      (hcont_g.intervalIntegrable_of_Icc (μ := volume) (by linarith))
    rw [intervalIntegral.integral_const_mul, hy0_negR, zero_div, sub_zero] at hint
    have hφ0 : φ 0 = deriv u 0 := phiZero_eq_deriv_of_nonpos hf.2.2.1 hu le_rfl
    rw [hφ0] at hint
    change deriv u (-R) * I_R = y0 0 / deriv u 0 at hint
    rw [eq_comm, div_eq_iff (hu.2.2.2.2.2.1 0).ne'] at hint
    calc y0 0 = deriv u (-R) * I_R * deriv u 0 := hint
      _ = deriv u 0 * deriv u (-R) * I_R := by ring
  have hy0_eq_comb : ∀ t : ℝ, y0 t =
      (y0 0 / deriv u 0) * φ t + (deriv u (-R) / deriv u 0) * ψ₁ t := fun t ↦ by
    set η : ℝ → ℝ := fun s ↦ (y0 0 / deriv u 0) * φ s + (deriv u (-R) / deriv u 0) * ψ₁ s
    set η₁ : ℝ → ℝ := fun s ↦ (y0 0 / deriv u 0) * (slWeight α β c s * deriv φ s) +
      (deriv u (-R) / deriv u 0) * slQuasi f α β c u 0 0 1 s
    have hψ₁_sl := isSturmLiouvilleSolOn_slSol hf.2.2.1 hu.1.continuous α β c 0 0 1
    have hη_sl : ODE.IsSturmLiouvilleSolOn (slWeight α β c) (slPotential f α β c 0 u) η η₁ univ :=
      (hφ_sl.const_mul (y0 0 / deriv u 0)).add (hψ₁_sl.const_mul (deriv u (-R) / deriv u 0))
    have hφ0 : φ 0 = deriv u 0 := phiZero_eq_deriv_of_nonpos hf.2.2.1 hu le_rfl
    have hη0 : y0 0 = η 0 := by
      dsimp [η, ψ₁]; rw [hφ0, slSol_zero, div_mul_cancel₀ _ (hu.2.2.2.2.2.1 0).ne']; ring
    have hη₁0 : y0₁ 0 = η₁ 0 := by
      dsimp [η₁, ψ₁]; rw [slQuasi_zero, slWeight_of_nonpos α β c le_rfl]
      have hW0 := hW_const 0; rw [hφ0, slWeight_of_nonpos α β c le_rfl] at hW0
      have hψ_ne := (hu.2.2.2.2.2.1 0).ne'
      field_simp [hψ_ne]
      linarith [show Real.exp ((c - α) * 0) = 1 by simp]
    exact (ODE.eq_on_Icc_of_isSturmLiouvilleSolOn
      (continuous_slWeight α β c).continuousOn
      (continuous_slPotential hf.2.2.1 hu.1.continuous α β c 0).continuousOn
      (hy0_sl.mono (subset_univ _)) (hη_sl.mono (subset_univ _))
      (a := min 0 t) (b := max 0 t) (t₀ := 0) ⟨min_le_left 0 t, le_max_left 0 t⟩
      hη0 hη₁0 t ⟨min_le_right 0 t, le_max_right 0 t⟩).1
  have hIR_lower : R + M ≤ I_R := by
    have hcont_inv : Continuous (fun t ↦ (slWeight α β c t * deriv u t ^ 2)⁻¹) :=
      ((continuous_slWeight α β c).mul (hu.2.1.pow 2)).inv₀ fun t ↦
        mul_ne_zero (slWeight_pos α β c t).ne' (pow_ne_zero 2 (hu.2.2.2.2.2.1 t).ne')
    have hsplit : I_R = (∫ t in (-R)..M, (slWeight α β c t * deriv u t ^ 2)⁻¹) +
        (∫ t in M..0, (slWeight α β c t * deriv u t ^ 2)⁻¹) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_inv.intervalIntegrable (-R) M) (hcont_inv.intervalIntegrable M 0)).symm
    have hleft_ge : R + M ≤ ∫ t in (-R)..M, (slWeight α β c t * deriv u t ^ 2)⁻¹ := by
      have h1 : ∫ t in (-R)..M, (1 : ℝ) = R + M := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
      rw [← h1]
      exact intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable continuous_const (-R) M)
        (hcont_inv.intervalIntegrable (-R) M) fun t ht ↦ by
          have hpos_prod : 0 < slWeight α β c t * deriv u t ^ 2 :=
            mul_pos (slWeight_pos α β c t) (sq_pos_of_pos (hu.2.2.2.2.2.1 t))
          exact (one_le_inv₀ hpos_prod).mpr (hM t ht.2).2.le
    have hright_nonneg : 0 ≤ ∫ t in M..0, (slWeight α β c t * deriv u t ^ 2)⁻¹ :=
      intervalIntegral.integral_nonneg hM_le fun t _ ↦
        inv_nonneg.mpr (mul_nonneg (slWeight_pos α β c t).le (sq_nonneg _))
    linarith
  have hy0_z₁_neg : y0 z₁ < 0 := by
    rw [hy0_eq_comb z₁, hy0_zero]
    have hdiv : deriv u 0 * deriv u (-R) * I_R / deriv u 0 = deriv u (-R) * I_R := by
      field_simp [(hu.2.2.2.2.2.1 0).ne']
    rw [hdiv]
    have hfac : deriv u (-R) * I_R * φ z₁ + deriv u (-R) / deriv u 0 * ψ₁ z₁ =
        deriv u (-R) * (I_R * φ z₁ + ψ₁ z₁ / deriv u 0) := by ring
    rw [hfac]
    refine mul_neg_of_pos_of_neg (hu.2.2.2.2.2.1 (-R)) ?_
    have hIR_gt : K₀ / (-φ z₁) < I_R := by
      have h1 := (le_max_right (max 1 (z₁ + 1)) (-M + K₀ / (-phiZero f α β c u z₁) + 1)).trans hR
      change -M + K₀ / (-φ z₁) + 1 ≤ R at h1
      linarith
    have hmul_lt : K₀ < I_R * (-φ z₁) := (div_lt_iff₀ (neg_pos.mpr hz₁_neg)).mp hIR_gt
    have hle_K₀ : ψ₁ z₁ / deriv u 0 ≤ K₀ := by
      dsimp [K₀]; linarith [le_abs_self (ψ₁ z₁ / deriv u 0)]
    linarith
  have hphase_bot : Real.pi < pruferPhase f α β c u 0 (-R) R := by
    have hy0_pos_near : ∃ t ∈ Ioo (-R) z₁, 0 < y0 t := by
      have hy_d : HasDerivAt y0 (y0₁ (-R) / slWeight α β c (-R)) (-R) := by
        simpa [hasDerivWithinAt_univ] using hy0_sl.hasDerivWithinAt_left (mem_univ (-R))
      rw [hy0₁_negR] at hy_d
      have hd_pos : 0 < 1 / slWeight α β c (-R) := one_div_pos.mpr (slWeight_pos α β c (-R))
      obtain ⟨t, ht_slope, ht_ioo⟩ := ((hasDerivAt_iff_tendsto_slope.mp hy_d).mono_left
        (nhdsWithin_mono (-R) (s := Ioi (-R)) (t := {-R}ᶜ) fun x hx ↦ ne_of_gt hx) |>.eventually
        (Ioi_mem_nhds hd_pos) |>.and (Ioo_mem_nhdsGT (by linarith : -R < z₁))).exists
      rw [slope_def_field, hy0_negR, sub_zero] at ht_slope
      have hyt_pos : 0 < y0 t :=
        ((div_pos_iff.mp ht_slope).resolve_right fun h' ↦ (sub_pos.mpr ht_ioo.1).not_gt h'.2).1
      exact ⟨t, ht_ioo, hyt_pos⟩
    obtain ⟨t₁, ht₁_ioo, hyt₁_pos⟩ := hy0_pos_near
    obtain ⟨t₀, ht₀_icc, hyt₀⟩ := intermediate_value_Icc' ht₁_ioo.2.le
      (hy0_sl.continuousOn_left.mono (subset_univ _)) ⟨hy0_z₁_neg.le, hyt₁_pos.le⟩
    exact pruferPhase_gt_pi_of_exists_zero hf.2.2.1 hu.1.continuous α β c 0 (-R) t₀ R
      (ht₁_ioo.1.trans_le ht₀_icc.1) (ht₀_icc.2.trans_lt hz₁_lt_R) hyt₀
  obtain ⟨ω, hω_ioo, hω_phase⟩ := intermediate_value_Ioo' hΩ_pos.le
    (continuous_pruferPhase_omega hf.2.2.1 hu.1.continuous α β c (-R) R (by linarith)).continuousOn
    ⟨hphase_top R hR_pos, hphase_bot⟩
  have hω_eq : pruferPhase f α β c u ω (-R) R = Real.pi := hω_phase
  set p := dirichletSol f α β c u ω (-R)
  have hp_sol := (isLinearizedEigenSol_of_isSturmLiouvilleSolOn
    (isSturmLiouvilleSolOn_dirichletSol hf.2.2.1 hu.1.continuous α β c ω (-R))).1
  have hp_quasi := (isLinearizedEigenSol_of_isSturmLiouvilleSolOn
    (isSturmLiouvilleSolOn_dirichletSol hf.2.2.1 hu.1.continuous α β c ω (-R))).2
  have hp_negR : p (-R) = 0 :=
    congrArg Prod.fst (dirichletState_self hf.2.2.1 hu.1.continuous α β c ω (-R))
  have hp_R : p R = 0 := by
    have hpolar :=
      (dirichletSol_eq_radius_mul_sin_and_cos hf.2.2.1 hu.1.continuous α β c ω (-R) R).1
    change p R = _ at hpolar
    rw [hpolar, hω_eq, Real.sin_pi, mul_zero]
  have hp_ioo : ∀ z ∈ Ioo (-R) R, 0 < p z := fun z hz ↦ by
    have hpolar :=
      (dirichletSol_eq_radius_mul_sin_and_cos hf.2.2.1 hu.1.continuous α β c ω (-R) z).1
    change p z = _ at hpolar
    rw [hpolar]
    refine mul_pos (Real.sqrt_pos.mpr
      (dirichletSol_sq_add_quasi_sq_pos hf.2.2.1 hu.1.continuous α β c ω (-R) z)) ?_
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have hθa : pruferPhase f α β c u ω (-R) (-R) = (0 : ℤ) * Real.pi := by
        rw [pruferPhase_self, Int.cast_zero, zero_mul]
      simpa using pruferPhase_gt_int_mul_pi_of_eq hf.2.2.1 hu.1.continuous α β c ω (-R) (-R) z 0
        hθa hz.1
    · by_contra hge; push Not at hge
      have hprufer := isPruferSolOn_dirichlet hf.2.2.1 hu.1.continuous α β c ω (-R)
      obtain ⟨s₀, hs₀, hθs₀⟩ := intermediate_value_Icc hz.1.le
        (hprufer.continuousOn_phase.mono (subset_univ _))
        ⟨by rw [pruferPhase_self]; exact Real.pi_pos.le, hge⟩
      have hs₀_lt : s₀ < R := hs₀.2.trans_lt hz.2
      have hgt := pruferPhase_gt_int_mul_pi_of_eq hf.2.2.1 hu.1.continuous α β c ω (-R) s₀ R 1
        (by simpa using hθs₀) hs₀_lt
      rw [Int.cast_one, one_mul] at hgt
      linarith [hω_eq, hgt]
  have hdp_negR : 0 < deriv p (-R) := by
    have hq := hp_quasi (-R)
    have h1 : dirichletQuasi f α β c u ω (-R) (-R) = 1 :=
      congrArg Prod.snd (dirichletState_self hf.2.2.1 hu.1.continuous α β c ω (-R))
    rw [h1] at hq
    nlinarith [slWeight_pos α β c (-R)]
  have hdp_R : deriv p R < 0 := by
    have hq := hp_quasi R
    have hpolar :=
      (dirichletSol_eq_radius_mul_sin_and_cos hf.2.2.1 hu.1.continuous α β c ω (-R) R).2
    rw [hpolar, hω_eq, Real.cos_pi, mul_neg_one] at hq
    have hr_pos : 0 < Real.sqrt (dirichletSol f α β c u ω (-R) R ^ 2 +
        dirichletQuasi f α β c u ω (-R) R ^ 2) :=
      Real.sqrt_pos.mpr (dirichletSol_sq_add_quasi_sq_pos hf.2.2.1 hu.1.continuous α β c ω (-R) R)
    nlinarith [slWeight_pos α β c R]
  exact ⟨ω, hω_ioo, p, hp_sol, hp_negR, hp_R, hp_ioo, hdp_negR, hdp_R⟩

private lemma tendsto_eigen_atTop_of_dirichlet_subseq {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ}
    {u : ℝ → ℝ} (hf : IsFireBistableNonlinearity f u₁ u₂)
    (hu : IsWindSwitchFront f u₂ α β c u)
    {R : ℕ → ℝ} {φ : ℕ → ℕ} {ω_raw : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {p_inf : ℝ → ℝ} {ω_inf : ℝ}
    (hR_top : Tendsto (R ∘ φ) atTop atTop)
    (hω_raw : ∀ n : ℕ, 0 < ω_raw n) (hω_nonneg : 0 ≤ ω_inf)
    (hp_sol : ∀ n : ℕ, IsLinearizedEigenSol f α β c (ω_raw n) u (p n))
    (hp_R : ∀ n : ℕ, p n (R n) = 0)
    (hp_ioo : ∀ n : ℕ, ∀ z ∈ Ioo (-R n) (R n), 0 < p n z)
    (hdp_R : ∀ n : ℕ, deriv (p n) (R n) < 0)
    (hp_inf_sol : IsLinearizedEigenSol f α β c ω_inf u p_inf)
    (hp_inf_pos : ∀ z : ℝ, 0 < p_inf z)
    (hp_ptwise : ∀ z : ℝ, Tendsto (fun k ↦ p (φ k) z) atTop (𝓝 (p_inf z)))
    (hdp_ptwise : ∀ z : ℝ, Tendsto (fun k ↦ deriv (p (φ k)) z) atTop (𝓝 (deriv p_inf z))) :
    Tendsto p_inf atTop (𝓝 0) ∧ Tendsto (deriv p_inf) atTop (𝓝 0) := by
  let δ : ℝ := -deriv f u₂ / 2
  have hδ : 0 < δ := by
    have : 0 < -deriv f u₂ / 2 := by linarith [hf.2.2.2.2.2.2.2.2.2.1]
    exact this
  let a₁ : ℝ := (c - β) / 2
  let κ₁ : ℝ := Real.sqrt (a₁ ^ 2 + δ)
  let lam₁ : ℝ := -a₁ - κ₁
  let μ₁ : ℝ := -a₁ + κ₁
  have hκ₁_sq : κ₁ ^ 2 = a₁ ^ 2 + δ := Real.sq_sqrt (by positivity)
  have hκ₁_gt : |a₁| < κ₁ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a₁) (by linarith)
  have hlam₁_neg : lam₁ < 0 := by dsimp [lam₁]; linarith [neg_abs_le a₁]
  have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith [le_abs_self a₁]
  have hlim_df_top := ((hf.2.2.1.continuous_deriv le_rfl).continuousAt (x := u₂)).tendsto.comp
    hu.2.2.2.2.2.2.2.1
  have hδ_lt : deriv f u₂ < -δ := by
    have : deriv f u₂ < -(-deriv f u₂ / 2) := by linarith [hf.2.2.2.2.2.2.2.2.2.1]
    exact this
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hlim_df_top.eventually (Iio_mem_nhds hδ_lt)))
  have hT₁_ge : 1 ≤ T₁ := (hT₁ T₁ le_rfl).1
  have hp_inf_right_decay : ∀ z ≥ T₁,
      p_inf z ≤ p_inf T₁ * Real.exp (lam₁ * (z - T₁)) ∧ deriv p_inf z ≤ 0 := fun z hz ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hR_top (z + 2))
    have hRk_bounds : ∀ k ≥ N,
        p (φ k) z ≤ p (φ k) T₁ * Real.exp (lam₁ * (z - T₁)) ∧ deriv (p (φ k)) z ≤ 0 :=
      fun k hk ↦ by
        have hRk : z + 1 < R (φ k) := by
          have := hN k hk; dsimp [Function.comp_def] at this; linarith
        let q := p (φ k)
        let ωk := ω_raw (φ k)
        have hq_sol := hp_sol (φ k)
        let w : ℝ → ℝ := fun t ↦ deriv q t - lam₁ * q t
        have hw_d : ∀ t ∈ Ioo T₁ (R (φ k)),
            HasDerivAt w (μ₁ * w t + (ωk - deriv f (u t) - δ) * q t) t := fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [ht.1]
          refine ((hq_sol.2.2.2 t ht_pos).sub
            ((hq_sol.1 t).hasDerivAt.const_mul lam₁)).congr_deriv ?_
          have ha_eq : c - β = 2 * a₁ := by dsimp [a₁]; ring
          have hlam_eq : lam₁ = -a₁ - κ₁ := rfl
          have hμ_eq : μ₁ = -a₁ + κ₁ := rfl
          dsimp [w]; rw [ha_eq, hlam_eq, hμ_eq]
          linear_combination -(q t) * hκ₁_sq
        let g : ℝ → ℝ := fun t ↦ w t * Real.exp (-μ₁ * t)
        have hg_mono : MonotoneOn g (Icc T₁ (R (φ k))) :=
          monotoneOn_of_deriv_nonneg (convex_Icc T₁ (R (φ k)))
            ((hq_sol.2.1.sub (continuous_const.mul hq_sol.1.continuous)).continuousOn.mul
              (by fun_prop))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact ((hw_d t ht).mul
                ((Real.hasDerivAt_exp (-μ₁ * t)).comp t
                  ((hasDerivAt_id t).const_mul (-μ₁)))).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              have hgd : HasDerivAt g
                  ((μ₁ * w t + (ωk - deriv f (u t) - δ) * q t - μ₁ * w t) *
                    Real.exp (-μ₁ * t)) t :=
                ((hw_d t ht).mul
                  ((Real.hasDerivAt_exp (-μ₁ * t)).comp t
                    ((hasDerivAt_id t).const_mul (-μ₁)))).congr_deriv (by
                      dsimp only [Function.comp_def]; ring)
              rw [hgd.deriv]
              have ht_ioo : t ∈ Ioo (-R (φ k)) (R (φ k)) := ⟨by linarith [ht.1], ht.2⟩
              have hqt_pos : 0 < q t := hp_ioo (φ k) t ht_ioo
              have hωk_pos : 0 < ωk := hω_raw (φ k)
              have hdf_le : deriv f (u t) < -δ := (hT₁ t ht.1.le).2
              exact mul_nonneg (by
                have : 0 ≤ (ωk - deriv f (u t) - δ) * q t :=
                  mul_nonneg (by linarith) hqt_pos.le
                linarith) (Real.exp_pos _).le)
        have hw_nonpos : ∀ t ∈ Icc T₁ (R (φ k)), w t ≤ 0 := fun t ht ↦ by
          have h1 := hg_mono ht (right_mem_Icc.mpr (by linarith)) ht.2
          dsimp [g] at h1
          have hwR : w (R (φ k)) ≤ 0 := by
            have hqR : q (R (φ k)) = 0 := hp_R (φ k)
            have hdqR : deriv q (R (φ k)) < 0 := hdp_R (φ k)
            dsimp [w]; rw [hqR, mul_zero, sub_zero]; exact hdqR.le
          have hrhs : w (R (φ k)) * Real.exp (-μ₁ * R (φ k)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hwR (Real.exp_pos _).le
          exact nonpos_of_mul_nonpos_left (h1.trans hrhs) (Real.exp_pos _)
        let h : ℝ → ℝ := fun t ↦ q t * Real.exp (-lam₁ * t)
        have hh_anti : AntitoneOn h (Icc T₁ (R (φ k))) :=
          antitoneOn_of_deriv_nonpos (convex_Icc T₁ (R (φ k)))
            (hq_sol.1.continuous.continuousOn.mul (by fun_prop))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact (((hq_sol.1 t).hasDerivAt).mul
                ((Real.hasDerivAt_exp (-lam₁ * t)).comp t
                  ((hasDerivAt_id t).const_mul (-lam₁)))).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              have hhd : HasDerivAt h (w t * Real.exp (-lam₁ * t)) t :=
                (((hq_sol.1 t).hasDerivAt).mul
                  ((Real.hasDerivAt_exp (-lam₁ * t)).comp t
                    ((hasDerivAt_id t).const_mul (-lam₁)))).congr_deriv (by
                      dsimp only [Function.comp_def, w]; ring)
              rw [hhd.deriv]
              exact mul_nonpos_of_nonpos_of_nonneg (hw_nonpos t (Ioo_subset_Icc_self ht))
                (Real.exp_pos _).le)
        have hz_icc : z ∈ Icc T₁ (R (φ k)) := ⟨hz, by linarith⟩
        have h2 := hh_anti (left_mem_Icc.mpr (by linarith)) hz_icc hz
        dsimp [h] at h2
        have hq_le : q z ≤ q T₁ * Real.exp (lam₁ * (z - T₁)) := by
          have hexp : Real.exp (lam₁ * (z - T₁)) =
              Real.exp (-lam₁ * T₁) * (Real.exp (-lam₁ * z))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          rw [hexp, ← mul_assoc, le_mul_inv_iff₀ (Real.exp_pos _)]
          exact h2
        have hdq_le : deriv q z ≤ 0 := by
          have hwz := hw_nonpos z hz_icc
          have hqz_nn : 0 ≤ q z := (hp_ioo (φ k) z ⟨by linarith, by linarith⟩).le
          dsimp [w] at hwz; nlinarith
        exact ⟨hq_le, hdq_le⟩
    refine ⟨le_of_tendsto_of_tendsto (hp_ptwise z)
      ((hp_ptwise T₁).mul_const (Real.exp (lam₁ * (z - T₁))))
      (eventually_atTop.mpr ⟨N, fun k hk ↦ (hRk_bounds k hk).1⟩),
      le_of_tendsto (hdp_ptwise z)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ (hRk_bounds k hk).2⟩)⟩
  have hp_inf_top : Tendsto p_inf atTop (𝓝 0) := by
    have hlim : Tendsto (fun z ↦ p_inf T₁ * Real.exp (lam₁ * (z - T₁))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun z : ℝ ↦ z - T₁) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id).congr fun z ↦
          (sub_eq_add_neg z T₁).symm
      have hexp : Tendsto (fun z ↦ Real.exp (lam₁ * (z - T₁))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (hsub.const_mul_atTop_of_neg hlam₁_neg)
      simpa using hexp.const_mul (p_inf T₁)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun z ↦ (hp_inf_pos z).le)
      ((eventually_ge_atTop T₁).mono fun z hz ↦ (hp_inf_right_decay z hz).1)
  obtain ⟨x_df, _, hx_df⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr (by linarith [hf.1, hf.2.1])⟩ : (Icc 0 u₂).Nonempty)
    (hf.2.2.1.continuous_deriv le_rfl).norm.continuousOn
  let M_df : ℝ := |deriv f x_df|
  have hM_df_bd : ∀ z : ℝ, |deriv f (u z)| ≤ M_df := fun z ↦
    hx_df (Ioo_subset_Icc_self (hu.2.2.2.2.1 z))
  have hdp_inf_top : Tendsto (deriv p_inf) atTop (𝓝 0) := by
    let C_top : ℝ := |c - β| + ω_inf + M_df + 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (hp_inf_top.const_mul C_top).neg) tendsto_const_nhds
      ((eventually_ge_atTop T₁).mono fun z hz ↦ ?_)
      ((eventually_ge_atTop T₁).mono fun z hz ↦ (hp_inf_right_decay z hz).2)
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope p_inf (by linarith : z < z + 1)
      hp_inf_sol.1.continuous.continuousOn hp_inf_sol.1.differentiableOn
    have hcont_rhs : Continuous (fun t ↦ -(c - β) * deriv p_inf t +
        (ω_inf - deriv f (u t)) * p_inf t) :=
      (continuous_const.mul hp_inf_sol.2.1).add
        ((continuous_const.sub ((hf.2.2.1.continuous_deriv le_rfl).comp hu.1.continuous)).mul
          hp_inf_sol.1.continuous)
    have hint1 : ∫ t in z..ξ, (-(c - β) * deriv p_inf t + (ω_inf - deriv f (u t)) * p_inf t) =
        deriv p_inf ξ - deriv p_inf z :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ by
          have ht' : t ∈ Icc z ξ := by rwa [uIcc_of_le hξ.1.le] at ht
          exact (hp_inf_sol.2.2.2 t (by linarith [ht'.1])).congr_deriv (by ring))
        (hcont_rhs.intervalIntegrable z ξ)
    have hsplit : ∫ t in z..ξ, (-(c - β) * deriv p_inf t + (ω_inf - deriv f (u t)) * p_inf t) =
        (∫ t in z..ξ, -(c - β) * deriv p_inf t) +
          (∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t) :=
      intervalIntegral.integral_add
        ((continuous_const.mul hp_inf_sol.2.1).intervalIntegrable z ξ)
        (((continuous_const.sub ((hf.2.2.1.continuous_deriv le_rfl).comp hu.1.continuous)).mul
          hp_inf_sol.1.continuous).intervalIntegrable z ξ)
    have hint_p : ∫ t in z..ξ, -(c - β) * deriv p_inf t = -(c - β) * (p_inf ξ - p_inf z) := by
      rw [intervalIntegral.integral_const_mul]; congr 1
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hp_inf_sol.1 t).hasDerivAt) (hp_inf_sol.2.1.intervalIntegrable z ξ)
    have hp_anti : AntitoneOn p_inf (Ici T₁) :=
      antitoneOn_of_deriv_nonpos (convex_Ici T₁) hp_inf_sol.1.continuous.continuousOn
        (fun t _ ↦ (hp_inf_sol.1 t).differentiableWithinAt)
        (fun t ht ↦ by rw [interior_Ici] at ht; exact (hp_inf_right_decay t ht.le).2)
    have hq_norm_le : ∀ t ∈ uIoc z ξ,
        ‖(ω_inf - deriv f (u t)) * p_inf t‖ ≤ (ω_inf + M_df) * p_inf z := fun t ht ↦ by
      have ht_icc : t ∈ Icc z ξ := (uIoc_subset_uIcc.trans (uIcc_of_le hξ.1.le).subset) ht
      have hpt_le : p_inf t ≤ p_inf z := hp_anti hz (hz.trans ht_icc.1) ht_icc.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp_inf_pos t)]
      refine mul_le_mul ?_ hpt_le (hp_inf_pos t).le
        (by linarith [hω_nonneg, abs_nonneg (deriv f x_df)])
      calc |ω_inf - deriv f (u t)| ≤ |ω_inf| + |deriv f (u t)| := abs_sub _ _
        _ = ω_inf + |deriv f (u t)| := by rw [abs_of_nonneg hω_nonneg]
        _ ≤ ω_inf + M_df := by linarith [hM_df_bd t]
    have hint_q_bd :
        |∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t| ≤ (ω_inf + M_df) * p_inf z := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hq_norm_le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ.1.le)] at hb
      exact hb.trans (mul_le_of_le_one_right
        (mul_nonneg (by linarith [hω_nonneg, abs_nonneg (deriv f x_df)]) (hp_inf_pos z).le)
        (by linarith [hξ.2]))
    have hint_p_bd : |-(c - β) * (p_inf ξ - p_inf z)| ≤ |c - β| * p_inf z := by
      rw [abs_mul, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : p_inf ξ ≤ p_inf z := hp_anti hz (Set.mem_Ici.mpr (by linarith [hξ.1])) hξ.1.le
      rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      exact sub_le_self _ (hp_inf_pos ξ).le
    have hξ_ge : -p_inf z ≤ deriv p_inf ξ := by
      rw [hsl, show z + 1 - z = 1 by ring, div_one]
      linarith [(hp_inf_pos (z + 1)).le]
    have h1 : -(c - β) * (p_inf ξ - p_inf z) ≤ |c - β| * p_inf z :=
      (le_abs_self _).trans hint_p_bd
    have h2 : ∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t ≤ (ω_inf + M_df) * p_inf z :=
      (le_abs_self _).trans hint_q_bd
    have hdiff : deriv p_inf ξ - deriv p_inf z ≤ (|c - β| + ω_inf + M_df) * p_inf z := by
      rw [← hint1, hsplit, hint_p]; dsimp [C_top] at *; linarith
    dsimp [C_top]; linarith
  exact ⟨hp_inf_top, hdp_inf_top⟩

private lemma tendsto_eigen_atBot_of_dirichlet_subseq {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ}
    {u : ℝ → ℝ} (hf : IsFireBistableNonlinearity f u₁ u₂)
    (hu : IsWindSwitchFront f u₂ α β c u)
    {R : ℕ → ℝ} {φ : ℕ → ℕ} {ω_raw : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {p_inf : ℝ → ℝ} {ω_inf : ℝ}
    (hR_top : Tendsto (R ∘ φ) atTop atTop)
    (hω_raw : ∀ n : ℕ, 0 < ω_raw n) (hω_nonneg : 0 ≤ ω_inf)
    (hp_sol : ∀ n : ℕ, IsLinearizedEigenSol f α β c (ω_raw n) u (p n))
    (hp_negR : ∀ n : ℕ, p n (-R n) = 0)
    (hp_ioo : ∀ n : ℕ, ∀ z ∈ Ioo (-R n) (R n), 0 < p n z)
    (hdp_negR : ∀ n : ℕ, 0 < deriv (p n) (-R n))
    (hp_inf_sol : IsLinearizedEigenSol f α β c ω_inf u p_inf)
    (hp_inf_pos : ∀ z : ℝ, 0 < p_inf z)
    (hp_ptwise : ∀ z : ℝ, Tendsto (fun k ↦ p (φ k) z) atTop (𝓝 (p_inf z)))
    (hdp_ptwise : ∀ z : ℝ, Tendsto (fun k ↦ deriv (p (φ k)) z) atTop (𝓝 (deriv p_inf z))) :
    Tendsto p_inf atBot (𝓝 0) ∧ Tendsto (deriv p_inf) atBot (𝓝 0) := by
  obtain ⟨x_df, _, hx_df⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr (by linarith [hf.1, hf.2.1])⟩ : (Icc 0 u₂).Nonempty)
    (hf.2.2.1.continuous_deriv le_rfl).norm.continuousOn
  let M_df : ℝ := |deriv f x_df|
  have hM_df_bd : ∀ z : ℝ, |deriv f (u z)| ≤ M_df := fun z ↦
    hx_df (Ioo_subset_Icc_self (hu.2.2.2.2.1 z))
  let γ : ℝ := -deriv f 0 / 2
  have hγ : 0 < γ := by
    have : 0 < -deriv f 0 / 2 := by linarith [hf.2.2.2.2.2.2.2.1]
    exact this
  let a₀ : ℝ := (c - α) / 2
  let κ₀ : ℝ := Real.sqrt (a₀ ^ 2 + γ)
  let μ₀ : ℝ := -a₀ + κ₀
  let lam₀ : ℝ := -a₀ - κ₀
  have hκ₀_sq : κ₀ ^ 2 = a₀ ^ 2 + γ := Real.sq_sqrt (by positivity)
  have hκ₀_gt : |a₀| < κ₀ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a₀) (by linarith)
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; linarith [le_abs_self a₀]
  have hlam₀_neg : lam₀ < 0 := by dsimp [lam₀]; linarith [neg_abs_le a₀]
  have hlim_df_bot := ((hf.2.2.1.continuous_deriv le_rfl).continuousAt (x := 0)).tendsto.comp
    hu.2.2.2.2.2.2.1
  have hγ_lt : deriv f 0 < -γ := by
    have : deriv f 0 < -(-deriv f 0 / 2) := by linarith [hf.2.2.2.2.2.2.2.1]
    exact this
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    ((eventually_le_atBot (-1 : ℝ)).and (hlim_df_bot.eventually (Iio_mem_nhds hγ_lt)))
  have hT₀_le : T₀ ≤ -1 := (hT₀ T₀ le_rfl).1
  have hp_inf_left_decay : ∀ z ≤ T₀,
      p_inf z ≤ p_inf T₀ * Real.exp (μ₀ * (z - T₀)) ∧ 0 ≤ deriv p_inf z := fun z hz ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hR_top (|z| + 3))
    have hRk_bounds : ∀ k ≥ N,
        p (φ k) z ≤ p (φ k) T₀ * Real.exp (μ₀ * (z - T₀)) ∧ 0 ≤ deriv (p (φ k)) z :=
      fun k hk ↦ by
        have hRk : |z| + 2 < R (φ k) := by
          have := hN k hk; dsimp [Function.comp_def] at this; linarith
        have hz_gt_negR : -R (φ k) < z := by
          have := abs_lt.mp (by linarith : |z| < R (φ k)); exact this.1
        let q := p (φ k)
        let ωk := ω_raw (φ k)
        have hq_sol := hp_sol (φ k)
        let v : ℝ → ℝ := fun t ↦ deriv q t - μ₀ * q t
        have hv_d : ∀ t ∈ Ioo (-R (φ k)) T₀,
            HasDerivAt v (lam₀ * v t + (ωk - deriv f (u t) - γ) * q t) t := fun t ht ↦ by
          have ht_neg : t < 0 := by linarith [ht.2]
          refine ((hq_sol.2.2.1 t ht_neg).sub ((hq_sol.1 t).hasDerivAt.const_mul μ₀)).congr_deriv ?_
          have ha_eq : c - α = 2 * a₀ := by dsimp [a₀]; ring
          have hμ_eq : μ₀ = -a₀ + κ₀ := rfl
          have hlam_eq : lam₀ = -a₀ - κ₀ := rfl
          dsimp [v]; rw [ha_eq, hμ_eq, hlam_eq]
          linear_combination -(q t) * hκ₀_sq
        let g : ℝ → ℝ := fun t ↦ v t * Real.exp (-lam₀ * t)
        have hg_mono : MonotoneOn g (Icc (-R (φ k)) T₀) :=
          monotoneOn_of_deriv_nonneg (convex_Icc (-R (φ k)) T₀)
            ((hq_sol.2.1.sub (continuous_const.mul hq_sol.1.continuous)).continuousOn.mul
              (by fun_prop))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact ((hv_d t ht).mul
                ((Real.hasDerivAt_exp (-lam₀ * t)).comp t
                  ((hasDerivAt_id t).const_mul (-lam₀)))).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              have hgd : HasDerivAt g
                  ((lam₀ * v t + (ωk - deriv f (u t) - γ) * q t - lam₀ * v t) *
                    Real.exp (-lam₀ * t)) t :=
                ((hv_d t ht).mul
                  ((Real.hasDerivAt_exp (-lam₀ * t)).comp t
                    ((hasDerivAt_id t).const_mul (-lam₀)))).congr_deriv (by
                      dsimp only [Function.comp_def]; ring)
              rw [hgd.deriv]
              have ht_ioo : t ∈ Ioo (-R (φ k)) (R (φ k)) := ⟨ht.1, by linarith [ht.2]⟩
              have hqt_pos : 0 < q t := hp_ioo (φ k) t ht_ioo
              have hωk_pos : 0 < ωk := hω_raw (φ k)
              have hdf_le : deriv f (u t) < -γ := (hT₀ t ht.2.le).2
              exact mul_nonneg (by
                have : 0 ≤ (ωk - deriv f (u t) - γ) * q t :=
                  mul_nonneg (by linarith) hqt_pos.le
                linarith) (Real.exp_pos _).le)
        have hv_nonneg : ∀ t ∈ Icc (-R (φ k)) T₀, 0 ≤ v t := fun t ht ↦ by
          have h1 := hg_mono (left_mem_Icc.mpr (by linarith)) ht ht.1
          dsimp [g] at h1
          have hvR : 0 ≤ v (-R (φ k)) := by
            have hqR : q (-R (φ k)) = 0 := hp_negR (φ k)
            have hdqR : 0 < deriv q (-R (φ k)) := hdp_negR (φ k)
            dsimp [v]; rw [hqR, mul_zero, sub_zero]; exact hdqR.le
          have hlhs : 0 ≤ v (-R (φ k)) * Real.exp (-lam₀ * (-R (φ k))) :=
            mul_nonneg hvR (Real.exp_pos _).le
          exact nonneg_of_mul_nonneg_left (hlhs.trans h1) (Real.exp_pos _)
        let h : ℝ → ℝ := fun t ↦ q t * Real.exp (-μ₀ * t)
        have hh_mono : MonotoneOn h (Icc (-R (φ k)) T₀) :=
          monotoneOn_of_deriv_nonneg (convex_Icc (-R (φ k)) T₀)
            (hq_sol.1.continuous.continuousOn.mul (by fun_prop))
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact (((hq_sol.1 t).hasDerivAt).mul
                ((Real.hasDerivAt_exp (-μ₀ * t)).comp t
                  ((hasDerivAt_id t).const_mul (-μ₀)))).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              have hhd : HasDerivAt h (v t * Real.exp (-μ₀ * t)) t :=
                (((hq_sol.1 t).hasDerivAt).mul
                  ((Real.hasDerivAt_exp (-μ₀ * t)).comp t
                    ((hasDerivAt_id t).const_mul (-μ₀)))).congr_deriv (by
                      dsimp only [Function.comp_def, v]; ring)
              rw [hhd.deriv]
              exact mul_nonneg (hv_nonneg t (Ioo_subset_Icc_self ht)) (Real.exp_pos _).le)
        have hz_icc : z ∈ Icc (-R (φ k)) T₀ := ⟨hz_gt_negR.le, hz⟩
        have h2 := hh_mono hz_icc (right_mem_Icc.mpr (by linarith)) hz
        dsimp [h] at h2
        have hq_le : q z ≤ q T₀ * Real.exp (μ₀ * (z - T₀)) := by
          have hexp : Real.exp (μ₀ * (z - T₀)) =
              Real.exp (-μ₀ * T₀) * (Real.exp (-μ₀ * z))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          rw [hexp, ← mul_assoc, le_mul_inv_iff₀ (Real.exp_pos _)]; exact h2
        have hdq_nn : 0 ≤ deriv q z := by
          have hvz := hv_nonneg z hz_icc
          have hqz_nn : 0 ≤ q z := (hp_ioo (φ k) z ⟨hz_gt_negR, by linarith⟩).le
          dsimp [v] at hvz; nlinarith
        exact ⟨hq_le, hdq_nn⟩
    exact ⟨le_of_tendsto_of_tendsto (hp_ptwise z)
        ((hp_ptwise T₀).mul_const (Real.exp (μ₀ * (z - T₀))))
        (eventually_atTop.mpr ⟨N, fun k hk ↦ (hRk_bounds k hk).1⟩),
      ge_of_tendsto (hdp_ptwise z)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ (hRk_bounds k hk).2⟩)⟩
  have hp_inf_bot : Tendsto p_inf atBot (𝓝 0) := by
    have hlim : Tendsto (fun z ↦ p_inf T₀ * Real.exp (μ₀ * (z - T₀))) atBot (𝓝 0) := by
      have hsub : Tendsto (fun z : ℝ ↦ z - T₀) atBot atBot :=
        (tendsto_atBot_add_const_right atBot (-T₀) tendsto_id).congr
          fun z ↦ (sub_eq_add_neg z T₀).symm
      simpa using
        (Real.tendsto_exp_atBot.comp (hsub.const_mul_atBot hμ₀_pos)).const_mul (p_inf T₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun z ↦ (hp_inf_pos z).le)
      ((eventually_le_atBot T₀).mono fun z hz ↦ (hp_inf_left_decay z hz).1)
  have hdp_inf_bot : Tendsto (deriv p_inf) atBot (𝓝 0) := by
    let C_bot : ℝ := 1 + |c - α| + ω_inf + M_df
    have hshift : Tendsto (fun z ↦ C_bot * p_inf (z + 1)) atBot (𝓝 0) := by
      simpa using
        (hp_inf_bot.comp (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id)).const_mul C_bot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
      ((eventually_le_atBot (T₀ - 1)).mono fun z hz ↦ (hp_inf_left_decay z (by linarith)).2)
      ((eventually_le_atBot (T₀ - 1)).mono fun z hz ↦ ?_)
    have hp_mono : MonotoneOn p_inf (Iic T₀) :=
      monotoneOn_of_deriv_nonneg (convex_Iic T₀) hp_inf_sol.1.continuous.continuousOn
        (fun t _ ↦ (hp_inf_sol.1 t).differentiableWithinAt)
        (fun t ht ↦ by rw [interior_Iic] at ht; exact (hp_inf_left_decay t ht.le).2)
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope p_inf (by linarith : z < z + 1)
      hp_inf_sol.1.continuous.continuousOn
      (fun t _ ↦ (hp_inf_sol.1 t).differentiableWithinAt)
    rw [add_sub_cancel_left, div_one] at hsl
    have hd_ξ : deriv p_inf ξ ≤ p_inf (z + 1) := by
      rw [hsl]; linarith [hp_inf_pos z]
    have hcont_rhs : Continuous (fun t ↦ -(c - α) * deriv p_inf t +
        (ω_inf - deriv f (u t)) * p_inf t) :=
      (continuous_const.mul hp_inf_sol.2.1).add
        ((continuous_const.sub ((hf.2.2.1.continuous_deriv le_rfl).comp hu.1.continuous)).mul
          hp_inf_sol.1.continuous)
    have hint1 : ∫ t in z..ξ,
        (-(c - α) * deriv p_inf t + (ω_inf - deriv f (u t)) * p_inf t) =
        deriv p_inf ξ - deriv p_inf z :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ by
          have ht' : t ∈ Icc z ξ := by rwa [uIcc_of_le hξ.1.le] at ht
          exact (hp_inf_sol.2.2.1 t (by linarith [ht'.2, hξ.2])).congr_deriv (by ring))
        (hcont_rhs.intervalIntegrable z ξ)
    have hsplit : ∫ t in z..ξ,
        (-(c - α) * deriv p_inf t + (ω_inf - deriv f (u t)) * p_inf t) =
        (∫ t in z..ξ, -(c - α) * deriv p_inf t) +
          (∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t) :=
      intervalIntegral.integral_add
        ((continuous_const.mul hp_inf_sol.2.1).intervalIntegrable z ξ)
        (((continuous_const.sub ((hf.2.2.1.continuous_deriv le_rfl).comp hu.1.continuous)).mul
          hp_inf_sol.1.continuous).intervalIntegrable z ξ)
    have hint_p : ∫ t in z..ξ, -(c - α) * deriv p_inf t =
        -(c - α) * (p_inf ξ - p_inf z) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hp_inf_sol.1 t).hasDerivAt)
        (hp_inf_sol.2.1.intervalIntegrable z ξ)
    have hq_norm_le : ∀ t ∈ uIoc z ξ,
        ‖(ω_inf - deriv f (u t)) * p_inf t‖ ≤ (ω_inf + M_df) * p_inf (z + 1) := fun t ht ↦ by
      have ht_icc : t ∈ Icc z ξ := (uIoc_subset_uIcc.trans (uIcc_of_le hξ.1.le).subset) ht
      have hpt_le : p_inf t ≤ p_inf (z + 1) :=
        hp_mono (Set.mem_Iic.mpr (by linarith [ht_icc.2, hξ.2]))
          (Set.mem_Iic.mpr (by linarith)) (ht_icc.2.trans hξ.2.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp_inf_pos t)]
      refine mul_le_mul ?_ hpt_le (hp_inf_pos t).le (by
        linarith [hω_nonneg, abs_nonneg (deriv f x_df)])
      calc |ω_inf - deriv f (u t)| ≤ |ω_inf| + |deriv f (u t)| := abs_sub _ _
        _ = ω_inf + |deriv f (u t)| := by rw [abs_of_nonneg hω_nonneg]
        _ ≤ ω_inf + M_df := by linarith [hM_df_bd t]
    have hint_q_bd := intervalIntegral.norm_integral_le_of_norm_le_const hq_norm_le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ.1.le)] at hint_q_bd
    have hint_q_le : |(∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t)| ≤
        (ω_inf + M_df) * p_inf (z + 1) := by
      have hξ_lt1 : ξ - z ≤ 1 := by linarith [hξ.2]
      have hnonneg : 0 ≤ (ω_inf + M_df) * p_inf (z + 1) :=
        mul_nonneg (by linarith [hω_nonneg, abs_nonneg (deriv f x_df)]) (hp_inf_pos (z + 1)).le
      exact hint_q_bd.trans (mul_le_of_le_one_right hnonneg hξ_lt1)
    have hint_p_bd : |-(c - α) * (p_inf ξ - p_inf z)| ≤ |c - α| * p_inf (z + 1) := by
      rw [abs_mul, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : p_inf ξ ≤ p_inf (z + 1) :=
        hp_mono (Set.mem_Iic.mpr (by linarith [hξ.2, hz]))
          (Set.mem_Iic.mpr (by linarith [hz])) hξ.2.le
      have h2 : p_inf z ≤ p_inf ξ :=
        hp_mono (Set.mem_Iic.mpr (by linarith [hz]))
          (Set.mem_Iic.mpr (by linarith [hξ.2, hz])) hξ.1.le
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]; linarith [hp_inf_pos z, h1, h2]
    have hd_sub : deriv p_inf z - deriv p_inf ξ ≤
        |c - α| * p_inf (z + 1) + (ω_inf + M_df) * p_inf (z + 1) := by
      calc deriv p_inf z - deriv p_inf ξ
          = -(deriv p_inf ξ - deriv p_inf z) := by ring
        _ = -(-(c - α) * (p_inf ξ - p_inf z) +
              ∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t) := by
            rw [← hint_p, ← hsplit, hint1]
        _ ≤ |-(c - α) * (p_inf ξ - p_inf z) +
              ∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t| := neg_le_abs _
        _ ≤ |-(c - α) * (p_inf ξ - p_inf z)| +
              |∫ t in z..ξ, (ω_inf - deriv f (u t)) * p_inf t| := abs_add_le _ _
        _ ≤ |c - α| * p_inf (z + 1) + (ω_inf + M_df) * p_inf (z + 1) :=
            add_le_add hint_p_bd hint_q_le
    calc deriv p_inf z
        = deriv p_inf ξ + (deriv p_inf z - deriv p_inf ξ) := by ring
      _ ≤ p_inf (z + 1) + (|c - α| * p_inf (z + 1) + (ω_inf + M_df) * p_inf (z + 1)) :=
          add_le_add hd_ξ hd_sub
      _ = C_bot * p_inf (z + 1) := by dsimp [C_bot]; ring
  exact ⟨hp_inf_bot, hdp_inf_bot⟩

/-- **Proposition 2, Case 2 (`α < β`, Type 2 intersections)**: a divergent-wind traveling front
admits a strictly positive unstable eigenvalue `ω > 0`. -/
theorem type2_exists_pos_eigenvalue {f : ℝ → ℝ} {u₁ u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) (hαβ : α < β)
    (hu : IsWindSwitchFront f u₂ α β c u) :
    ∃ ω > 0, IsLinearizedEigenvalue f α β c u ω := by
  obtain ⟨z₀, _, hz₀_pos, _, hφ_pos_left, hφz₀, _⟩ := phiZero_exists_zero_of_type2 hf hαβ hu
  obtain ⟨R₀, Ω_max, hR₀_ge1, hΩ_pos, hdir⟩ := exists_dirichlet_ground_state_on_Icc hf hαβ hu
  let R : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
  have hR_ge : ∀ n : ℕ, R₀ ≤ R n := fun n ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_left atTop R₀ tendsto_natCast_atTop_atTop
  choose ω_raw hω_raw p_raw hp_raw_sol hp_raw_negR hp_raw_R hp_raw_ioo hdp_raw_negR hdp_raw_R
    using fun n : ℕ ↦ hdir (R n) (hR_ge n)
  let ρ : ℕ → ℝ := fun n ↦ Real.sqrt (p_raw n 0 ^ 2 + deriv (p_raw n) 0 ^ 2)
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    have hp0 : p_raw n 0 = 0 := by nlinarith [sq_nonneg (deriv (p_raw n) 0)]
    have hdp0 : deriv (p_raw n) 0 = 0 := by nlinarith [sq_nonneg (p_raw n 0)]
    have hsl :=
      isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous (hp_raw_sol n)
    have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn
      (continuous_slWeight α β c).continuousOn
      (continuous_slPotential hf.2.2.1 hu.1.continuous α β c (ω_raw n)).continuousOn
      (hsl.mono (subset_univ _)) (a := -R n) (b := R n) (t₀ := 0)
      ⟨by linarith [hR_ge n], by linarith [hR_ge n]⟩ hp0 (by simp [hdp0])
      (-R n) ⟨le_rfl, by linarith [hR_ge n]⟩
    have hpos_d := hdp_raw_negR n
    have hmul0 : slWeight α β c (-R n) * deriv (p_raw n) (-R n) = 0 := hzero.2
    linarith [mul_pos (slWeight_pos α β c (-R n)) hpos_d]
  let a : ℕ → ℝ := fun n ↦ p_raw n 0 / ρ n
  let b : ℕ → ℝ := fun n ↦ deriv (p_raw n) 0 / ρ n
  let p : ℕ → ℝ → ℝ := fun n z ↦ (ρ n)⁻¹ * p_raw n z
  have hab_sq : ∀ n : ℕ, a n ^ 2 + b n ^ 2 = 1 := fun n ↦ by
    have hne := (hρ_pos n).ne'
    have hsq : ρ n ^ 2 = p_raw n 0 ^ 2 + deriv (p_raw n) 0 ^ 2 :=
      Real.sq_sqrt (by positivity)
    dsimp [a, b]; rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hne)]
  have hp_sol : ∀ n : ℕ, IsLinearizedEigenSol f α β c (ω_raw n) u (p n) := fun n ↦
    (hp_raw_sol n).const_mul (ρ n)⁻¹
  have hp_eq_slSol : ∀ n : ℕ, ∀ z : ℝ, p n z = slSol f α β c u (ω_raw n) (a n) (b n) z :=
    fun n z ↦ by
      have hsl1 := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous (hp_sol n)
      have hsl2 := isSturmLiouvilleSolOn_slSol hf.2.2.1 hu.1.continuous α β c (ω_raw n) (a n) (b n)
      have hp0 : p n 0 = a n := by
        dsimp [p, a]; rw [inv_mul_eq_div]
      have hdp0 : slWeight α β c 0 * deriv (p n) 0 = b n := by
        have hd : deriv (p n) 0 = (ρ n)⁻¹ * deriv (p_raw n) 0 :=
          deriv_const_mul _ ((hp_raw_sol n).1 0)
        rw [hd, slWeight_of_nonpos α β c le_rfl]; dsimp [b]; simp [inv_mul_eq_div]
      exact (ODE.eq_on_Icc_of_isSturmLiouvilleSolOn
        (continuous_slWeight α β c).continuousOn
        (continuous_slPotential hf.2.2.1 hu.1.continuous α β c (ω_raw n)).continuousOn
        (hsl1.mono (subset_univ _)) (hsl2.mono (subset_univ _))
        (a := min 0 z) (b := max 0 z) (t₀ := 0) ⟨min_le_left 0 z, le_max_left 0 z⟩
        (by rw [hp0, slSol_zero]) (by rw [hdp0, slQuasi_zero])
        z ⟨min_le_right 0 z, le_max_right 0 z⟩).1
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 Ω_max ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem_K : ∀ n : ℕ, (ω_raw n, (a n, b n)) ∈ K := fun n ↦ by
    refine ⟨⟨(hω_raw n).1.le, (hω_raw n).2.le⟩, ⟨?_, ?_⟩⟩
    · rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]; nlinarith [hab_sq n, sq_nonneg (b n)]
    · rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]; nlinarith [hab_sq n, sq_nonneg (a n)]
  obtain ⟨⟨ω_inf, a_inf, b_inf⟩, hmem_inf, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq hmem_K
  have hω_lim : Tendsto (ω_raw ∘ φ) atTop (𝓝 ω_inf) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have ha_lim : Tendsto (a ∘ φ) atTop (𝓝 a_inf) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hb_lim : Tendsto (b ∘ φ) atTop (𝓝 b_inf) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  set p_inf : ℝ → ℝ := slSol f α β c u ω_inf a_inf b_inf
  have hp_inf_sol : IsLinearizedEigenSol f α β c ω_inf u p_inf :=
    (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c ω_inf a_inf b_inf).1
  have hp_inf_quasi : ∀ z : ℝ, slQuasi f α β c u ω_inf a_inf b_inf z =
      slWeight α β c z * deriv p_inf z :=
    (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c ω_inf a_inf b_inf).2
  have hclm_eval : ∀ z : ℝ,
      Tendsto (fun k ↦ slFlow f α β c u (ω_raw (φ k)) z (a (φ k), b (φ k)))
        atTop (𝓝 (slFlow f α β c u ω_inf z (a_inf, b_inf))) := fun z ↦ by
    have hflow := ((continuous_slFlow_uncurry hf.2.2.1 hu.1.continuous α β c).comp
      (continuous_id.prodMk (continuous_const (y := z)))).continuousAt.tendsto.comp hω_lim
    have he1 := (continuous_eval_const ((1 : ℝ), (0 : ℝ))).continuousAt.tendsto.comp hflow
    have he2 := (continuous_eval_const ((0 : ℝ), (1 : ℝ))).continuousAt.tendsto.comp hflow
    have hcomb := (ha_lim.smul he1).add (hb_lim.smul he2)
    have hlim_eq :
        a_inf • ((Function.uncurry (slFlow f α β c u) ∘ fun x ↦ (id x, z)) ω_inf) (1, 0) +
        b_inf • ((Function.uncurry (slFlow f α β c u) ∘ fun x ↦ (id x, z)) ω_inf) (0, 1) =
        slFlow f α β c u ω_inf z (a_inf, b_inf) := by
      have hvec : (a_inf, b_inf) =
          a_inf • ((1 : ℝ), (0 : ℝ)) + b_inf • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      dsimp [Function.comp_def]; rw [hvec, map_add, map_smul, map_smul]
    rw [← hlim_eq]
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hvec : (a (φ k), b (φ k)) =
        a (φ k) • ((1 : ℝ), (0 : ℝ)) + b (φ k) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    dsimp [Function.comp_def]; rw [hvec, map_add, map_smul, map_smul]
  have hp_ptwise : ∀ z : ℝ, Tendsto (fun k ↦ p (φ k) z) atTop (𝓝 (p_inf z)) := fun z ↦
    (continuous_fst.continuousAt.tendsto.comp (hclm_eval z)).congr fun k ↦
      (hp_eq_slSol (φ k) z).symm
  have hdp_ptwise :
      ∀ z : ℝ, Tendsto (fun k ↦ deriv (p (φ k)) z) atTop (𝓝 (deriv p_inf z)) := fun z ↦ by
    have hpair :=
      (continuous_snd.continuousAt.tendsto.comp (hclm_eval z)).const_mul (slWeight α β c z)⁻¹
    have hlim_d :
        (slWeight α β c z)⁻¹ * ((slFlow f α β c u ω_inf z) (a_inf, b_inf)).2 = deriv p_inf z := by
      have hq := hp_inf_quasi z; rw [slQuasi_apply] at hq
      rw [hq, inv_mul_cancel_left₀ (slWeight_pos α β c z).ne']
    rw [← hlim_d]
    refine hpair.congr fun k ↦ ?_
    have hq := (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c
      (ω_raw (φ k)) (a (φ k)) (b (φ k))).2 z
    have hfun : p (φ k) = slSol f α β c u (ω_raw (φ k)) (a (φ k)) (b (φ k)) :=
      funext (hp_eq_slSol (φ k))
    dsimp [Function.comp_def] at hq ⊢
    rw [slQuasi_apply, ← hfun] at hq; rw [hq, inv_mul_cancel_left₀ (slWeight_pos α β c z).ne']
  have hab_inf_sq : a_inf ^ 2 + b_inf ^ 2 = 1 := tendsto_nhds_unique
    (((ha_lim.pow 2).add (hb_lim.pow 2)).congr fun k ↦ hab_sq (φ k)) tendsto_const_nhds
  have hp_inf_nonneg : ∀ z : ℝ, 0 ≤ p_inf z := fun z ↦ by
    refine ge_of_tendsto (hp_ptwise z) ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tendsto_atTop.mp (hR_top.comp hφ_mono.tendsto_atTop) (|z| + 2))
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hRk : |z| + 2 ≤ R (φ k) := hN k hk
    exact (mul_pos (inv_pos.mpr (hρ_pos (φ k)))
      (hp_raw_ioo (φ k) z (abs_lt.mp (by linarith : |z| < R (φ k))))).le
  have hp_inf_pos : ∀ z : ℝ, 0 < p_inf z := fun z ↦ by
    refine lt_of_le_of_ne (hp_inf_nonneg z) (Ne.symm fun hp0 ↦ ?_)
    have hdp0 : deriv p_inf z = 0 :=
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t ↦ hp0 ▸ hp_inf_nonneg t)
    have hsl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous hp_inf_sol
    have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn
      (continuous_slWeight α β c).continuousOn
      (continuous_slPotential hf.2.2.1 hu.1.continuous α β c ω_inf).continuousOn
      (hsl.mono (subset_univ _)) (a := min 0 z) (b := max 0 z) (t₀ := z)
      ⟨min_le_right 0 z, le_max_right 0 z⟩ hp0 (by simp [hdp0]) 0 ⟨min_le_left 0 z, le_max_left 0 z⟩
    have ha0 : a_inf = 0 := by simpa [p_inf] using hzero.1
    have hb0 : b_inf = 0 := by
      have hq0 := hp_inf_quasi 0
      rw [slQuasi_zero, slWeight_of_nonpos α β c le_rfl] at hq0
      rw [slWeight_of_nonpos α β c le_rfl] at hzero
      change p_inf 0 = 0 ∧ Real.exp ((c - α) * 0) * deriv p_inf 0 = 0 at hzero
      linarith [hzero.2]
    rw [ha0, hb0] at hab_inf_sq; norm_num at hab_inf_sq
  have hp_ioo_scaled : ∀ n : ℕ, ∀ z ∈ Ioo (-R n) (R n), 0 < p n z := fun n z hz ↦
    mul_pos (inv_pos.mpr (hρ_pos n)) (hp_raw_ioo n z hz)
  have hp_R_scaled : ∀ n : ℕ, p n (R n) = 0 := fun n ↦ by dsimp [p]; rw [hp_raw_R n, mul_zero]
  have hp_negR_scaled : ∀ n : ℕ, p n (-R n) = 0 := fun n ↦ by
    dsimp [p]; rw [hp_raw_negR n, mul_zero]
  have hdp_R_scaled : ∀ n : ℕ, deriv (p n) (R n) < 0 := fun n ↦ by
    rw [deriv_const_mul _ ((hp_raw_sol n).1 (R n))]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hρ_pos n)) (hdp_raw_R n)
  have hdp_negR_scaled : ∀ n : ℕ, 0 < deriv (p n) (-R n) := fun n ↦ by
    rw [deriv_const_mul _ ((hp_raw_sol n).1 (-R n))]
    exact mul_pos (inv_pos.mpr (hρ_pos n)) (hdp_raw_negR n)
  obtain ⟨hp_inf_top, hdp_inf_top⟩ := tendsto_eigen_atTop_of_dirichlet_subseq hf hu
    (hR_top.comp hφ_mono.tendsto_atTop) (fun n ↦ (hω_raw n).1) hmem_inf.1.1 hp_sol
    hp_R_scaled hp_ioo_scaled hdp_R_scaled hp_inf_sol hp_inf_pos hp_ptwise hdp_ptwise
  obtain ⟨hp_inf_bot, hdp_inf_bot⟩ := tendsto_eigen_atBot_of_dirichlet_subseq hf hu
    (hR_top.comp hφ_mono.tendsto_atTop) (fun n ↦ (hω_raw n).1) hmem_inf.1.1 hp_sol
    hp_negR_scaled hp_ioo_scaled hdp_negR_scaled hp_inf_sol hp_inf_pos hp_ptwise hdp_ptwise
  -- Strict positivity `0 < ω_inf`
  have hω_inf_pos : 0 < ω_inf := by
    refine lt_of_le_of_ne hmem_inf.1.1 (Ne.symm fun hω0 ↦ ?_)
    let φ₀ := phiZero f α β c u
    have hφ₀z₀ : φ₀ z₀ = 0 := hφz₀
    let W : ℝ → ℝ := fun z ↦ slWeight α β c z * (φ₀ z * deriv p_inf z - deriv φ₀ z * p_inf z)
    have hW_d := wronskian_phiZero_hasDerivAt hf.2.2.1 hu (hω0 ▸ hp_inf_sol)
    have hW_const : ∀ z : ℝ, W z = W 0 := fun z ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hW_d t).differentiableAt)
        (fun t ↦ by rw [(hW_d t).deriv]; ring) z 0
    obtain ⟨hbot1, hbot2⟩ := tendsto_slWeight_mul_deriv_front_atBot hf hu
    have hW_bot : Tendsto W atBot (𝓝 0) := by
      have hev : W =ᶠ[atBot] fun z ↦ (slWeight α β c z * deriv u z) * deriv p_inf z -
          (slWeight α β c z * deriv (deriv u) z) * p_inf z := by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
        have hφeq : EqOn φ₀ (deriv u) (Iio 0) := fun t ht ↦
          phiZero_eq_deriv_of_nonpos hf.2.2.1 hu ht.le
        have hdφ : deriv φ₀ z = deriv (deriv u) z :=
          Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hz) fun t ht ↦ hφeq ht)
        dsimp [W]; rw [hφeq hz, hdφ]; ring
      exact (((hbot1.mul hdp_inf_bot).sub (hbot2.mul hp_inf_bot)).congr' hev.symm).trans_eq
        (by ring_nf)
    have hWz₀ : W z₀ = 0 := (hW_const z₀).trans
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ (hW_const z).symm) hW_bot)
    have hφ₀_sol : IsLinearizedEigenSol f α β c 0 u φ₀ :=
      (isLinearizedEigenSol_slSol hf.2.2.1 hu.1.continuous α β c 0 (deriv u 0)
        (-(c - α) * deriv u 0 - f (u 0))).1
    have hφ₀_sl := isSturmLiouvilleSolOn_of_isLinearizedEigenSol hf.2.2.1 hu.1.continuous hφ₀_sol
    have hdφ₀_ne : deriv φ₀ z₀ ≠ 0 := fun hd0 ↦ by
      have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn
        (continuous_slWeight α β c).continuousOn
        (continuous_slPotential hf.2.2.1 hu.1.continuous α β c 0).continuousOn
        (hφ₀_sl.mono (subset_univ _)) (a := 0) (b := z₀) (t₀ := z₀)
        ⟨hz₀_pos.le, le_rfl⟩ hφ₀z₀ (by simp [hd0]) 0 ⟨le_rfl, hz₀_pos.le⟩
      have hφ0 : φ₀ 0 = deriv u 0 := phiZero_eq_deriv_of_nonpos hf.2.2.1 hu le_rfl
      linarith [hzero.1, hu.2.2.2.2.2.1 0]
    have hdφ₀_np : deriv φ₀ z₀ ≤ 0 := le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp (hφ₀_sol.1 z₀).hasDerivAt).mono_left
        (nhdsWithin_mono z₀ (s := Iio z₀) (t := {z₀}ᶜ) fun _ hx ↦ ne_of_lt hx))
      (eventually_of_mem (Ioo_mem_nhdsLT hz₀_pos) fun t ht ↦ by
        rw [slope_def_field, hφ₀z₀, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hφ_pos_left t ht.2.le ht.2).le (sub_neg.mpr ht.2).le)
    have hWz₀_pos : 0 < W z₀ := by
      have hneg : -(deriv φ₀ z₀ * p_inf z₀) = (-deriv φ₀ z₀) * p_inf z₀ := by ring
      dsimp [W]; rw [hφ₀z₀, zero_mul, zero_sub, hneg]
      exact mul_pos (slWeight_pos α β c z₀)
        (mul_pos (neg_pos.mpr (lt_of_le_of_ne hdφ₀_np hdφ₀_ne)) (hp_inf_pos z₀))
    linarith
  exact ⟨ω_inf, hω_inf_pos, p_inf, hp_inf_sol, ⟨0, (hp_inf_pos 0).ne'⟩,
    hp_inf_bot, hp_inf_top, hdp_inf_bot, hdp_inf_top⟩

end Type2Instability

end Papers.arxiv_2410_19824
