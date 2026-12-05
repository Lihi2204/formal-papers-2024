module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Qiyao Peng, Cordula
   Reisch, "Studying wildfire fronts using advection-diffusion-reaction models",
   arXiv:2401.17468, https://arxiv.org/abs/2401.17468, DOI:
   https://doi.org/10.1007/978-3-031-86169-7_19. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_17468.Defs
public import Papers.arxiv_2401_17468.WaveDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2401_17468.ADRModel
import Papers.arxiv_2401_17468.TravellingWaveODE

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for the Wildfire ADR PDE and Travelling Wave ODE

Unconditional, standard-Lean-axiom witnesses for `arXiv:2401.17468`:
1. `exists_nondegenerate_travellingWave_constK`: positive travelling-wave solution $(U, V, z)$ of
   System (15)–(16), Equations (10)–(12), and the 1D dimensionless ADR-PF PDE (Equations (7)–(9))
   for $w = c = \gamma = 1$, $K \equiv 1$, and a shooting parameter $h \in (9/100, 1/4)$.
2. `exists_nondegenerate_dimensional_and_dimensionless_ADR_ND`: non-constant 2D solution on
   $\mathbb{R}^2$ simultaneously satisfying Equations (1) and (7) with nonzero gradient and
   divergence.
-/

public section
namespace Papers.arxiv_2401_17468
open Filter MeasureTheory Set Topology

/-! ### Part 1: Elementary Calculus Helpers and Potential Analysis -/
private noncomputable def z0 (h : ℝ) : ℝ := 1 / Real.sqrt h
private noncomputable def pot (h s : ℝ) : ℝ :=
  (h / 2) * s ^ 2 - s - Real.exp (z0 h - s) + 1 + z0 h
private noncomputable def potDeriv (h s : ℝ) : ℝ := h * s - 1 + Real.exp (z0 h - s)
private noncomputable def potDeriv2 (h s : ℝ) : ℝ := h - Real.exp (z0 h - s)
private noncomputable def paramPt (h θ : ℝ) : ℝ := z0 h + θ * (1 / h - z0 h)
private noncomputable def minPot (h : ℝ) : ℝ :=
  sInf ((fun θ ↦ pot h (paramPt h θ)) '' Icc (0 : ℝ) 1)
private lemma pot_at_z0 {h : ℝ} (hh : 0 < h) : pot h (z0 h) = 1 / 2 := by
  dsimp [pot, z0]; rw [sub_self, Real.exp_zero]
  field_simp [(Real.sqrt_pos.mpr hh).ne']; rw [Real.sq_sqrt hh.le]; ring
private lemma hasDerivAt_const_sub (c s : ℝ) : HasDerivAt (fun x : ℝ ↦ c - x) (-1) s := by
  simpa using (hasDerivAt_id s).const_sub c
private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := (1 / 2 : ℝ)) (Or.inl hx.ne')
  rw [show (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt from
    funext fun t ↦ (Real.sqrt_eq_rpow t).symm] at h1
  convert h1 using 1
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring
private lemma hasDerivAt_pot (h s : ℝ) : HasDerivAt (pot h) (potDeriv h s) s := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have h1 : HasDerivAt (fun x : ℝ ↦ (h / 2) * x ^ 2 - x) ((h / 2) * (2 * s) - 1) s :=
    (hp.const_mul (h / 2)).sub (hasDerivAt_id s)
  have h3 : HasDerivAt (pot h) (((h / 2) * (2 * s) - 1) - Real.exp (z0 h - s) * (-1) + 0 + 0) s :=
    ((h1.sub (hasDerivAt_const_sub (z0 h) s).exp).add (hasDerivAt_const s (1 : ℝ))).add
      (hasDerivAt_const s (z0 h))
  convert h3 using 1; dsimp [potDeriv]; ring
private lemma hasDerivAt_potDeriv (h s : ℝ) : HasDerivAt (potDeriv h) (potDeriv2 h s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ h * x - 1) (h * 1 - 0) s :=
    ((hasDerivAt_id s).const_mul h).sub (hasDerivAt_const s (1 : ℝ))
  have h3 : HasDerivAt (potDeriv h) ((h * 1 - 0) + Real.exp (z0 h - s) * (-1)) s :=
    h1.add (hasDerivAt_const_sub (z0 h) s).exp
  convert h3 using 1; dsimp [potDeriv2]; ring
private lemma continuous_pot (h : ℝ) : Continuous (pot h) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_pot h s).continuousAt
private lemma exists_left_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {a d ε : ℝ}
    (hd : HasDerivAt f d a) (hd_pos : 0 < d) (hε : 0 < ε) : ∃ t ∈ Ioo (a - ε) a, f t < f a := by
  have hev := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Ioi_mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev; set t := a - min (ε / 2) (δ / 2)
  have ht_lt : t < a := by linarith [lt_min (half_pos hε) (half_pos hδ)]
  have ht_dist : dist t a < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]; linarith [min_le_right (ε / 2) (δ / 2)]
  have hsl := hδ_prop ht_dist ht_lt.ne; rw [slope_def_field] at hsl
  have hmul := mul_neg_of_pos_of_neg hsl (sub_neg.mpr ht_lt)
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_lt.ne)] at hmul
  exact ⟨t, ⟨by linarith [min_le_left (ε / 2) (δ / 2)], ht_lt⟩, by linarith⟩
private lemma z0_lt_inv {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) : z0 h < 1 / h := by
  dsimp [z0]; have hsq_lt : Real.sqrt h < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using hh1
  have h1 := mul_lt_mul_of_pos_left hsq_lt (Real.sqrt_pos.mpr hh0)
  rw [Real.mul_self_sqrt hh0.le, mul_one] at h1; exact one_div_lt_one_div_of_lt hh0 h1
private lemma pot_param_image_bddBelow (h : ℝ) :
    BddBelow ((fun θ ↦ pot h (paramPt h θ)) '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image ((continuous_pot h).comp
    (continuous_const.add (continuous_id.mul continuous_const)))).bddBelow
private lemma minPot_at_nine_hundredths_neg : minPot (9 / 100) < 0 := by
  have hz : z0 (9 / 100) = 10 / 3 := by
    dsimp [z0]; rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hval : pot (9 / 100) (paramPt (9 / 100) (6 / 7)) < 0 := by
    rw [show paramPt (9 / 100) (6 / 7) = 10 by dsimp [paramPt]; rw [hz]; norm_num]
    dsimp [pot]; rw [hz]; linarith [Real.exp_pos (10 / 3 - 10 : ℝ)]
  exact lt_of_le_of_lt (csInf_le (pot_param_image_bddBelow _)
    ⟨6 / 7, ⟨by norm_num, by norm_num⟩, rfl⟩) hval
private lemma minPot_at_quarter_pos : 0 < minPot (1 / 4) := by
  have hz : z0 (1 / 4) = 2 := by
    dsimp [z0]; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlog : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]; linarith [Real.exp_one_lt_d9]
  have hmono : Monotone (pot (1 / 4)) :=
    monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_pot (1 / 4) s).differentiableAt) fun s ↦ by
      rw [(hasDerivAt_pot (1 / 4) s).deriv]; dsimp [potDeriv]; rw [hz]
      have hle := Real.add_one_le_exp (2 - s + Real.log 4)
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hle; linarith
  have hp2 := pot_at_z0 (by norm_num : (0 : ℝ) < 1 / 4); rw [hz] at hp2
  have hge : (1 / 2 : ℝ) ≤ minPot (1 / 4) :=
    le_csInf ⟨pot (1 / 4) (paramPt (1 / 4) 0), ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ fun y hy ↦ by
      rcases hy with ⟨θ, ⟨hθ0, _⟩, rfl⟩; rw [← hp2]
      exact hmono (by dsimp [paramPt]; rw [hz]; linarith)
  linarith
private lemma continuousOn_minPot : ContinuousOn minPot (Icc (9 / 100 : ℝ) (1 / 4)) := by
  let S : Set ℝ := Icc (9 / 100 : ℝ) (1 / 4); let F : ℝ × ℝ → ℝ := fun p ↦ pot p.1 (paramPt p.1 p.2)
  have hFcont : ContinuousOn F (S ×ˢ Icc (0 : ℝ) 1) := by
    have hz0 : ContinuousOn (fun p : ℝ × ℝ ↦ z0 p.1) (S ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_const.div (Real.continuous_sqrt.comp continuous_fst).continuousOn fun p hp ↦
        (Real.sqrt_pos.mpr (by linarith [hp.1.1])).ne'
    have hpar : ContinuousOn (fun p : ℝ × ℝ ↦ paramPt p.1 p.2) (S ×ˢ Icc (0 : ℝ) 1) :=
      hz0.add (continuous_snd.continuousOn.mul
        ((continuousOn_const.div continuous_fst.continuousOn fun p hp ↦ by linarith [hp.1.1]).sub
          hz0))
    exact ((((continuous_fst.continuousOn.div_const 2).mul (hpar.pow 2)).sub hpar).sub
      (Real.continuous_exp.comp_continuousOn (hz0.sub hpar))).add continuousOn_const |>.add hz0
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFcont)
  rw [Metric.continuousOn_iff]; intro h₁ hh₁ ε hε
  obtain ⟨δ, hδ, hstep⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h₂ hh₂ hdist ↦ ?_⟩
  have hbound : ∀ a b, a ∈ S → b ∈ S → dist a b < δ → minPot a ≤ minPot b + ε / 2 :=
    fun a b ha hb hab ↦ by
      have hinf : minPot a - ε / 2 ≤ minPot b :=
        le_csInf ⟨F (b, 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun y hy ↦ by
          rcases hy with ⟨θ, hθ, rfl⟩
          have hF := hstep (a, θ) ⟨ha, hθ⟩ (b, θ) ⟨hb, hθ⟩
            (by rw [Prod.dist_eq, dist_self]; exact max_lt hab hδ)
          have hmin : minPot a ≤ F (a, θ) := csInf_le (pot_param_image_bddBelow a) ⟨θ, hθ, rfl⟩
          rw [Real.dist_eq, abs_lt] at hF; dsimp [F] at hF hmin; linarith
      linarith
  have h12 := hbound h₁ h₂ hh₁ hh₂ (by rwa [dist_comm])
  have h21 := hbound h₂ h₁ hh₂ hh₁ hdist
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma exists_shooting_params :
    ∃ h ∈ Ioo (0 : ℝ) 1, ∃ s₂ ∈ Ioo (z0 h) (1 / h), pot h s₂ = 0 ∧ potDeriv h s₂ = 0 ∧
      (∀ s ∈ Ico (z0 h) s₂, 0 < pot h s) ∧ (∀ s < s₂, pot h s < (h / 2) * (s₂ - s) ^ 2) := by
  obtain ⟨h, hhIcc, hmin0⟩ := intermediate_value_Icc (by norm_num : (9 / 100 : ℝ) ≤ 1 / 4)
    continuousOn_minPot ⟨minPot_at_nine_hundredths_neg.le, minPot_at_quarter_pos.le⟩
  have hh0 : 0 < h := by linarith [hhIcc.1]
  have hh1 : h < 1 := by linarith [hhIcc.2]
  have hzlt : z0 h < 1 / h := z0_lt_inv hh0 hh1
  obtain ⟨θ₂, hθ₂, hθ₂min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : (Icc (0 : ℝ) 1).Nonempty) ((continuous_pot h).comp
      (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  set s₂ := paramPt h θ₂
  have hpot_ge : ∀ s ∈ Icc (z0 h) (1 / h), 0 ≤ pot h s := fun s hs ↦ by
    have hdiff : 0 < 1 / h - z0 h := sub_pos.mpr hzlt
    let θ := (s - z0 h) / (1 / h - z0 h)
    have hpar : paramPt h θ = s := by dsimp [paramPt, θ]; rw [div_mul_cancel₀ _ hdiff.ne']; ring
    rw [← hmin0, ← hpar]
    exact csInf_le (pot_param_image_bddBelow h)
      ⟨θ, ⟨div_nonneg (sub_nonneg.mpr hs.1) hdiff.le, (div_le_one hdiff).mpr (by linarith [hs.2])⟩,
        rfl⟩
  have hs₂_mem : s₂ ∈ Icc (z0 h) (1 / h) := by
    dsimp [s₂, paramPt]; have := (sub_pos.mpr hzlt).le
    exact ⟨by nlinarith [hθ₂.1], by nlinarith [hθ₂.2]⟩
  have hs₂_zero : pot h s₂ = 0 := le_antisymm (by
    rw [← hmin0]; exact le_csInf ⟨pot h s₂, θ₂, hθ₂, rfl⟩ fun _ ⟨θ, hθ, hy⟩ ↦ hy ▸ hθ₂min hθ)
    (hpot_ge s₂ hs₂_mem)
  have hs₂_ne_left : s₂ ≠ z0 h := fun heq ↦ by
    have h1 := pot_at_z0 hh0; rw [← heq, hs₂_zero] at h1; norm_num at h1
  have hs₂_ne_right : s₂ ≠ 1 / h := fun heq ↦ by
    have hd_pos : 0 < potDeriv h (1 / h) := by
      dsimp [potDeriv]; rw [mul_one_div_cancel hh0.ne']; linarith [Real.exp_pos (z0 h - 1 / h)]
    obtain ⟨t, ht_Ioo, ht_lt⟩ := exists_left_lt_of_hasDerivAt_pos (hasDerivAt_pot h (1 / h))
      hd_pos (sub_pos.mpr hzlt)
    rw [← heq, hs₂_zero] at ht_lt; linarith [hpot_ge t ⟨by linarith [ht_Ioo.1], ht_Ioo.2.le⟩]
  have hs₂_Ioo : s₂ ∈ Ioo (z0 h) (1 / h) :=
    ⟨lt_of_le_of_ne hs₂_mem.1 hs₂_ne_left.symm, lt_of_le_of_ne hs₂_mem.2 hs₂_ne_right⟩
  have hderiv2 : potDeriv h s₂ = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₂_Ioo)
      fun s hs ↦ by rw [hs₂_zero]; exact hpot_ge s ⟨hs.1.le, hs.2.le⟩) (hasDerivAt_pot h s₂)
  have hpot_pos : ∀ s ∈ Ico (z0 h) s₂, 0 < pot h s := fun s hs ↦ by
    rcases eq_or_lt_of_le (hpot_ge s ⟨hs.1, hs.2.le.trans hs₂_mem.2⟩) with hzero | hpos
    · exfalso
      have hs_ne : s ≠ z0 h := fun heq ↦ by rw [heq, pot_at_z0 hh0] at hzero; norm_num at hzero
      have hs_Ioo : s ∈ Ioo (z0 h) (1 / h) := ⟨lt_of_le_of_ne hs.1 hs_ne.symm, hs.2.trans hs₂_Ioo.2⟩
      have hds : potDeriv h s = 0 :=
        IsLocalMin.hasDerivAt_eq_zero (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_Ioo)
          fun t ht ↦ by rw [← hzero]; exact hpot_ge t ⟨ht.1.le, ht.2.le⟩) (hasDerivAt_pot h s)
      set s_c := z0 h - Real.log h
      by_cases hsc : s_c ≤ s
      · have hmono_d := strictMonoOn_of_deriv_pos (convex_Ici s_c)
          (fun t _ ↦ (hasDerivAt_potDeriv h t).continuousAt.continuousWithinAt) fun t ht ↦ by
            rw [interior_Ici] at ht; rw [(hasDerivAt_potDeriv h t).deriv]; dsimp [potDeriv2]
            have := Real.exp_lt_exp.mpr (show z0 h - t < Real.log h by linarith [mem_Ioi.mp ht])
            rw [Real.exp_log hh0] at this; linarith
        linarith [hmono_d hsc (le_trans hsc hs.2.le) hs.2]
      · push Not at hsc; set b := min s_c s₂; have hsb : s < b := lt_min hsc hs.2
        have hanti_d := strictAntiOn_of_deriv_neg (convex_Iic s_c)
          (fun t _ ↦ (hasDerivAt_potDeriv h t).continuousAt.continuousWithinAt) fun t ht ↦ by
            rw [interior_Iic] at ht; rw [(hasDerivAt_potDeriv h t).deriv]; dsimp [potDeriv2]
            have := Real.exp_lt_exp.mpr (show Real.log h < z0 h - t by linarith [mem_Iio.mp ht])
            rw [Real.exp_log hh0] at this; linarith
        have hanti_p := strictAntiOn_of_deriv_neg (convex_Icc s b) (continuous_pot h).continuousOn
          fun t ht ↦ by
            rw [interior_Icc] at ht; rw [(hasDerivAt_pot h t).deriv]
            linarith [hanti_d hsc.le (ht.2.le.trans (min_le_left _ _)) ht.1]
        linarith [hanti_p ⟨le_rfl, hsb.le⟩ ⟨hsb.le, le_rfl⟩ hsb,
          hpot_ge b ⟨hs.1.trans hsb.le, (min_le_right _ _).trans hs₂_mem.2⟩]
    · exact hpos
  have hquad : ∀ s < s₂, pot h s < (h / 2) * (s₂ - s) ^ 2 := by
    let q : ℝ → ℝ := fun s ↦ (h / 2) * (s₂ - s) ^ 2 - pot h s
    have hq_deriv : ∀ s, HasDerivAt q (Real.exp (z0 h - s₂) - Real.exp (z0 h - s)) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (h / 2) * (s₂ - x) ^ 2) (-h * (s₂ - s)) s := by
        convert ((hasDerivAt_const_sub s₂ s).pow 2).const_mul (h / 2) using 1; ring
      convert h1.sub (hasDerivAt_pot h s) using 1; dsimp [potDeriv] at hderiv2 ⊢; linarith
    have hanti_q := strictAntiOn_of_deriv_neg (convex_Iic s₂)
      (fun s _ ↦ (hq_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ by
        rw [interior_Iic] at hs; rw [(hq_deriv s).deriv]
        linarith [Real.exp_lt_exp.mpr (show z0 h - s₂ < z0 h - s by linarith [mem_Iio.mp hs])]
    intro s hs; have hq0 : q s₂ = 0 := by dsimp [q]; rw [sub_self, hs₂_zero]; ring
    have hgt := hanti_q hs.le le_rfl hs; dsimp [q] at hgt; linarith
  exact ⟨h, ⟨hh0, hh1⟩, s₂, hs₂_Ioo, hs₂_zero, hderiv2, hpot_pos, hquad⟩

/-! ### Part 2: Inverse-Derivative, Gluing, and Negative-Branch Quadrature -/
private lemma hasDerivWithinAt_left_inverse {Φ ψ : ℝ → ℝ} {S : Set ℝ} {y₀ d : ℝ}
    (hΦ : HasDerivAt Φ d (ψ y₀)) (hd : d ≠ 0) (hinv : ∀ y ∈ S, Φ (ψ y) = y) (hy₀ : y₀ ∈ S)
    (hcont : ContinuousWithinAt ψ S y₀) : HasDerivWithinAt ψ d⁻¹ S y₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hψ_tend : Tendsto ψ (𝓝[S \ {y₀}] y₀) (𝓝[≠] (ψ y₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hcont.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy heq
    have h1 := hinv y hy.1; rw [heq, hinv y₀ hy₀] at h1; exact hy.2 h1.symm
  refine (((hasDerivAt_iff_tendsto_slope.mp hΦ).comp hψ_tend).inv₀ hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply, slope_def_field, hinv y hy.1, hinv y₀ hy₀, inv_div]
private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hl : HasDerivWithinAt f f' (Iic a) a) (hr : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]; exact hl.union hr
private lemma exists_neg_branch {h s₂ : ℝ} (hh0 : 0 < h) (hs₂ : s₂ ∈ Ioo (z0 h) (1 / h))
    (hpot_pos : ∀ s ∈ Ico (z0 h) s₂, 0 < pot h s)
    (hquad : ∀ s < s₂, pot h s < (h / 2) * (s₂ - s) ^ 2) :
    ∃ z_neg : ℝ → ℝ, z_neg 0 = z0 h ∧ (∀ ξ ≤ 0, z_neg ξ ∈ Ico (z0 h) s₂) ∧
      ContinuousOn z_neg (Iic (0 : ℝ)) ∧
      (∀ ξ ≤ 0, HasDerivWithinAt z_neg (-Real.sqrt (2 * pot h (z_neg ξ))) (Iic (0 : ℝ)) ξ) ∧
      Tendsto z_neg atBot (𝓝 s₂) := by
  have hsq_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
  obtain ⟨δ₀, hδ₀, hδ₀_pos⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_pot h).continuousAt.eventually
      (Ioi_mem_nhds (by rw [pot_at_z0 hh0]; norm_num : (0 : ℝ) < pot h (z0 h))))
  have hpot_open : ∀ s ∈ Ioo (z0 h - δ₀) s₂, 0 < pot h s := fun s hs ↦ by
    by_cases hle : z0 h ≤ s
    · exact hpot_pos s ⟨hle, hs.2⟩
    · push Not at hle; refine hδ₀_pos ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hle)]; linarith [hs.1]
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * pot h t))⁻¹
  have hg_cont : ContinuousOn g (Ioo (z0 h - δ₀) s₂) := ContinuousOn.inv₀
    (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (continuous_pot h).continuousOn))
    fun t ht ↦ (Real.sqrt_pos.mpr (mul_pos two_pos (hpot_open t ht))).ne'
  let Φ : ℝ → ℝ := fun s ↦ -∫ t in z0 h..s, g t
  have hΦ_z0 : Φ (z0 h) = 0 := by dsimp [Φ]; simp
  have hΦ_int : ∀ s ∈ Ioo (z0 h - δ₀) s₂, IntervalIntegrable g volume (z0 h) s := fun s hs ↦
    (hg_cont.mono (show uIcc (z0 h) s ⊆ Ioo (z0 h - δ₀) s₂ from fun t ht ↦
      ⟨lt_of_lt_of_le (lt_min (by linarith) hs.1) ht.1,
        lt_of_le_of_lt ht.2 (max_lt hs₂.1 hs.2)⟩)).intervalIntegrable
  have hΦ_deriv : ∀ s ∈ Ioo (z0 h - δ₀) s₂, HasDerivAt Φ (-g s) s := fun s hs ↦ by
    have hmem : Ioo (z0 h - δ₀) s₂ ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    exact (intervalIntegral.integral_hasDerivAt_right (hΦ_int s hs)
      (by rw [← nhdsWithin_eq_nhds.mpr hmem]
          exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin isOpen_Ioo.measurableSet s)
      (hg_cont.continuousAt hmem)).neg
  have hΦ_cont : ContinuousOn Φ (Ico (z0 h) s₂) := fun s hs ↦
    (hΦ_deriv s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt
  have hΦ_anti : StrictAntiOn Φ (Ico (z0 h) s₂) :=
    strictAntiOn_of_deriv_neg (convex_Ico (z0 h) s₂) hΦ_cont fun s hs ↦ by
      rw [interior_Ico] at hs; rw [(hΦ_deriv s ⟨by linarith [hs.1], hs.2⟩).deriv]
      exact neg_neg_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr
        (mul_pos two_pos (hpot_pos s ⟨hs.1.le, hs.2⟩))))
  have hΦ_tend_bot : Tendsto Φ (𝓝[<] s₂) atBot := by
    have hsub : Tendsto (fun s ↦ s₂ - s) (𝓝[<] s₂) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
      · rw [← sub_self s₂]
        exact ((tendsto_const_nhds (x := s₂)).sub tendsto_id).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs
    refine tendsto_atBot_mono' (𝓝[<] s₂) ?_
      ((tendsto_id.const_mul_atBot (inv_pos.mpr hsq_pos)).comp
        (tendsto_atBot_add_const_right _ (-Real.log (s₂ - z0 h))
          (Real.tendsto_log_nhdsGT_zero.comp hsub)))
    filter_upwards [Ioo_mem_nhdsLT hs₂.1] with s hs
    have hlog_c : ContinuousOn (fun t : ℝ ↦ (s₂ - t)⁻¹) (uIcc (z0 h) s) := by
      rw [uIcc_of_le hs.1.le]
      exact ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
        linarith [ht.2, hs.2]
    have hmono := intervalIntegral.integral_mono_on hs.1.le
      (hlog_c.intervalIntegrable.const_mul (Real.sqrt h)⁻¹)
      (hΦ_int s ⟨by linarith [hs.1], hs.2⟩) fun t ht ↦ by
        have ht_lt : t < s₂ := lt_of_le_of_lt ht.2 hs.2
        have hsq_lt : Real.sqrt (2 * pot h t) < Real.sqrt h * (s₂ - t) := by
          rw [Real.sqrt_lt' (mul_pos hsq_pos (sub_pos.mpr ht_lt)), mul_pow, Real.sq_sqrt hh0.le]
          linarith [hquad t ht_lt]
        have hinv := (inv_lt_inv₀ (mul_pos hsq_pos (sub_pos.mpr ht_lt))
          (Real.sqrt_pos.mpr (mul_pos two_pos (hpot_pos t ⟨ht.1, ht_lt⟩)))).mpr hsq_lt
        rw [mul_inv] at hinv; exact hinv.le
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ -Real.log (s₂ - x))
        (fun t ht ↦ by rw [uIcc_of_le hs.1.le] at ht
                       convert ((hasDerivAt_const_sub s₂ t).log
                         (by linarith [ht.2, hs.2] : s₂ - t ≠ 0)).neg using 1; ring)
        hlog_c.intervalIntegrable] at hmono
    dsimp [Φ]; linarith
  have hΦ_surj : ∀ ξ ≤ (0 : ℝ), ∃ s ∈ Ico (z0 h) s₂, Φ s = ξ := fun ξ hξ ↦ by
    rcases eq_or_lt_of_le hξ with rfl | hξ_lt
    · exact ⟨z0 h, ⟨le_rfl, hs₂.1⟩, hΦ_z0⟩
    · obtain ⟨b, hb_lt, hb_Ioo⟩ :=
        ((hΦ_tend_bot.eventually (eventually_lt_atBot ξ)).and (Ioo_mem_nhdsLT hs₂.1)).exists
      obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc' hb_Ioo.1.le
        (hΦ_cont.mono fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hb_Ioo.2⟩)
        ⟨hb_lt.le, by rw [hΦ_z0]; exact hξ_lt.le⟩
      exact ⟨s, ⟨hs_Icc.1, lt_of_le_of_lt hs_Icc.2 hb_Ioo.2⟩, hs_eq⟩
  let z_neg : ℝ → ℝ := fun ξ ↦ if hξ : ξ ≤ 0 then (hΦ_surj ξ hξ).choose else z0 h
  have hz_neg_mem : ∀ ξ ≤ 0, z_neg ξ ∈ Ico (z0 h) s₂ := fun ξ hξ ↦ by
    simp only [z_neg, hξ, ↓reduceDIte]; exact (hΦ_surj ξ hξ).choose_spec.1
  have hz_neg_Φ : ∀ ξ ≤ 0, Φ (z_neg ξ) = ξ := fun ξ hξ ↦ by
    simp only [z_neg, hξ, ↓reduceDIte]; exact (hΦ_surj ξ hξ).choose_spec.2
  have hz_neg_zero : z_neg 0 = z0 h :=
    hΦ_anti.injOn (hz_neg_mem 0 le_rfl) ⟨le_rfl, hs₂.1⟩ (by rw [hz_neg_Φ 0 le_rfl, hΦ_z0])
  have hz_lt : ∀ {ξ s}, ξ ≤ 0 → s ∈ Ico (z0 h) s₂ → Φ s < ξ → z_neg ξ < s := fun hξ hs hgt ↦ by
    by_contra hle; push Not at hle
    have := hΦ_anti.antitoneOn hs (hz_neg_mem _ hξ) hle; rw [hz_neg_Φ _ hξ] at this; linarith
  have hz_gt : ∀ {ξ s}, ξ ≤ 0 → s ∈ Ico (z0 h) s₂ → ξ < Φ s → s < z_neg ξ := fun hξ hs hlt ↦ by
    by_contra hle; push Not at hle
    have := hΦ_anti.antitoneOn (hz_neg_mem _ hξ) hs hle; rw [hz_neg_Φ _ hξ] at this; linarith
  have hz_neg_cont : ContinuousOn z_neg (Iic (0 : ℝ)) := by
    rw [Metric.continuousOn_iff]; intro ξ₀ hξ₀ ε hε; have hs₀ := hz_neg_mem ξ₀ hξ₀
    set sHi := min (z_neg ξ₀ + ε / 2) ((z_neg ξ₀ + s₂) / 2)
    have hsHi_gt : z_neg ξ₀ < sHi := lt_min (by linarith) (by linarith [hs₀.2])
    have hsHi_m : sHi ∈ Ico (z0 h) s₂ :=
      ⟨hs₀.1.trans hsHi_gt.le, lt_of_le_of_lt (min_le_right _ _) (by linarith [hs₀.2])⟩
    have hΦHi : Φ sHi < ξ₀ := by rw [← hz_neg_Φ ξ₀ hξ₀]; exact hΦ_anti hs₀ hsHi_m hsHi_gt
    by_cases h0 : ξ₀ = 0
    · refine ⟨ξ₀ - Φ sHi, by linarith, fun ξ hξ hd ↦ ?_⟩; rw [Real.dist_eq, abs_lt] at hd ⊢
      have := hz_lt hξ hsHi_m (by linarith)
      have : z_neg ξ₀ ≤ z_neg ξ := by rw [h0, hz_neg_zero]; exact (hz_neg_mem ξ hξ).1
      exact ⟨by linarith, by linarith [min_le_left (z_neg ξ₀ + ε / 2) ((z_neg ξ₀ + s₂) / 2)]⟩
    · set sLo := max (z_neg ξ₀ - ε / 2) (z0 h)
      have hsLo_lt : sLo < z_neg ξ₀ := max_lt (by linarith)
        (hz_gt hξ₀ ⟨le_rfl, hs₂.1⟩ (by rw [hΦ_z0]; exact lt_of_le_of_ne hξ₀ h0))
      have hsLo_m : sLo ∈ Ico (z0 h) s₂ := ⟨le_max_right _ _, hsLo_lt.trans hs₀.2⟩
      have hΦLo : ξ₀ < Φ sLo := by rw [← hz_neg_Φ ξ₀ hξ₀]; exact hΦ_anti hsLo_m hs₀ hsLo_lt
      refine ⟨min (ξ₀ - Φ sHi) (Φ sLo - ξ₀), lt_min (by linarith) (by linarith), fun ξ hξ hd ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hd ⊢
      have := hz_lt hξ hsHi_m (by linarith [min_le_left (ξ₀ - Φ sHi) (Φ sLo - ξ₀)])
      have := hz_gt hξ hsLo_m (by linarith [min_le_right (ξ₀ - Φ sHi) (Φ sLo - ξ₀)])
      exact ⟨by linarith [le_max_left (z_neg ξ₀ - ε / 2) (z0 h)],
        by linarith [min_le_left (z_neg ξ₀ + ε / 2) ((z_neg ξ₀ + s₂) / 2)]⟩
  refine ⟨z_neg, hz_neg_zero, hz_neg_mem, hz_neg_cont, fun ξ hξ ↦ ?_, ?_⟩
  · have hm := hz_neg_mem ξ hξ
    convert hasDerivWithinAt_left_inverse (hΦ_deriv (z_neg ξ) ⟨by linarith [hm.1], hm.2⟩)
      (neg_ne_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr
        (mul_pos two_pos (hpot_pos (z_neg ξ) hm)))).ne') hz_neg_Φ hξ (hz_neg_cont ξ hξ) using 1
    dsimp [g]; rw [inv_neg, inv_inv]
  · rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_atBot]
    set a := max (z0 h) (s₂ - ε / 2)
    have ha_m : a ∈ Ico (z0 h) s₂ := ⟨le_max_left _ _, max_lt hs₂.1 (by linarith)⟩
    refine ⟨Φ a - 1, fun ξ hξ ↦ ?_⟩
    have hΦa : Φ a ≤ 0 := by rw [← hΦ_z0]; exact hΦ_anti.antitoneOn ⟨le_rfl, hs₂.1⟩ ha_m ha_m.1
    have := hz_gt (ξ := ξ) (by linarith) ha_m (by linarith)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hz_neg_mem ξ (by linarith)).2)]
    linarith [le_max_right (z0 h) (s₂ - ε / 2)]

/-! ### Part 3: Travelling Wave Witness for Constant Diffusivity $K \equiv 1$ -/

/-- Unconditional, non-degenerate witness showing joint satisfiability of the split-domain
travelling-wave ODE (`IsSplitTWODESolution`, `TravellingWaveODEBoundary`), transformed ODE and
boundary conditions (`TransformedTWODE`, `TransformedTWBoundary`), thermal energy integral
(`thermalEnergy`), 1D dimensionless ADR-PF PDE (`DimensionlessADRPFPDE`,
`PDEInitialBoundaryConditions`), and forward/backward wave existence (`ExistsForwardTW`,
`ExistsBackwardTW`) for $w = c = \gamma = 1$, $K \equiv 1$, and $h \in (0, 1)$. -/
theorem exists_nondegenerate_travellingWave_constK :
    ∃ h ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ U V z : ℝ → ℝ,
      (∀ ξ, 0 < U ξ) ∧ (∀ ξ, 0 < V ξ) ∧
      IsSplitTWODESolution 1 1 h 1 (fun _ ↦ 1) U V z ∧
      TravellingWaveODEBoundary h 1 r U V z ∧ TransformedTWBoundary U V ∧
      (∀ ξ ≠ 0, TransformedTWODE 1 1 h 1 (fun _ ↦ 1) U V ξ) ∧
      (∀ ξ, z ξ = thermalEnergy 1 U ξ) ∧
      PDEInitialBoundaryConditions (twAnsatz 1 U) (twAnsatz 1 V) ∧
      (∀ x ≥ 0, ∀ t, waveCoord 1 x t ≠ 0 →
        DimensionlessADRPFPDE 1 h 1 (fun _ ↦ 1) (twAnsatz 1 U) (twAnsatz 1 V) x t) ∧
      ExistsForwardTW 1 1 h 1 (fun _ ↦ 1) ∧ ExistsBackwardTW (-1) (-1) h 1 (fun _ ↦ 1) := by
  obtain ⟨h, hh, s₂, hs₂, hs₂_zero, hs₂_deriv, hpot_pos, hquad⟩ := exists_shooting_params
  have hh0 : 0 < h := hh.1; have hsq_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
  set r := Real.exp (z0 h - s₂)
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (sub_neg.mpr hs₂.1)⟩
  have hs₂_eq : s₂ = 1 / (1 * h) * (1 - r) := by
    dsimp [potDeriv] at hs₂_deriv; field_simp [hh0.ne']; linarith
  obtain ⟨z_neg, hz_neg_zero, hz_neg_mem, hz_neg_cont, hz_neg_deriv, hz_neg_tend⟩ :=
    exists_neg_branch hh0 hs₂ hpot_pos hquad
  let z : ℝ → ℝ := fun ξ ↦
    if ξ ≤ 0 then z_neg ξ else (1 / Real.sqrt h) * Real.exp (-Real.sqrt h * ξ)
  let U : ℝ → ℝ := fun ξ ↦
    if ξ ≤ 0 then Real.sqrt (2 * pot h (z_neg ξ)) else Real.exp (-Real.sqrt h * ξ)
  let V : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then Real.exp (z0 h - z_neg ξ) else 1
  have hz0 : z 0 = z0 h := by simp [z, hz_neg_zero]
  have hU0 : U 0 = 1 := by simp [U, hz_neg_zero, pot_at_z0 hh0]
  have hV0 : V 0 = 1 := by simp [V, hz_neg_zero]
  have hU_pos : ∀ ξ, 0 < U ξ := fun ξ ↦ by
    dsimp [U]; split_ifs with hξ
    · exact Real.sqrt_pos.mpr (mul_pos two_pos (hpot_pos (z_neg ξ) (hz_neg_mem ξ hξ)))
    · exact Real.exp_pos _
  have hV_pos : ∀ ξ, 0 < V ξ := fun ξ ↦ by dsimp [V]; split_ifs <;> positivity
  have hz_r : EqOn z (fun ξ ↦ (1 / Real.sqrt h) * Real.exp (-Real.sqrt h * ξ)) (Ici 0) :=
    fun ξ hξ ↦ (eq_or_lt_of_le (mem_Ici.mp hξ)).elim
      (fun h0 ↦ by subst h0; simp [z, hz_neg_zero, z0]) (fun hgt ↦ by simp [z, not_le.mpr hgt])
  have hU_r : EqOn U (fun ξ ↦ Real.exp (-Real.sqrt h * ξ)) (Ici 0) :=
    fun ξ hξ ↦ (eq_or_lt_of_le (mem_Ici.mp hξ)).elim
      (fun h0 ↦ by subst h0; simp [U, hz_neg_zero, pot_at_z0 hh0])
      (fun hgt ↦ by simp [U, not_le.mpr hgt])
  have hV_r : EqOn V (fun _ ↦ (1 : ℝ)) (Ici 0) :=
    fun ξ hξ ↦ (eq_or_lt_of_le (mem_Ici.mp hξ)).elim
      (fun h0 ↦ by subst h0; simp [V, hz_neg_zero]) (fun hgt ↦ by simp [V, not_le.mpr hgt])
  have hz_l : EqOn z z_neg (Iic 0) := fun ξ hξ ↦ by simp [z, mem_Iic.mp hξ]
  have hU_l : EqOn U (fun ξ ↦ Real.sqrt (2 * pot h (z_neg ξ))) (Iic 0) :=
    fun ξ hξ ↦ by simp [U, mem_Iic.mp hξ]
  have hV_l : EqOn V (fun ξ ↦ Real.exp (z0 h - z_neg ξ)) (Iic 0) :=
    fun ξ hξ ↦ by simp [V, mem_Iic.mp hξ]
  have hexp_d : ∀ η, HasDerivAt (fun x ↦ Real.exp (-Real.sqrt h * x))
      (-Real.sqrt h * Real.exp (-Real.sqrt h * η)) η := fun η ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -Real.sqrt h * x) (-Real.sqrt h) η := by
      simpa using (hasDerivAt_id η).const_mul (-Real.sqrt h)
    convert h1.exp using 1; ring
  have hz_hasDeriv : ∀ ξ, HasDerivAt z (-U ξ) ξ := fun ξ ↦ by
    have hright_d : ∀ η, HasDerivAt (fun x ↦ (1 / Real.sqrt h) * Real.exp (-Real.sqrt h * x))
        (-Real.exp (-Real.sqrt h * η)) η := fun η ↦ by
      convert (hexp_d η).const_mul (1 / Real.sqrt h) using 1; field_simp [hsq_pos.ne']
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · simpa [U, hlt.le] using ((hz_neg_deriv ξ hlt.le).congr hz_l (hz_l hlt.le)).hasDerivAt
        (Iic_mem_nhds hlt)
    · have hl : HasDerivWithinAt z (-1) (Iic 0) 0 := by
        simpa [hz_neg_zero, pot_at_z0 hh0] using (hz_neg_deriv 0 le_rfl).congr hz_l (hz_l le_rfl)
      simpa [hU0] using hasDerivAt_of_Iic_Ici hl
        (by simpa using ((hright_d 0).hasDerivWithinAt (s := Ici 0)).congr hz_r (hz_r le_rfl))
    · simpa [U, not_le.mpr hgt] using (((hright_d ξ).hasDerivWithinAt (s := Ici 0)).congr
        hz_r (hz_r hgt.le)).hasDerivAt (Ici_mem_nhds hgt)
  have hU_hasDeriv : ∀ ξ, HasDerivAt U (-h * z ξ + (1 - V ξ)) ξ := fun ξ ↦ by
    have hleft_d : ∀ η ≤ (0 : ℝ), HasDerivWithinAt (fun x ↦ Real.sqrt (2 * pot h (z_neg x)))
        (-potDeriv h (z_neg η)) (Iic 0) η := fun η hη ↦ by
      have h2pos := mul_pos two_pos (hpot_pos (z_neg η) (hz_neg_mem η hη))
      have hsqd : HasDerivWithinAt (fun x ↦ Real.sqrt (2 * pot h (z_neg x)))
          (1 / (2 * Real.sqrt (2 * pot h (z_neg η))) *
            (2 * (potDeriv h (z_neg η) * -Real.sqrt (2 * pot h (z_neg η))))) (Iic 0) η :=
        (hasDerivAt_sqrt_pos h2pos).comp_hasDerivWithinAt η
          (((hasDerivAt_pot h (z_neg η)).comp_hasDerivWithinAt η (hz_neg_deriv η hη)).const_mul 2)
      convert hsqd using 1; field_simp [(Real.sqrt_pos.mpr h2pos).ne']
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · convert ((hleft_d ξ hlt.le).congr hU_l (hU_l hlt.le)).hasDerivAt (Iic_mem_nhds hlt) using 1
      dsimp [potDeriv, z, V]; simp [hlt.le]; ring
    · have hl : HasDerivWithinAt U (-Real.sqrt h) (Iic 0) 0 := by
        convert (hleft_d 0 le_rfl).congr hU_l (hU_l le_rfl) using 1
        dsimp [potDeriv]; rw [hz_neg_zero, sub_self, Real.exp_zero]
        dsimp [z0]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hh0.le]; ring
      convert hasDerivAt_of_Iic_Ici hl
        (by simpa using ((hexp_d 0).hasDerivWithinAt (s := Ici 0)).congr hU_r (hU_r le_rfl)) using 1
      rw [hz0, hV0]; dsimp [z0]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hh0.le]; ring
    · convert (((hexp_d ξ).hasDerivWithinAt (s := Ici 0)).congr hU_r
        (hU_r hgt.le)).hasDerivAt (Ici_mem_nhds hgt) using 1
      dsimp [z, V]; simp [not_le.mpr hgt]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hh0.le]
  have hV_hasDeriv : ∀ ξ ≠ 0, HasDerivAt V (U ξ * V ξ * waveBurningIndicator ξ) ξ := fun ξ hξ ↦ by
    rcases lt_or_gt_of_ne hξ with hlt | hgt
    · convert ((hasDerivAt_const ξ (z0 h)).sub
        ((hz_neg_deriv ξ hlt.le).hasDerivAt (Iic_mem_nhds hlt))).exp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iic_mem_nhds hlt) fun η hη ↦ hV_l hη) using 1
      rw [waveBurningIndicator_of_nonpos hlt.le]; dsimp [U, V]; simp [hlt.le]; ring
    · convert (hasDerivAt_const ξ (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ici_mem_nhds hgt) fun η hη ↦ hV_r hη) using 1
      rw [waveBurningIndicator_of_pos hgt]; ring
  have hsol : IsSplitTWODESolution 1 1 h 1 (fun _ ↦ 1) U V z := (isSplitTWODESolution_iff ..).mpr
    ⟨continuous_iff_continuousAt.mpr fun ξ ↦ (hU_hasDeriv ξ).continuousAt,
      continuous_iff_continuousAt.mpr fun ξ ↦ by
        rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
        · exact (hV_hasDeriv ξ hlt.ne).continuousAt
        · rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
          exact ((Real.continuous_exp.continuousAt.comp_continuousWithinAt
            (continuousWithinAt_const.sub (hz_neg_cont 0 le_rfl))).congr hV_l (hV_l le_rfl)).union
            (continuousWithinAt_const.congr hV_r (hV_r le_rfl))
        · exact (hV_hasDeriv ξ hgt.ne').continuousAt,
      continuous_iff_continuousAt.mpr fun ξ ↦ (hz_hasDeriv ξ).continuousAt,
      fun ξ ↦ (hU_hasDeriv ξ).differentiableAt, fun ξ ↦ (hz_hasDeriv ξ).differentiableAt,
      fun ξ hξ ↦ (hV_hasDeriv ξ hξ).differentiableAt,
      fun ξ ↦ by rw [(hU_hasDeriv ξ).deriv]; ring,
      fun ξ hξ ↦ by rw [(hV_hasDeriv ξ hξ).deriv]; ring,
      fun ξ ↦ by rw [(hz_hasDeriv ξ).deriv]; ring⟩
  have hexp_top : Tendsto (fun ξ ↦ Real.exp (-Real.sqrt h * ξ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hsq_pos))
  have hU_top : Tendsto U atTop (𝓝 0) :=
    hexp_top.congr' ((eventually_gt_atTop 0).mono fun ξ hξ ↦ (hU_r hξ.le).symm)
  have hV_top : Tendsto V atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun ξ hξ ↦ (hV_r hξ.le).symm)
  have hz_top : Tendsto z atTop (𝓝 0) :=
    (by simpa using hexp_top.const_mul (1 / Real.sqrt h) :
      Tendsto (fun ξ ↦ (1 / Real.sqrt h) * Real.exp (-Real.sqrt h * ξ)) atTop (𝓝 0)).congr'
      ((eventually_gt_atTop 0).mono fun ξ hξ ↦ (hz_r hξ.le).symm)
  have hz_bot : Tendsto z atBot (𝓝 s₂) :=
    hz_neg_tend.congr' ((eventually_le_atBot 0).mono fun ξ hξ ↦ (hz_l hξ).symm)
  have hU_bot : Tendsto U atBot (𝓝 0) := by
    have h1 : Tendsto (fun ξ ↦ Real.sqrt (2 * pot h (z_neg ξ))) atBot
        (𝓝 (Real.sqrt (2 * pot h s₂))) :=
      ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_pot h))).tendsto s₂).comp
        hz_neg_tend
    rw [hs₂_zero, mul_zero, Real.sqrt_zero] at h1
    exact h1.congr' ((eventually_le_atBot 0).mono fun ξ hξ ↦ (hU_l hξ).symm)
  have hV_bot : Tendsto V atBot (𝓝 r) :=
    (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).tendsto s₂).comp
      hz_neg_tend).congr' ((eventually_le_atBot 0).mono fun ξ hξ ↦ (hV_l hξ).symm)
  have hdU_eq : deriv U = fun ξ ↦ -h * z ξ + (1 - V ξ) := funext fun ξ ↦ (hU_hasDeriv ξ).deriv
  have hahead : ∀ ξ > 0, U ξ < 1 ∧ V ξ = 1 := fun ξ hξ ↦
    ⟨by simp only [U, not_le.mpr hξ, ↓reduceIte, Real.exp_lt_one_iff]; nlinarith,
      by simp [V, not_le.mpr hξ]⟩
  have hgt_near_zero : ∀ ε > 0, ∃ ξ ∈ Ioo (-ε) 0, 1 < U ξ := fun ε hε ↦ by
    have hd0_pos : 0 < -(-h * z 0 + (1 - V 0)) := by
      rw [hz0, hV0]; dsimp [z0]
      have : h * (1 / Real.sqrt h) = Real.sqrt h := by
        field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hh0.le]
      linarith
    obtain ⟨ξ, hξ_Ioo, hξ_lt⟩ := exists_left_lt_of_hasDerivAt_pos (hU_hasDeriv 0).neg hd0_pos hε
    simp only [Pi.neg_apply] at hξ_lt; exact ⟨ξ, by simpa using hξ_Ioo, by linarith [hU0]⟩
  have hset_ne : {ξ : ℝ | 1 < U ξ}.Nonempty :=
    ⟨(hgt_near_zero 1 zero_lt_one).choose, (hgt_near_zero 1 zero_lt_one).choose_spec.2⟩
  have hset_ub : ∀ ξ ∈ {ξ : ℝ | 1 < U ξ}, ξ ≤ 0 := fun ξ hξ ↦ by
    by_contra hgt; push Not at hgt; exact not_lt_of_gt (hahead ξ hgt).1 hξ
  have hsSup_zero : sSup {ξ : ℝ | 1 < U ξ} = 0 := by
    refine le_antisymm (csSup_le hset_ne hset_ub) ?_; by_contra hlt; push Not at hlt
    obtain ⟨ξ, hξ_Ioo, hξ_gt⟩ := hgt_near_zero (-sSup {ξ : ℝ | 1 < U ξ}) (neg_pos.mpr hlt)
    linarith [le_csSup ⟨0, hset_ub⟩ hξ_gt, hξ_Ioo.1]
  have hode_bc : TravellingWaveODEBoundary h 1 r U V z := (travellingWaveODEBoundary_iff ..).mpr
    ⟨hr, hU_top, hV_top, hz_top, hU_bot, hV_bot, by rwa [← hs₂_eq],
      hset_ne, hsSup_zero, hU0, hahead⟩
  have htw_bc : TransformedTWBoundary U V := (transformedTWBoundary_iff ..).mpr
    ⟨hU_top, hU_bot,
      (by rw [hdU_eq]
          simpa using (hz_top.const_mul (-h)).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hV_top)),
      (by rw [hdU_eq, ← show -h * s₂ + (1 - r) = 0 by dsimp [potDeriv] at hs₂_deriv; linarith]
          exact (hz_bot.const_mul (-h)).add (tendsto_const_nhds.sub hV_bot)), hahead, hU0⟩
  have hfwd : ExistsForwardTW 1 1 h 1 (fun _ ↦ 1) :=
    (existsForwardTW_def ..).mpr ⟨zero_lt_one, r, U, V, z, hsol, hode_bc⟩
  exact ⟨h, hh, r, hr, U, V, z, hU_pos, hV_pos, hsol, hode_bc, htw_bc,
    fun ξ hξ ↦ (transformedTWODE_of_travellingWaveODESystem_of_ne 1 1 h 1 one_ne_zero
      (fun _ ↦ 1) U V z hξ hsol).1,
    fun ξ ↦ by
      rw [thermalEnergy_def, inv_one, one_mul, MeasureTheory.integral_Ici_eq_integral_Ioi]
      have hneg_top : Tendsto (-z) atTop (𝓝 0) := by
        change Tendsto (fun η ↦ -z η) atTop (𝓝 0); rw [← neg_zero]; exact hz_top.neg
      have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (g := -z) (g' := U)
        (a := ξ) (l := 0) (fun η _ ↦ by simpa using (hz_hasDeriv η).neg)
        (fun η _ ↦ (hU_pos η).le) hneg_top
      simp only [Pi.neg_apply] at hint; linarith,
    transformedTWBoundary_implies_PDEInitialBoundaryConditions 1
      (fun ξ ↦ (hU_hasDeriv ξ).differentiableAt) htw_bc,
    fun x hx t hξ ↦ dimensionlessADRPFPDE_of_isSplitTWODESolution zero_lt_one one_ne_zero hsol
      (fun ξ hξ' ↦ (hahead ξ hξ').1) hU0 hx hξ,
    hfwd, (existsBackwardTW_def ..).mpr ⟨by norm_num, by simpa using hfwd⟩⟩

/-! ### Part 4: Multi-Dimensional Dimensional and Dimensionless ADR-PF PDE Witness -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma hasFDerivAt_coord0 (x : E2) :
    HasFDerivAt (fun y : E2 ↦ y 0)
      (InnerProductSpace.toDual ℝ E2 (EuclideanSpace.single 0 1)) x := by
  rw [show (fun y : E2 ↦ y 0) = fun y ↦ InnerProductSpace.toDual ℝ E2 (EuclideanSpace.single 0 1) y
    from funext fun y ↦ by rw [InnerProductSpace.toDual_apply_apply,
      ← EuclideanSpace.basisFun_apply (Fin 2) ℝ (0 : Fin 2), EuclideanSpace.basisFun_inner]]
  exact (InnerProductSpace.toDual ℝ E2 _).hasFDerivAt
private lemma single0_apply_zero : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
  have hortho := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  rw [← EuclideanSpace.basisFun_apply (Fin 2) ℝ 0, ← EuclideanSpace.basisFun_inner, hortho 0 0]
  simp
private lemma hasGradientAt_cos_coord0 (c : ℝ) (x : E2) :
    HasGradientAt (fun y : E2 ↦ c * Real.cos (y 0))
      ((-c * Real.sin (x 0)) • EuclideanSpace.single 0 1) x := by
  have hcos : HasFDerivAt (fun y : E2 ↦ c * Real.cos (y 0))
      (c • (-Real.sin (x 0) • InnerProductSpace.toDual ℝ E2 (EuclideanSpace.single 0 1))) x := by
    simpa only [Function.comp_def] using
      ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord0 x)).const_mul c
  rw [hasGradientAt_iff_hasFDerivAt]; convert hcos using 1; ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]; ring
private lemma divergence_sin_coord0 (c : ℝ) (x : E2) :
    divergence (fun y : E2 ↦ ((-c * Real.sin (y 0)) • EuclideanSpace.single 0 1)) x =
      -c * Real.cos (x 0) := by
  let e₀ : E2 := EuclideanSpace.single 0 1
  have hsc : HasFDerivAt (fun y : E2 ↦ -c * Real.sin (y 0))
      ((-c * Real.cos (x 0)) • InnerProductSpace.toDual ℝ E2 e₀) x := by
    simpa only [Function.comp_def, smul_smul] using
      ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord0 x)).const_mul (-c)
  rw [divergence_def, (hsc.smul_const e₀).fderiv]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have he0_eq : e₀ = EuclideanSpace.basisFun (Fin 2) ℝ 0 :=
    (EuclideanSpace.basisFun_apply (Fin 2) ℝ 0).symm
  have hortho := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have h01 : e₀ 1 = 0 := by rw [he0_eq, ← EuclideanSpace.basisFun_inner, hortho 1 0]; simp
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smulRight_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, PiLp.smul_apply, he0_eq, hortho, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide]
  rw [← he0_eq, single0_apply_zero, h01]; ring

/-- Unconditional, non-degenerate multi-dimensional witness on $\mathbb{R}^2$ simultaneously
satisfying both the dimensional (Equation (1)) and dimensionless (Equation (7)) multi-dimensional
ADR-PF PDEs for all $x \in \mathbb{R}^2$ and $t \ge 0$, with strictly positive temperature and
biomass and non-vanishing spatial gradient and diffusive divergence. -/
theorem exists_nondegenerate_dimensional_and_dimensionless_ADR_ND :
    ∃ u v T Y : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      (∀ x t, 0 ≤ t → 0 < T x t ∧ 0 < Y x t ∧
        DimensionalADREquationND 1 1 (0 : EuclideanSpace ℝ (Fin 2)) 1 300 1 (fun _ ↦ 1)
          (psi2Linear 1 1 400 300 T) T Y x t ∧
        DimensionlessADRPFPDE_ND (0 : EuclideanSpace ℝ (Fin 2)) 1 100 (fun _ ↦ 1) u v x t) ∧
      gradient (fun y ↦ u y 0) (EuclideanSpace.single (0 : Fin 2) 1) ≠ 0 ∧
      divergence (fun y ↦ (1 : ℝ) • gradient (fun z ↦ u z 0) y) 0 ≠ 0 := by
  let e₀ : E2 := EuclideanSpace.single 0 1
  let u : E2 → ℝ → ℝ := fun x t ↦ (1 / 2 : ℝ) * Real.cos (x 0) * Real.exp (-2 * t)
  let v : E2 → ℝ → ℝ := fun _ _ ↦ 1; let T : E2 → ℝ → ℝ := fun x t ↦ 300 + 100 * u x t
  let Y : E2 → ℝ → ℝ := fun _ _ ↦ 1
  have hu_eq : ∀ t, (fun y : E2 ↦ u y t) = fun y ↦ ((1 / 2) * Real.exp (-2 * t)) * Real.cos (y 0) :=
    fun t ↦ funext fun y ↦ by dsimp [u]; ring
  have hgrad : ∀ x t, gradient (fun y ↦ u y t) x =
      (-((1 / 2 : ℝ) * Real.exp (-2 * t)) * Real.sin (x 0)) • e₀ := fun x t ↦ by
    rw [hu_eq t]; exact (hasGradientAt_cos_coord0 ((1 / 2 : ℝ) * Real.exp (-2 * t)) x).gradient
  have hdiv : ∀ x t, divergence (fun y ↦ (1 : ℝ) • gradient (fun z ↦ u z t) y) x = -u x t :=
    fun x t ↦ by
      rw [show (fun y : E2 ↦ (1 : ℝ) • gradient (fun z ↦ u z t) y) =
        fun y : E2 ↦ (-((1 / 2 : ℝ) * Real.exp (-2 * t)) * Real.sin (y 0)) • e₀ from
        funext fun y ↦ by rw [one_smul, hgrad y t], divergence_sin_coord0]; dsimp [u]; ring
  have hu_t : ∀ x t, HasDerivAt (fun s ↦ u x s) (-2 * u x t) t := fun x t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    convert h1.exp.const_mul ((1 / 2 : ℝ) * Real.cos (x 0)) using 1; dsimp [u]; ring
  have hpde_nd : ∀ x t, 0 ≤ t → DimensionlessADRPFPDE_ND (0 : E2) 1 100 (fun _ ↦ 1) u v x t :=
    fun x t _ ↦ by
      have hind : (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
        refine Set.indicator_of_notMem ?_ _; rw [mem_dimensionlessIgnitedSet_iff]
        rintro ⟨τ, ⟨hτ0, _⟩, hu1⟩; dsimp [u] at hu1
        have := Real.cos_le_one (x 0); have := Real.exp_le_one_iff.mpr (show -2 * τ ≤ 0 by linarith)
        have := Real.exp_pos (-2 * τ); nlinarith
      rw [dimensionlessADRPFPDE_ND_iff, (hu_t x t).deriv, inner_zero_left, hdiv x t, hind]
      exact ⟨by ring, by rw [show deriv (fun s : ℝ ↦ v x s) t = 0 from deriv_const t (1 : ℝ)]; ring⟩
  have hpde_dim : ∀ x t, 0 ≤ t → DimensionalADREquationND 1 1 (0 : E2) 1 300 1 (fun _ ↦ 1)
      (psi2Linear 1 1 400 300 T) T Y x t := fun x t ht ↦ by
    have htref : refTime 1 1 1 1 = 1 := by rw [refTime_def]; norm_num
    have hLref : refLength 1 1 1 1 1 = 1 := by rw [refLength_def]; norm_num
    have hK : scaledDiffusivity 1 300 400 (fun _ ↦ 1) = fun _ ↦ 1 :=
      funext fun y ↦ by rw [scaledDiffusivity_def]; norm_num
    have hdiff_flux : DifferentiableAt ℝ (fun z ↦ scaledDiffusivity 1 300 400 (fun _ ↦ 1)
        (u z (t / refTime 1 1 1 1)) • gradient (fun ξ ↦ u ξ (t / refTime 1 1 1 1)) z)
        ((refLength 1 1 1 1 1)⁻¹ • x) := by
      rw [show (fun z : E2 ↦ scaledDiffusivity 1 300 400 (fun _ ↦ 1) (u z (t / refTime 1 1 1 1)) •
          gradient (fun ξ ↦ u ξ (t / refTime 1 1 1 1)) z) =
          fun z : E2 ↦ (-((1 / 2 : ℝ) * Real.exp (-2 * (t / refTime 1 1 1 1))) *
            Real.sin (z 0)) • e₀ from funext fun z ↦ by rw [hK, one_smul, hgrad z]]
      exact (((hasFDerivAt_coord0 _).differentiableAt.sin).const_mul _).smul_const e₀
    have hiff := dimensionalADREquationND_iff_dimensionlessADRPFPDE_ND (ρ₀ := 1) (C := 1) (k := 1)
      (h := 1) (Tinf := 300) (Tbar := 400) (A := 1) (Λ := 1) (H := 1) (0 : E2) zero_lt_one
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num) (fun _ ↦ 1) u v x t
      (hu_t _ _).differentiableAt
      (fun y ↦ by rw [hu_eq]; exact (hasGradientAt_cos_coord0 _ y).differentiableAt)
      hdiff_flux (differentiableAt_const (1 : ℝ))
    have hTeq : (fun y s ↦ (300 : ℝ) + (400 - 300) * u ((refLength 1 1 1 1 1)⁻¹ • y)
        (s / refTime 1 1 1 1)) = T := by ext y s; dsimp [T]; rw [htref, hLref]; norm_num
    have hh_eq : scaledConvection 1 1 1 1 1 = 1 := by rw [scaledConvection_def]; norm_num
    have hγ_eq : scaledGamma 1 400 300 1 = 100 := by rw [scaledGamma_def]; norm_num
    dsimp only at hiff
    rw [hTeq, show (fun y s ↦ v ((refLength 1 1 1 1 1)⁻¹ • y) (s / refTime 1 1 1 1)) = Y from rfl,
      scaledWind_def, smul_zero, hh_eq, hγ_eq, hK, hLref, htref, inv_one, one_smul,
      div_one] at hiff
    exact hiff.mpr (hpde_nd x t ht)
  refine ⟨u, v, T, Y, fun x t ht ↦ ⟨?_, zero_lt_one, hpde_dim x t ht, hpde_nd x t ht⟩, ?_, ?_⟩
  · dsimp [T, u]; have := Real.neg_one_le_cos (x 0)
    have := Real.exp_le_one_iff.mpr (show -2 * t ≤ 0 by linarith)
    have := Real.exp_pos (-2 * t); nlinarith
  · rw [hgrad e₀ 0]; intro hzero; have h0 := congrArg (fun w : E2 ↦ w 0) hzero
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, single0_apply_zero, mul_zero, Real.exp_zero,
      mul_one, mul_one] at h0
    linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])]
  · rw [hdiv 0 0]; dsimp [u]; rw [Real.cos_zero, mul_zero, Real.exp_zero]; norm_num

end Papers.arxiv_2401_17468
