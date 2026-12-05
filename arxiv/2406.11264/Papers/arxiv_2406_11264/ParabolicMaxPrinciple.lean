module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.SystemsDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential-Weighted Robin-Dirichlet Parabolic Maximum Principle and Proposition 3.3

Establishes the exponential-weighted `L^∞` parabolic maximum principle for
`IsRobinDirichletTargetSol`, its unweighted ISS corollary, and Proposition 3.3
(`proposition_3_3_target_iss`) for the plant target system `(8)`.

## Main declarations

* `continuousOn_volterraFwd01`, `continuousOn_targetPsi`: continuity on closed domains.
* `robinDirichletTarget_exp_weighted_abs_le`, `robinDirichletTarget_exp_weighted_linf_le`:
  pointwise and `linfNorm01` exponential-weighted parabolic maximum principle.
* `linfNormTime_exp_mul_le`, `linfNormSpacetime_exp_mul_le`: weighted `L^∞` horizon bounds.
* `robinDirichletTarget_iss_le`: unweighted `L^∞` ISS corollary for `IsRobinDirichletTargetSol`.
* `targetISSConst`, `proposition_3_3_target_iss`: Proposition 3.3 for `IsPlantTargetSol`.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3.2.1
  Proposition `ISS-target` and §3.2.3).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Elementary Calculus Lemmas at Boundary and Interior Maxima -/

private theorem derivWithin_nonpos_of_isMaxOn_Icc {g : ℝ → ℝ}
    (hg_max : IsMaxOn g (Icc (0 : ℝ) 1) 0)
    (hg_diff : DifferentiableWithinAt ℝ g (Ici (0 : ℝ)) 0) :
    derivWithin g (Ici (0 : ℝ)) 0 ≤ 0 := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ) \ {0}] 0 :=
    mem_of_superset (inter_mem_nhdsWithin (Ici 0 \ {0}) (Iio_mem_nhds zero_lt_one))
      fun _ hx ↦ ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hx.1.2), hx.2⟩
  have hle : ∀ᶠ x in 𝓝[Ici (0 : ℝ) \ {0}] 0, slope g 0 x ≤ 0 := by
    filter_upwards [hmem] with x hx
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hg_max (Ioo_subset_Icc_self hx))) hx.1.le
  have hnb : (𝓝[Ici (0 : ℝ) \ {0}] (0 : ℝ)).NeBot :=
    (nhdsGT_neBot (0 : ℝ)).mono (nhdsWithin_mono 0 fun _ hx ↦ ⟨hx.le, hx.ne'⟩)
  exact le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hg_diff.hasDerivWithinAt) hle

private theorem deriv_nonneg_of_isMaxOn_Iic {h : ℝ → ℝ} {s t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ s) (hh_max : IsMaxOn h (Icc (0 : ℝ) s) t)
    (hh_diff : DifferentiableAt ℝ h t) : 0 ≤ deriv h t := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hh_diff.hasDerivAt).mono_left
    (nhdsLT_le_nhdsNE (a := t))
  have hmem : Ioo (0 : ℝ) t ∈ 𝓝[<] t :=
    mem_of_superset (inter_mem_nhdsWithin (Iio t) (Ioi_mem_nhds ht_pos)) fun _ hτ ↦ ⟨hτ.2, hτ.1⟩
  have hge : ∀ᶠ τ in 𝓝[<] t, 0 ≤ slope h t τ := by
    filter_upwards [hmem] with τ hτ
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.2 (hh_max ⟨hτ.1.le, hτ.2.le.trans ht_le⟩)) (sub_neg.2 hτ.2).le
  exact ge_of_tendsto hslope hge

private theorem second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hg_max : IsMaxOn g (Icc (0 : ℝ) 1) x)
    (hg_diff : ∀ y ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g y)
    (hd2 : DifferentiableAt ℝ (deriv g) x) : deriv (deriv g) x ≤ 0 := by
  by_contra! hpos
  have hderiv0 : deriv g x = 0 := (hg_max.isLocalMax (Icc_mem_nhds hx.1 hx.2)).deriv_eq_zero
  have hev : ∀ᶠ y in 𝓝[≠] x, 0 < slope (deriv g) x y :=
    (hasDerivAt_iff_tendsto_slope.1 hd2.hasDerivAt).eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set δ : ℝ := min r ((1 - x) / 2)
  have hδ_pos : 0 < δ := lt_min hr_pos (by linarith [hx.2])
  have hxδ_lt : x + δ < 1 := by linarith [min_le_right r ((1 - x) / 2), hx.2]
  have hderiv_pos : ∀ y ∈ Ioo x (x + δ), 0 < deriv g y := fun y hy ↦ by
    have hdist : dist y x < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)]
      exact (sub_lt_iff_lt_add'.2 hy.2).trans_le (min_le_left _ _)
    have hsl := hr hdist hy.1.ne'
    rw [slope_def_field, hderiv0, sub_zero] at hsl
    exact (div_pos_iff_of_pos_right (sub_pos.2 hy.1)).1 hsl
  have hy₀_gt : x < x + δ / 2 := by linarith
  have hsub : Icc x (x + δ / 2) ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦
    ⟨hx.1.trans_le hy.1, hy.2.trans_lt (by linarith)⟩
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hy₀_gt
    (fun y hy ↦ (hg_diff y (hsub hy)).continuousAt.continuousWithinAt)
    fun y hy ↦ (hg_diff y (hsub (Ioo_subset_Icc_self hy))).hasDerivAt
  have hdiv : 0 < (g (x + δ / 2) - g x) / (x + δ / 2 - x) :=
    hslope_eq ▸ hderiv_pos c ⟨hc.1, hc.2.trans (by linarith)⟩
  have hlt : g x < g (x + δ / 2) := by
    linarith [(div_pos_iff_of_pos_right (sub_pos.2 hy₀_gt)).1 hdiv]
  exact hlt.not_ge (hg_max (Ioo_subset_Icc_self (hsub ⟨hy₀_gt.le, le_rfl⟩)))

/-! ### 2. Continuity of Volterra Integrals and Target Forcing -/

private theorem continuousOn_volterraKernel_integral {T : ℝ} {K g : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) (hg : ContinuousOn g (qtClosed T)) :
    ContinuousOn (fun pt : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..pt.1, K (pt.1, z) * g (z, pt.2))
      (qtClosed T) := by
  by_cases hT0 : T < 0
  · have hemp : qtClosed T = ∅ := by ext p; simp [mem_qtClosed_iff, hT0]
    simp [hemp]
  rw [Metric.continuousOn_iff]
  intro ⟨x, t⟩ hpt ε hε
  obtain ⟨hx, ht⟩ := mem_qtClosed_iff.1 hpt
  dsimp only at hx ht
  obtain ⟨pK, _, hpK⟩ := isCompact_kernelTriangle.exists_isMaxOn kernelTriangle_nonempty hK.abs
  obtain ⟨pg, _, hpg⟩ := (isCompact_qtClosed T).exists_isMaxOn
    ⟨(0, 0), mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, not_lt.1 hT0⟩⟩⟩ hg.abs
  set BK : ℝ := |K pK| + 1; set BG : ℝ := |g pg| + 1
  have ⟨hBK_pos, hBG_pos⟩ : 0 < BK ∧ 0 < BG := ⟨by positivity, by positivity⟩
  have hK_bd : ∀ p ∈ kernelTriangle, |K p| ≤ BK := fun p hp ↦ (hpK hp).trans (by linarith)
  have hg_bd : ∀ p ∈ qtClosed T, |g p| ≤ BG := fun p hp ↦ (hpg hp).trans (by linarith)
  obtain ⟨δK, hδK_pos, hδK⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_kernelTriangle.uniformContinuousOn_of_continuous hK) (ε / (3 * BG)) (by positivity)
  obtain ⟨δG, hδG_pos, hδG⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_qtClosed T).uniformContinuousOn_of_continuous hg) (ε / (3 * BK)) (by positivity)
  set δ : ℝ := min (min δK δG) (ε / (3 * (BK * BG)))
  refine ⟨δ, lt_min (lt_min hδK_pos hδG_pos) (by positivity), fun ⟨x', t'⟩ hpt' hdist ↦ ?_⟩
  obtain ⟨hx', ht'⟩ := mem_qtClosed_iff.1 hpt'; dsimp only at hx' ht'
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hint_fn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun z ↦ K (u, z) * g (z, s)) volume 0 u := fun u hu s hs ↦
    ContinuousOn.intervalIntegrable_of_Icc hu.1
      ((hK.comp (continuousOn_const.prodMk continuousOn_id) fun z (hz : z ∈ Icc 0 u) ↦
        mem_kernelTriangle_iff.2 ⟨hz.1, hz.2, hu.2⟩).mul
        (hg.comp (continuousOn_id.prodMk continuousOn_const) fun z (hz : z ∈ Icc 0 u) ↦
          mem_qtClosed_iff.2 ⟨⟨hz.1, hz.2.trans hu.2⟩, hs⟩))
  have hint1 := hint_fn x' hx' t' ht'; have hint0 := hint_fn x hx t ht
  set m : ℝ := min x x'; have hm_nn : 0 ≤ m := le_min hx.1 hx'.1
  have hmx : m ≤ x := min_le_left x x'; have hmx' : m ≤ x' := min_le_right x x'
  have hdiff_m : |∫ z in (0 : ℝ)..m, (K (x', z) * g (z, t') - K (x, z) * g (z, t))| ≤
      2 * ε / 3 := by
    have hbd : ∀ z ∈ Set.uIoc (0 : ℝ) m, ‖K (x', z) * g (z, t') - K (x, z) * g (z, t)‖ ≤
        ε / (3 * BG) * BG + BK * (ε / (3 * BK)) := fun z hz ↦ by
      rw [Set.uIoc_of_le hm_nn] at hz
      have hzK' := (mem_kernelTriangle_iff (p := (x', z))).2 ⟨hz.1.le, hz.2.trans hmx', hx'.2⟩
      have hzK := (mem_kernelTriangle_iff (p := (x, z))).2 ⟨hz.1.le, hz.2.trans hmx, hx.2⟩
      have hzg' := (mem_qtClosed_iff (p := (z, t'))).2 ⟨⟨hz.1.le, hz.2.trans (hmx.trans hx.2)⟩, ht'⟩
      have hzg := (mem_qtClosed_iff (p := (z, t))).2 ⟨⟨hz.1.le, hz.2.trans (hmx.trans hx.2)⟩, ht⟩
      have hdK : dist (x', z) (x, z) < δK := by
        simpa [Prod.dist_eq] using hdist.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hdG : dist (z, t') (z, t) < δG := by
        simpa [Prod.dist_eq] using hdist.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      rw [Real.norm_eq_abs]
      calc |K (x', z) * g (z, t') - K (x, z) * g (z, t)|
          = |(K (x', z) - K (x, z)) * g (z, t') + K (x, z) * (g (z, t') - g (z, t))| := by ring_nf
        _ ≤ |K (x', z) - K (x, z)| * |g (z, t')| + |K (x, z)| * |g (z, t') - g (z, t)| := by
            simpa [abs_mul] using abs_add_le ((K (x', z) - K (x, z)) * g (z, t'))
              (K (x, z) * (g (z, t') - g (z, t)))
        _ ≤ ε / (3 * BG) * BG + BK * (ε / (3 * BK)) := add_le_add
            (mul_le_mul (hδK _ hzK' _ hzK hdK).le (hg_bd _ hzg') (abs_nonneg _) (by positivity))
            (mul_le_mul (hK_bd _ hzK) (hδG _ hzg' _ hzg hdG).le (abs_nonneg _) hBK_pos.le)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm_nn] at hle
    have hcalc : ε / (3 * BG) * BG + BK * (ε / (3 * BK)) = 2 * ε / 3 := by field_simp; ring
    exact (hcalc ▸ hle).trans (mul_le_of_le_one_right (by positivity) (hmx.trans hx.2))
  have htail : ∀ {a b s : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b → s ∈ Icc (0 : ℝ) T →
      b - a < ε / (3 * (BK * BG)) → |∫ z in a..b, K (b, z) * g (z, s)| < ε / 3 := by
    intro a b s ha hb hab hs hsub
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := BK * BG)
      fun z hz ↦ by
        rw [Set.uIoc_of_le hab] at hz; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK_bd (b, z) (mem_kernelTriangle_iff.2 ⟨ha.1.trans hz.1.le, hz.2, hb.2⟩))
          (hg_bd (z, s) (mem_qtClosed_iff.2 ⟨⟨ha.1.trans hz.1.le, hz.2.trans hb.2⟩, hs⟩))
          (abs_nonneg _) hBK_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at hle
    calc |∫ z in a..b, K (b, z) * g (z, s)| ≤ BK * BG * (b - a) := hle
      _ < BK * BG * (ε / (3 * (BK * BG))) := mul_lt_mul_of_pos_left hsub (by positivity)
      _ = ε / 3 := by field_simp
  have htail_bd : |(∫ z in m..x', K (x', z) * g (z, t')) - ∫ z in m..x, K (x, z) * g (z, t)| <
      ε / 3 := by
    rcases le_total x x' with hxx' | hx'x
    · rw [show m = x from min_eq_left hxx', intervalIntegral.integral_same, sub_zero]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxx')] at hdist
      exact htail hx hx' hxx' ht' (hdist.1.trans_le (min_le_right _ _))
    · rw [show m = x' from min_eq_right hx'x, intervalIntegral.integral_same, zero_sub, abs_neg]
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx'x)] at hdist
      exact htail hx' hx hx'x ht (hdist.1.trans_le (min_le_right _ _))
  have hm1 := hint1.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨hm_nn, hmx'⟩)))
  have hm0 := hint0.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨hm_nn, hmx⟩)))
  rw [Real.dist_eq, ← intervalIntegral.integral_add_adjacent_intervals hm1
    (hint1.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.2 (Or.inl ⟨hm_nn, hmx'⟩)))),
    ← intervalIntegral.integral_add_adjacent_intervals hm0
    (hint0.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.2 (Or.inl ⟨hm_nn, hmx⟩))))]
  calc |(∫ z in (0 : ℝ)..m, K (x', z) * g (z, t')) + (∫ z in m..x', K (x', z) * g (z, t')) -
        ((∫ z in (0 : ℝ)..m, K (x, z) * g (z, t)) + ∫ z in m..x, K (x, z) * g (z, t))|
      = |((∫ z in (0 : ℝ)..m, K (x', z) * g (z, t')) - ∫ z in (0 : ℝ)..m, K (x, z) * g (z, t)) +
          ((∫ z in m..x', K (x', z) * g (z, t')) - ∫ z in m..x, K (x, z) * g (z, t))| := by ring_nf
    _ ≤ |∫ z in (0 : ℝ)..m, (K (x', z) * g (z, t') - K (x, z) * g (z, t))| +
          |(∫ z in m..x', K (x', z) * g (z, t')) - ∫ z in m..x, K (x, z) * g (z, t)| := by
        rw [← intervalIntegral.integral_sub hm1 hm0]; exact abs_add_le _ _
    _ < 2 * ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hdiff_m htail_bd
    _ = ε := by ring

/-- Continuity of the forward Volterra transform `volterraFwd01 k u₀` on `[0, 1]`. -/
theorem continuousOn_volterraFwd01 {k : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hk : ContinuousOn k kernelTriangle) (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1)) :
    ContinuousOn (volterraFwd01 k u₀) (Icc (0 : ℝ) 1) := by
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ u₀ p.1) (qtClosed 0) :=
    hu₀.comp continuousOn_fst fun p hp ↦ (mem_qtClosed_iff.1 hp).1
  have hint : ContinuousOn (fun x : ℝ ↦ ∫ z in (0 : ℝ)..x, k (x, z) * u₀ z) (Icc (0 : ℝ) 1) :=
    (continuousOn_volterraKernel_integral hk hg).comp
      (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨le_rfl, le_rfl⟩⟩
  exact (hu₀.sub hint).congr fun x _ ↦ volterraFwd01_apply k u₀ x

/-- Continuity of the plant target forcing `targetPsi k f d₀` on `\overline{Q}_T`. -/
theorem continuousOn_targetPsi {T : ℝ} {k f : ℝ × ℝ → ℝ} {d₀ : ℝ → ℝ}
    (hk : ContinuousOn k kernelTriangle) (hf : ContinuousOn f (qtClosed T))
    (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T)) :
    ContinuousOn (targetPsi k f d₀) (qtClosed T) := by
  have hint := continuousOn_volterraKernel_integral hk hf
  have hk0 : ContinuousOn (fun pt : ℝ × ℝ ↦ k (pt.1, 0)) (qtClosed T) :=
    hk.comp (continuousOn_fst.prodMk continuousOn_const) fun pt hpt ↦
      mem_kernelTriangle_iff.2 ⟨le_rfl, (mem_qtClosed_iff.1 hpt).1.1, (mem_qtClosed_iff.1 hpt).1.2⟩
  have hd0' : ContinuousOn (fun pt : ℝ × ℝ ↦ d₀ pt.2) (qtClosed T) :=
    hd₀.comp continuousOn_snd fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).2
  exact ((hf.sub hint).add (hk0.mul hd0')).congr fun pt _ ↦ targetPsi_def k f d₀ pt

/-! ### 3. Exponential-Weighted Robin-Dirichlet Parabolic Maximum Principle -/

private theorem robinDirichletTarget_exp_weighted_upper_le {cCoeff d₀ d₁ w₀ : ℝ → ℝ}
    {psi w : ℝ × ℝ → ℝ} {b cLower σ T : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hσ_lt : σ < cLower)
    (hc : ∀ t ∈ Ioo (0 : ℝ) T, cLower ≤ cCoeff t)
    (hpsi : ContinuousOn psi (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1))
    (hw : IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      w (x, T) ≤ Real.exp (-σ * T) *
        max (linfNorm01 w₀)
          (max ((1 / b) * linfNormTime T (fun t ↦ Real.exp (σ * t) * d₀ t))
            (max (linfNormTime T (fun t ↦ Real.exp (σ * t) * d₁ t))
              ((1 / (cLower - σ)) *
                linfNormSpacetime T (fun pt ↦ Real.exp (σ * pt.2) * psi pt)))) := by
  set M : ℝ :=
    max (linfNorm01 w₀)
      (max ((1 / b) * linfNormTime T (fun t ↦ Real.exp (σ * t) * d₀ t))
        (max (linfNormTime T (fun t ↦ Real.exp (σ * t) * d₁ t))
          ((1 / (cLower - σ)) *
            linfNormSpacetime T (fun pt ↦ Real.exp (σ * pt.2) * psi pt))))
  have hM_nn : 0 ≤ M := (linfNorm01_nonneg w₀).trans (le_max_left _ _)
  obtain ⟨hw_c21, hw_pde, hw_robin, hw_dir, hw_init⟩ := (isRobinDirichletTargetSol_iff).1 hw
  obtain ⟨hw_cont, hw_fst, _, hw_fst2, _, hw_tdiff, _, hw_diff0, _⟩ := isC21On_iff.1 hw_c21
  have hexp_time_cont : ∀ {d : ℝ → ℝ}, ContinuousOn d (Icc (0 : ℝ) T) →
      ContinuousOn (fun t ↦ Real.exp (σ * t) * d t) (Icc (0 : ℝ) T) := fun hd ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hd
  have hM_bound_s : ∀ s ∈ Ioo (0 : ℝ) T, ∀ ε > 0, ∀ p ∈ qtClosed s,
      Real.exp (σ * p.2) * w p - ε * p.2 ≤ M := by
    intro s hs ε hε
    set Φ : ℝ × ℝ → ℝ := fun pt ↦ Real.exp (σ * pt.2) * w pt - ε * pt.2
    by_contra! hcontra
    obtain ⟨p₀, hp₀, hp₀_gt⟩ := hcontra
    have hΦ_cont : ContinuousOn Φ (qtClosed s) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
        (hw_cont.mono (qtClosed_mono hs.2.le))).sub
        (continuous_const.mul continuous_snd).continuousOn
    obtain ⟨⟨xStar, tStar⟩, hpMax_mem, hpMax⟩ :=
      (isCompact_qtClosed s).exists_isMaxOn ⟨p₀, hp₀⟩ hΦ_cont
    obtain ⟨hxStar, htStar⟩ := mem_qtClosed_iff.1 hpMax_mem
    dsimp only at hxStar htStar
    have hΦ_gt : M < Φ (xStar, tStar) := hp₀_gt.trans_le (hpMax hp₀)
    rcases eq_or_lt_of_le htStar.1 with ht0 | ht_pos
    · have h0 : Φ (xStar, tStar) = w (xStar, 0) := by simp [Φ, ← ht0]
      have heq := eqOn_Icc_of_eqOn_Ioo_init hT.le hw_cont hw₀ hw_init xStar hxStar
      have hle : w (xStar, 0) ≤ M := heq ▸ (le_abs_self _).trans
        ((abs_le_linfNorm01_of_continuousOn hw₀ hxStar).trans (le_max_left _ _))
      linarith
    · have htStar_Ioo : tStar ∈ Ioo (0 : ℝ) T := ⟨ht_pos, htStar.2.trans_lt hs.2⟩
      rcases eq_or_lt_of_le hxStar.2 with hx1 | hx_lt1
      · have hw1 : w (xStar, tStar) = d₁ tStar := hx1 ▸ hw_dir tStar htStar_Ioo
        have hle_M : Real.exp (σ * tStar) * d₁ tStar ≤ M := (le_abs_self _).trans
          ((abs_le_linfNormTime_of_continuousOn hT (hexp_time_cont hd₁)
            (Ioo_subset_Icc_self htStar_Ioo)).trans
            (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
        dsimp [Φ] at hΦ_gt; rw [hw1] at hΦ_gt; nlinarith
      · rcases eq_or_lt_of_le hxStar.1 with hx0 | hx_gt0
        · set g : ℝ → ℝ := fun x ↦ Φ (x, tStar)
          have hg_has : HasDerivWithinAt g
              (Real.exp (σ * tStar) * spatialDeriv w (0, tStar)) (Ici (0 : ℝ)) 0 := by
            simpa [g, Φ, spatialDeriv_def] using
              ((hw_diff0 tStar htStar_Ioo).hasDerivWithinAt.const_mul
                (Real.exp (σ * tStar))).sub_const (ε * tStar)
          have hg_nonpos : Real.exp (σ * tStar) * spatialDeriv w (0, tStar) ≤ 0 :=
            (hg_has.derivWithin (uniqueDiffWithinAt_Ici 0)) ▸ derivWithin_nonpos_of_isMaxOn_Icc
              (fun x hx ↦ hx0 ▸ hpMax (mem_qtClosed_iff.2 ⟨hx, htStar⟩))
              hg_has.differentiableWithinAt
          have hM_d0 : (1 / b) * |Real.exp (σ * tStar) * d₀ tStar| ≤ M :=
            (mul_le_mul_of_nonneg_left (abs_le_linfNormTime_of_continuousOn hT (hexp_time_cont hd₀)
              (Ioo_subset_Icc_self htStar_Ioo)) (by positivity)).trans
              (le_max_of_le_right (le_max_left _ _))
          have hbw : |Real.exp (σ * tStar) * d₀ tStar| ≤ b * M := by
            simpa [mul_assoc, one_div, mul_inv_cancel_left₀ hb.ne'] using
              mul_le_mul_of_nonneg_left hM_d0 hb.le
          have hw0_gt : M < Real.exp (σ * tStar) * w (0, tStar) := by
            dsimp [Φ] at hΦ_gt; rw [← hx0] at hΦ_gt; nlinarith
          have h1 := mul_lt_mul_of_pos_left hw0_gt hb
          have h2 := neg_le_abs (Real.exp (σ * tStar) * d₀ tStar)
          rw [hw_robin tStar htStar_Ioo] at hg_nonpos; linarith
        · have hxStar_Ioo : xStar ∈ Ioo (0 : ℝ) 1 := ⟨hx_gt0, hx_lt1⟩
          have hpt_open : (xStar, tStar) ∈ qtOpen T := mem_qtOpen_iff.2 ⟨hxStar_Ioo, htStar_Ioo⟩
          set g : ℝ → ℝ := fun x ↦ Φ (x, tStar)
          have hev_deriv : deriv g =ᶠ[𝓝 xStar]
              fun y ↦ Real.exp (σ * tStar) * partialFst w (y, tStar) := by
            filter_upwards [isOpen_Ioo.mem_nhds hxStar_Ioo] with y hy
            have hhas :=
              ((hw_fst (y, tStar) (mem_qtOpen_iff.2 ⟨hy, htStar_Ioo⟩)).hasDerivAt.const_mul
                (Real.exp (σ * tStar))).sub_const (ε * tStar)
            simp [g, Φ, partialFst_def, hhas.deriv]
          have hd2_eq : deriv (deriv g) xStar =
              Real.exp (σ * tStar) * partialFst (partialFst w) (xStar, tStar) := by
            rw [hev_deriv.deriv_eq, partialFst_def]
            exact ((hw_fst2 (xStar, tStar) hpt_open).hasDerivAt.const_mul
              (Real.exp (σ * tStar))).deriv
          have hd2_nonpos : Real.exp (σ * tStar) * partialFst (partialFst w) (xStar, tStar) ≤ 0 :=
            hd2_eq ▸ second_deriv_nonpos_of_isLocalMax hxStar_Ioo
              (fun x hx ↦ hpMax (mem_qtClosed_iff.2 ⟨hx, htStar⟩))
              (fun y hy ↦ ((hw_fst (y, tStar) (mem_qtOpen_iff.2 ⟨hy, htStar_Ioo⟩)).const_mul
                (Real.exp (σ * tStar))).sub_const (ε * tStar))
              (((hw_fst2 (xStar, tStar) hpt_open).const_mul
                (Real.exp (σ * tStar))).congr_of_eventuallyEq hev_deriv)
          have hexp_has : HasDerivAt (fun t ↦ Real.exp (σ * t))
              (Real.exp (σ * tStar) * σ) tStar := by
            simpa [mul_comm] using ((hasDerivAt_id tStar).const_mul σ).exp
          have hw_has : HasDerivAt (fun t ↦ w (xStar, t)) (partialSnd w (xStar, tStar)) tStar := by
            simpa [partialSnd_def] using (hw_tdiff (xStar, tStar) hpt_open).hasDerivAt
          have hh_has : HasDerivAt (fun t ↦ Φ (xStar, t))
              ((Real.exp (σ * tStar) * σ) * w (xStar, tStar) +
                Real.exp (σ * tStar) * partialSnd w (xStar, tStar) - ε) tStar :=
            (hexp_has.mul hw_has).sub (by simpa using (hasDerivAt_id tStar).const_mul ε)
          have hh_nonneg : 0 ≤ Real.exp (σ * tStar) *
              (partialSnd w (xStar, tStar) + σ * w (xStar, tStar)) - ε := by
            have hderiv := deriv_nonneg_of_isMaxOn_Iic ht_pos htStar.2
              (fun t ht ↦ hpMax (mem_qtClosed_iff.2 ⟨hxStar, ht⟩)) hh_has.differentiableAt
            rw [hh_has.deriv] at hderiv; linarith
          have hpsi_exp : ContinuousOn (fun pt : ℝ × ℝ ↦ Real.exp (σ * pt.2) * psi pt)
              (qtClosed T) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul hpsi
          have hcs_pos : 0 < cLower - σ := sub_pos.2 hσ_lt
          have hM_psi : (1 / (cLower - σ)) * |Real.exp (σ * tStar) * psi (xStar, tStar)| ≤ M :=
            (mul_le_mul_of_nonneg_left (abs_le_linfNormSpacetime_of_continuousOn hT hpsi_exp
              (Ioo_subset_Icc_self hxStar_Ioo) (Ioo_subset_Icc_self htStar_Ioo))
              (by positivity)).trans
              (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl)))
          have hpsi_cM : Real.exp (σ * tStar) * psi (xStar, tStar) ≤ (cLower - σ) * M :=
            (le_abs_self _).trans (by
              simpa [mul_assoc, one_div, mul_inv_cancel_left₀ hcs_pos.ne'] using
                mul_le_mul_of_nonneg_left hM_psi hcs_pos.le)
          have hw_gt_M : M < Real.exp (σ * tStar) * w (xStar, tStar) := by
            dsimp [Φ] at hΦ_gt; nlinarith
          have hreact : (cLower - σ) * M ≤
              (cCoeff tStar - σ) * (Real.exp (σ * tStar) * w (xStar, tStar)) :=
            (mul_le_mul_of_nonneg_left hw_gt_M.le hcs_pos.le).trans
              (mul_le_mul_of_nonneg_right (sub_le_sub_right (hc tStar htStar_Ioo) σ)
                (hM_nn.trans_lt hw_gt_M).le)
          have hcomb : Real.exp (σ * tStar) * (partialSnd w (xStar, tStar) + σ * w (xStar, tStar)) -
              ε = Real.exp (σ * tStar) * partialFst (partialFst w) (xStar, tStar) -
                (cCoeff tStar - σ) * (Real.exp (σ * tStar) * w (xStar, tStar)) +
                Real.exp (σ * tStar) * psi (xStar, tStar) - ε := by
            rw [hw_pde (xStar, tStar) hpt_open]; ring
          rw [hcomb] at hh_nonneg; linarith
  have hbound_Ioo : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) T, Real.exp (σ * s) * w (x, s) ≤ M :=
    fun x hx s hs ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
      have h1 := hM_bound_s s hs (δ / s) (div_pos hδ hs.1) (x, s)
        (mem_qtClosed_iff.2 ⟨hx, ⟨hs.1.le, le_rfl⟩⟩)
      have h2 : (δ / s) * s = δ := div_mul_cancel₀ δ hs.1.ne'
      linarith
  intro x hx
  have hslice_cont := hexp_time_cont (hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
    fun t ht ↦ mem_qtClosed_iff.2 ⟨hx, ht⟩)
  have hnb : (𝓝[Ioo (0 : ℝ) T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo hT.ne]; exact right_mem_Icc.2 hT.le)
  have htend : Tendsto (fun t ↦ Real.exp (σ * t) * w (x, t)) (𝓝[Ioo (0 : ℝ) T] T)
      (𝓝 (Real.exp (σ * T) * w (x, T))) :=
    (hslice_cont.continuousWithinAt (right_mem_Icc.2 hT.le)).tendsto.mono_left
      (nhdsWithin_mono T Ioo_subset_Icc_self)
  have hT_le : Real.exp (σ * T) * w (x, T) ≤ M :=
    le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ hbound_Ioo x hx s hs)
  have hexp_cancel : Real.exp (-σ * T) * Real.exp (σ * T) = 1 := by rw [← Real.exp_add]; simp
  calc w (x, T) = Real.exp (-σ * T) * (Real.exp (σ * T) * w (x, T)) := by
        rw [← mul_assoc, hexp_cancel, one_mul]
    _ ≤ Real.exp (-σ * T) * M := mul_le_mul_of_nonneg_left hT_le (Real.exp_pos (-σ * T)).le

private theorem linfNorm01_neg (v : ℝ → ℝ) : linfNorm01 (-v) = linfNorm01 v := by
  rw [linfNorm01_def, linfNorm01_def, eLpNorm_neg]

private theorem linfNormTime_neg (T : ℝ) (d : ℝ → ℝ) : linfNormTime T (-d) = linfNormTime T d := by
  rw [linfNormTime_def, linfNormTime_def, eLpNorm_neg]

private theorem linfNormSpacetime_neg (T : ℝ) (f : ℝ × ℝ → ℝ) :
    linfNormSpacetime T (-f) = linfNormSpacetime T f := by
  have heq : (fun t ↦ linfNorm01 (fun x ↦ (-f) (x, t))) =
      fun t ↦ linfNorm01 (fun x ↦ f (x, t)) := by
    ext t; have hfun : (fun x ↦ (-f) (x, t)) = -fun x ↦ f (x, t) := rfl; rw [hfun, linfNorm01_neg]
  rw [linfNormSpacetime_def, heq, ← linfNormSpacetime_def]

/-- Pointwise exponential-weighted parabolic maximum principle for the unified Robin-Dirichlet
target system `IsRobinDirichletTargetSol`. -/
theorem robinDirichletTarget_exp_weighted_abs_le {cCoeff d₀ d₁ w₀ : ℝ → ℝ}
    {psi w : ℝ × ℝ → ℝ} {b cLower σ T : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hσ_lt : σ < cLower)
    (hc : ∀ t ∈ Ioo (0 : ℝ) T, cLower ≤ cCoeff t)
    (hpsi : ContinuousOn psi (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1))
    (hw : IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |w (x, T)| ≤ Real.exp (-σ * T) *
      max (linfNorm01 w₀)
        (max ((1 / b) * linfNormTime T (fun t ↦ Real.exp (σ * t) * d₀ t))
          (max (linfNormTime T (fun t ↦ Real.exp (σ * t) * d₁ t))
            ((1 / (cLower - σ)) *
              linfNormSpacetime T (fun pt ↦ Real.exp (σ * pt.2) * psi pt)))) := by
  have hupper := robinDirichletTarget_exp_weighted_upper_le hT hb hσ_lt hc hpsi hd₀ hd₁ hw₀ hw x hx
  have hlower := robinDirichletTarget_exp_weighted_upper_le hT hb hσ_lt hc hpsi.neg hd₀.neg hd₁.neg
    hw₀.neg hw.neg x hx
  have hd0_neg : (fun t ↦ Real.exp (σ * t) * (-d₀) t) = -fun t ↦ Real.exp (σ * t) * d₀ t :=
    funext fun t ↦ mul_neg _ _
  have hd1_neg : (fun t ↦ Real.exp (σ * t) * (-d₁) t) = -fun t ↦ Real.exp (σ * t) * d₁ t :=
    funext fun t ↦ mul_neg _ _
  have hpsi_neg : (fun pt : ℝ × ℝ ↦ Real.exp (σ * pt.2) * (-psi) pt) =
      -fun pt ↦ Real.exp (σ * pt.2) * psi pt := funext fun pt ↦ mul_neg _ _
  rw [linfNorm01_neg, hd0_neg, linfNormTime_neg, hd1_neg, linfNormTime_neg, hpsi_neg,
    linfNormSpacetime_neg] at hlower
  exact abs_le.2 ⟨by linarith, hupper⟩

/-- `L^∞(0, 1)` exponential-weighted parabolic maximum principle for the unified Robin-Dirichlet
target system `IsRobinDirichletTargetSol`. -/
theorem robinDirichletTarget_exp_weighted_linf_le {cCoeff d₀ d₁ w₀ : ℝ → ℝ}
    {psi w : ℝ × ℝ → ℝ} {b cLower σ T : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hσ_lt : σ < cLower)
    (hc : ∀ t ∈ Ioo (0 : ℝ) T, cLower ≤ cCoeff t)
    (hpsi : ContinuousOn psi (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1))
    (hw : IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T) :
    linfNorm01 (fun x ↦ w (x, T)) ≤ Real.exp (-σ * T) *
      max (linfNorm01 w₀)
        (max ((1 / b) * linfNormTime T (fun t ↦ Real.exp (σ * t) * d₀ t))
          (max (linfNormTime T (fun t ↦ Real.exp (σ * t) * d₁ t))
            ((1 / (cLower - σ)) *
              linfNormSpacetime T (fun pt ↦ Real.exp (σ * pt.2) * psi pt)))) :=
  linfNorm01_le_of_forall
    (mul_nonneg (Real.exp_nonneg _) ((linfNorm01_nonneg w₀).trans (le_max_left _ _)))
    fun _ hx ↦ robinDirichletTarget_exp_weighted_abs_le hT hb hσ_lt hc hpsi hd₀ hd₁ hw₀ hw
      (Ioo_subset_Icc_self hx)

/-! ### 4. Unweighted ISS Corollary and Proposition 3.3 -/

/-- Horizon bound `‖e^{σ ·} g‖_{L^∞(0,T)} ≤ e^{σ T} ‖g‖_{L^∞(0,T)}`. -/
theorem linfNormTime_exp_mul_le {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) :
    linfNormTime T (fun t ↦ Real.exp (σ * t) * g t) ≤ Real.exp (σ * T) * linfNormTime T g := by
  refine linfNormTime_le_of_forall (mul_nonneg (Real.exp_nonneg _) (linfNormTime_nonneg T g))
    fun t ht ↦ ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos (σ * t))]
  exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2.le hσ.le))
    (abs_le_linfNormTime_of_continuousOn hT hg (Ioo_subset_Icc_self ht)) (abs_nonneg _)
    (Real.exp_nonneg _)

/-- Space-time horizon bound `‖e^{σ ·} f‖_{L^∞(Q_T)} ≤ e^{σ T} ‖f‖_{L^∞(Q_T)}`. -/
theorem linfNormSpacetime_exp_mul_le {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (qtClosed T)) :
    linfNormSpacetime T (fun pt ↦ Real.exp (σ * pt.2) * f pt) ≤
      Real.exp (σ * T) * linfNormSpacetime T f := by
  refine linfNormSpacetime_le_of_forall
    (mul_nonneg (Real.exp_nonneg _) (linfNormSpacetime_nonneg T f)) fun pt hpt ↦ ?_
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  rw [abs_mul, abs_of_pos (Real.exp_pos (σ * pt.2))]
  exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2.le hσ.le))
    (abs_le_linfNormSpacetime_of_continuousOn hT hf (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self ht)) (abs_nonneg _) (Real.exp_nonneg _)

/-- Unweighted `L^∞` ISS corollary for `IsRobinDirichletTargetSol`. -/
theorem robinDirichletTarget_iss_le {cCoeff d₀ d₁ w₀ : ℝ → ℝ}
    {psi w : ℝ × ℝ → ℝ} {b cLower σ T : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hσ_pos : 0 < σ) (hσ_lt : σ < cLower)
    (hc : ∀ t ∈ Ioo (0 : ℝ) T, cLower ≤ cCoeff t)
    (hpsi : ContinuousOn psi (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1))
    (hw : IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T) :
    linfNorm01 (fun x ↦ w (x, T)) ≤
      Real.exp (-σ * T) * linfNorm01 w₀ + (1 / b) * linfNormTime T d₀ +
        linfNormTime T d₁ + (1 / (cLower - σ)) * linfNormSpacetime T psi := by
  have hmain := robinDirichletTarget_exp_weighted_linf_le hT hb hσ_lt hc hpsi hd₀ hd₁ hw₀ hw
  have hexp_nn : 0 ≤ Real.exp (-σ * T) := Real.exp_nonneg _
  have hexp_cancel : Real.exp (-σ * T) * Real.exp (σ * T) = 1 := by rw [← Real.exp_add]; simp
  have hexp_time : ∀ {d : ℝ → ℝ}, ContinuousOn d (Icc (0 : ℝ) T) →
      Real.exp (-σ * T) * linfNormTime T (fun t ↦ Real.exp (σ * t) * d t) ≤
        linfNormTime T d := fun {d} hd ↦ by
    have h1 := mul_le_mul_of_nonneg_left (linfNormTime_exp_mul_le hT hσ_pos hd) hexp_nn
    rwa [← mul_assoc, hexp_cancel, one_mul] at h1
  have hexp_space : Real.exp (-σ * T) *
      linfNormSpacetime T (fun pt ↦ Real.exp (σ * pt.2) * psi pt) ≤
      linfNormSpacetime T psi := by
    have h1 := mul_le_mul_of_nonneg_left (linfNormSpacetime_exp_mul_le hT hσ_pos hpsi) hexp_nn
    rwa [← mul_assoc, hexp_cancel, one_mul] at h1
  have hcs_nn : 0 ≤ 1 / (cLower - σ) := div_nonneg zero_le_one (sub_pos.2 hσ_lt).le
  have hd0_le : Real.exp (-σ * T) *
      ((1 / b) * linfNormTime T (fun t ↦ Real.exp (σ * t) * d₀ t)) ≤
      (1 / b) * linfNormTime T d₀ := by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hexp_time hd₀) (by positivity)
  have hpsi_le : Real.exp (-σ * T) * ((1 / (cLower - σ)) *
      linfNormSpacetime T (fun pt ↦ Real.exp (σ * pt.2) * psi pt)) ≤
      (1 / (cLower - σ)) * linfNormSpacetime T psi := by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hexp_space hcs_nn
  have h0 : 0 ≤ Real.exp (-σ * T) * linfNorm01 w₀ := mul_nonneg hexp_nn (by simp)
  have h1 : 0 ≤ (1 / b) * linfNormTime T d₀ := mul_nonneg (by positivity) (by simp)
  have h2 : 0 ≤ linfNormTime T d₁ := linfNormTime_nonneg T d₁
  have h3 : 0 ≤ (1 / (cLower - σ)) * linfNormSpacetime T psi := mul_nonneg hcs_nn (by simp)
  refine hmain.trans ?_
  rw [mul_max_of_nonneg _ _ hexp_nn, mul_max_of_nonneg _ _ hexp_nn,
    mul_max_of_nonneg _ _ hexp_nn]
  exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith [hexp_time hd₁])
    (by linarith)))

/-- Explicit positive ISS gain constant for the plant target system `(8)`. -/
def targetISSConst (q cUnderVal σ kBar : ℝ) : ℝ :=
  max 1 (max (1 / q + kBar / (cUnderVal - σ)) ((kBar + 1) / (cUnderVal - σ)))

theorem targetISSConst_def (q cUnderVal σ kBar : ℝ) :
    targetISSConst q cUnderVal σ kBar =
      max 1 (max (1 / q + kBar / (cUnderVal - σ)) ((kBar + 1) / (cUnderVal - σ))) := by rfl

@[simp]
theorem one_le_targetISSConst (q cUnderVal σ kBar : ℝ) :
    1 ≤ targetISSConst q cUnderVal σ kBar := le_max_left _ _

@[simp]
theorem targetISSConst_pos (q cUnderVal σ kBar : ℝ) :
    0 < targetISSConst q cUnderVal σ kBar :=
  lt_of_lt_of_le zero_lt_one (one_le_targetISSConst q cUnderVal σ kBar)

/-- **Proposition 3.3**: `L^∞` input-to-state stability of the plant target
system `(8)` with respect to `f`, `d₀`, and `d₁`. -/
theorem proposition_3_3_target_iss {k f w : ℝ × ℝ → ℝ} {lam d₀ d₁ u₀ : ℝ → ℝ} {c₀ q σ T : ℝ}
    (hlam : IsAdmissibleLambda lam c₀) (hq : 0 < q) (hσ_pos : 0 < σ)
    (hσ_lt : σ < cUnder lam c₀) (hT : 0 < T) (hk : ContinuousOn k kernelTriangle)
    (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T)) (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1))
    (hw : IsPlantTargetSol k lam c₀ q f d₀ d₁ u₀ w T) :
    linfNorm01 (fun x ↦ w (x, T)) ≤
      targetISSConst q (cUnder lam c₀) σ (kernelMaxNorm k) *
        (Real.exp (-σ * T) * linfNorm01 (volterraFwd01 k u₀) +
          linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f) := by
  rw [isPlantTargetSol_def] at hw
  have hiss := robinDirichletTarget_iss_le hT hq hσ_pos hσ_lt (fun _ ht ↦ hlam.cUnder_le ht.1.le)
    (continuousOn_targetPsi hk hf hd₀) hd₀ hd₁ (continuousOn_volterraFwd01 hk hu₀) hw
  set C := targetISSConst q (cUnder lam c₀) σ (kernelMaxNorm k)
  have h1C : 1 ≤ C := one_le_targetISSConst _ _ _ _
  have hd0C : 1 / q + kernelMaxNorm k / (cUnder lam c₀ - σ) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hfC : (kernelMaxNorm k + 1) / (cUnder lam c₀ - σ) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hw0_nn : 0 ≤ Real.exp (-σ * T) * linfNorm01 (volterraFwd01 k u₀) :=
    mul_nonneg (Real.exp_nonneg _) (by simp)
  have hd0_nn : 0 ≤ linfNormTime T d₀ := linfNormTime_nonneg T d₀
  have hd1_nn : 0 ≤ linfNormTime T d₁ := linfNormTime_nonneg T d₁
  have hf_nn : 0 ≤ linfNormSpacetime T f := linfNormSpacetime_nonneg T f
  calc linfNorm01 (fun x ↦ w (x, T))
      ≤ Real.exp (-σ * T) * linfNorm01 (volterraFwd01 k u₀) + (1 / q) * linfNormTime T d₀ +
          linfNormTime T d₁ + (1 / (cUnder lam c₀ - σ)) *
            (kernelMaxNorm k * linfNormTime T d₀ + (kernelMaxNorm k + 1) * linfNormSpacetime T f) :=
        hiss.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (linfNormSpacetime_targetPsi_le hk hf hd₀) (div_nonneg zero_le_one (sub_pos.2 hσ_lt).le)))
    _ = 1 * (Real.exp (-σ * T) * linfNorm01 (volterraFwd01 k u₀)) +
          (1 / q + kernelMaxNorm k / (cUnder lam c₀ - σ)) * linfNormTime T d₀ +
          1 * linfNormTime T d₁ +
          ((kernelMaxNorm k + 1) / (cUnder lam c₀ - σ)) * linfNormSpacetime T f := by ring
    _ ≤ C * (Real.exp (-σ * T) * linfNorm01 (volterraFwd01 k u₀)) +
          C * linfNormTime T d₀ + C * linfNormTime T d₁ + C * linfNormSpacetime T f := by gcongr
    _ = C * (Real.exp (-σ * T) * linfNorm01 (volterraFwd01 k u₀) +
          linfNormTime T d₀ + linfNormTime T d₁ + linfNormSpacetime T f) := by ring

end Papers.arxiv_2406_11264
