module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.PhasePlane
public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.LocalDependence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential-Multiplier Barrier Trapping and Global Continuation

Barrier invariance lemmas (`trap_below_zero_axis`, `trap_above_barrier`,
`trap_above_strict_barrier`), the automatic energy velocity bound along unstable-manifold
continuations (`forward_vel_ge_neg_sqrt_of_unstable_tail`), and global heteroclinic existence
under trapping (`exists_monotoneTW_sol_of_compact_trapping`,
`exists_monotoneTW_of_compact_trapping`, `exists_monotoneTW_of_barrier`).

## Main declarations

- `trap_below_zero_axis`, `trap_above_barrier`, `trap_above_strict_barrier`.
- `forward_vel_ge_neg_sqrt_of_unstable_tail`.
- `exists_monotoneTW_sol_of_compact_trapping`, `exists_monotoneTW_of_compact_trapping`,
  `exists_monotoneTW_of_barrier`.

## Source correspondence

- `MBCG.tex`, `\label{thex}` (`(\ref{ineq})`):
  - Positive invariance and monotone heteroclinic extraction from invariant regions `R`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_14631

section BarrierTrapping

private lemma hasDerivAt_fst_pair {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s ↦ (γ s).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t h

private lemma hasDerivAt_snd_pair {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s ↦ (γ s).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t h

private lemma hasDerivWithinAt_fst_pair {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ v S t) : HasDerivWithinAt (fun s ↦ (γ s).1) v.1 S t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_snd_pair {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ v S t) : HasDerivWithinAt (fun s ↦ (γ s).2) v.2 S t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivWithinAt t h

theorem trap_below_zero_axis {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε T : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) (_hT : 0 < T) {γ : ℝ → ℝ × ℝ} (hcont : ContinuousOn γ (Ico 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt γ (twSysField f uPlus uMinus α δ ε (γ t)) t)
    (hinit : (γ 0).2 < 0) (hv_mem : ∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo uPlus uMinus) :
    ∀ t ∈ Ico 0 T, (γ t).2 < 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀, hw₀⟩ := hnot
  let S : Set ℝ := {t ∈ Ico 0 T | 0 ≤ (γ t).2}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hw₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₁ : ℝ := sInf S
  have ht₁_le : t₁ ≤ t₀ := csInf_le hS_bdd ⟨ht₀, hw₀⟩
  have ht₁_nonneg : 0 ≤ t₁ := le_csInf hS_ne fun t ht ↦ ht.1.1
  have ht₁_mem : t₁ ∈ Ico 0 T := ⟨ht₁_nonneg, ht₁_le.trans_lt ht₀.2⟩
  have hw_cont : ContinuousOn (fun t ↦ (γ t).2) (Ico 0 T) := continuous_snd.comp_continuousOn hcont
  have ht₁_ge0 : 0 ≤ (γ t₁).2 := by
    by_contra hlt
    push Not at hlt
    have hnhds : ∀ᶠ t in 𝓝[Ico 0 T] t₁, (γ t).2 < 0 :=
      (hw_cont t₁ ht₁_mem).eventually (Iio_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r, hr, hball⟩ := hnhds
    obtain ⟨t, htS, htr⟩ : ∃ t ∈ S, t < t₁ + r := by
      by_contra hnone
      simp only [not_exists, not_and, not_lt] at hnone
      have : t₁ + r ≤ t₁ := le_csInf hS_ne hnone
      linarith
    have hd : dist t t₁ < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd htS))]
      linarith
    exact (hball hd htS.1).not_ge htS.2
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nonneg fun heq ↦ by
    rw [← heq] at ht₁_ge0; exact hinit.not_ge ht₁_ge0
  have ht₁_Ioo : t₁ ∈ Ioo 0 T := ⟨ht₁_pos, ht₁_mem.2⟩
  have hw_neg_lt : ∀ t ∈ Ico 0 t₁, (γ t).2 < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans ht₁_mem.2⟩, hge⟩)
  have ht₁_eq0 : (γ t₁).2 = 0 := by
    refine le_antisymm ?_ ht₁_ge0
    have hw_cont_at : ContinuousAt (fun t ↦ (γ t).2) t₁ :=
      (hasDerivAt_snd_pair (hderiv t₁ ht₁_Ioo)).continuousAt
    exact le_of_tendsto (hw_cont_at.tendsto.mono_left (nhdsWithin_le_nhds))
      (eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos)
        fun t ht ↦ (hw_neg_lt t ⟨le_of_lt ht.1, ht.2⟩).le)
  have hdw : HasDerivAt (fun t ↦ (γ t).2) (reactionG f uPlus uMinus (γ t₁).1 / δ) t₁ := by
    have hd := hasDerivAt_snd_pair (hderiv t₁ ht₁_Ioo)
    simpa [twSysField_apply, ht₁_eq0, rosenauFlux_apply] using hd
  have hdw_neg : reactionG f uPlus uMinus (γ t₁).1 / δ < 0 :=
    div_neg_of_neg_of_pos (reactionG_neg_on_Ioo hf hf_pos hu (hv_mem t₁ ht₁_mem)) hδ
  have hslope : Tendsto (slope (fun t ↦ (γ t).2) t₁) (𝓝[<] t₁)
      (𝓝 (reactionG f uPlus uMinus (γ t₁).1 / δ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdw).mono_left
      (nhdsWithin_mono t₁ fun t ht ↦ ne_of_lt ht)
  obtain ⟨t, hts, ht_lt⟩ := ((hslope.eventually (Iio_mem_nhds hdw_neg)).and
    (Ioo_mem_nhdsLT ht₁_pos)).exists
  have hquot : ((γ t).2 - 0) / (t - t₁) < 0 := by
    simpa [slope_def_field, ht₁_eq0] using hts
  have hpos : 0 < (γ t).2 := by
    have hsub : t - t₁ < 0 := sub_neg.mpr ht_lt.2
    exact (div_neg_iff.mp hquot).elim (fun h ↦ by linarith [h.2, hsub])
      (fun h ↦ by linarith [h.1])
  exact hpos.not_gt (hw_neg_lt t ⟨le_of_lt ht_lt.1, ht_lt.2⟩)

private lemma barrier_y_deriv_lower {f : ℝ → ℝ} {uPlus uMinus α δ ε vL vR M_h : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {h h' : ℝ → ℝ}
    (hbarrier : ∀ x ∈ Ioo vL vR,
      δ * h' x * h x - reactionG f uPlus uMinus x ≤ ε * rosenauFlux α (h x))
    (hh_bd : ∀ x ∈ Ioo vL vR, |h' x| ≤ M_h) {v w : ℝ} (hv : v ∈ Ioo vL vR) :
    -(ε * (1 + 2 * α) / δ + max M_h 0) * |w + h v| ≤
      (-ε * rosenauFlux α w + reactionG f uPlus uMinus v) / δ + h' v * w := by
  set L : ℝ := ε * (1 + 2 * α) / δ + max M_h 0
  have hb := hbarrier v hv
  have hb_at : 0 ≤ (-ε * rosenauFlux α (-h v) + reactionG f uPlus uMinus v) / δ +
      h' v * (-h v) := by
    have hrf : -ε * rosenauFlux α (-h v) = ε * rosenauFlux α (h v) := by
      rw [rosenauFlux_neg_arg]; ring
    rw [hrf]
    have hdiv : 0 ≤ (ε * rosenauFlux α (h v) + reactionG f uPlus uMinus v) / δ +
        h' v * (-h v) := by
      have hnum : 0 ≤ ε * rosenauFlux α (h v) + reactionG f uPlus uMinus v +
          δ * (h' v * (-h v)) := by linarith
      have heq : (ε * rosenauFlux α (h v) + reactionG f uPlus uMinus v) / δ +
          h' v * (-h v) =
          (ε * rosenauFlux α (h v) + reactionG f uPlus uMinus v +
            δ * (h' v * (-h v))) / δ := by field_simp [hδ.ne']
      rw [heq]
      exact div_nonneg hnum hδ.le
    simpa [mul_neg] using hdiv
  have hdiff_flux : |rosenauFlux α w - rosenauFlux α (-h v)| ≤ (1 + 2 * α) * |w + h v| := by
    have h1 := (lipschitzWith_rosenauFlux hα).dist_le_mul w (-h v)
    rw [Real.dist_eq, Real.dist_eq, sub_neg_eq_add] at h1
    exact h1
  have hdiff_bd : |((-ε * rosenauFlux α w + reactionG f uPlus uMinus v) / δ + h' v * w) -
      ((-ε * rosenauFlux α (-h v) + reactionG f uPlus uMinus v) / δ + h' v * (-h v))| ≤
      L * |w + h v| := by
    have heq : ((-ε * rosenauFlux α w + reactionG f uPlus uMinus v) / δ + h' v * w) -
        ((-ε * rosenauFlux α (-h v) + reactionG f uPlus uMinus v) / δ + h' v * (-h v)) =
        -(ε / δ) * (rosenauFlux α w - rosenauFlux α (-h v)) + h' v * (w + h v) := by
      field_simp [hδ.ne']; ring
    rw [heq]
    calc |-(ε / δ) * (rosenauFlux α w - rosenauFlux α (-h v)) + h' v * (w + h v)|
        ≤ |-(ε / δ) * (rosenauFlux α w - rosenauFlux α (-h v))| + |h' v * (w + h v)| :=
          abs_add_le _ _
      _ = (ε / δ) * |rosenauFlux α w - rosenauFlux α (-h v)| + |h' v| * |w + h v| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hε hδ.le)]
      _ ≤ (ε / δ) * ((1 + 2 * α) * |w + h v|) + max M_h 0 * |w + h v| := by
          gcongr
          exact (hh_bd v hv).trans (le_max_left M_h 0)
      _ = L * |w + h v| := by simp only [L]; ring
  linarith [(abs_le.mp hdiff_bd).1]

theorem trap_above_barrier {f : ℝ → ℝ} {uPlus uMinus α δ ε vL vR M_h T : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) (_hT : 0 < T) {h h' : ℝ → ℝ}
    (hh : ∀ x ∈ Ioo vL vR, HasDerivAt h (h' x) x) (hh_bd : ∀ x ∈ Ioo vL vR, |h' x| ≤ M_h)
    (hbarrier : ∀ x ∈ Ioo vL vR,
      δ * h' x * h x - reactionG f uPlus uMinus x ≤ ε * rosenauFlux α (h x))
    {γ : ℝ → ℝ × ℝ}
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t)
    (hv_mem : ∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo vL vR) (hinit : -h (γ 0).1 ≤ (γ 0).2) :
    ∀ t ∈ Ico 0 T, -h (γ t).1 ≤ (γ t).2 := by
  set L : ℝ := ε * (1 + 2 * α) / δ + max M_h 0
  let y : ℝ → ℝ := fun t ↦ (γ t).2 + h (γ t).1
  let y' : ℝ → ℝ := fun t ↦
    (-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1) / δ +
      h' (γ t).1 * (γ t).2
  have hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t := fun t ht ↦ by
    have hd_sub := (hderiv t ht).mono (Ici_subset_Ici.mpr ht.1)
    have hd1 : HasDerivWithinAt (fun s ↦ (γ s).1) (γ t).2 (Ici t) t := by
      simpa [twSysField_apply] using hasDerivWithinAt_fst_pair hd_sub
    have hd2 : HasDerivWithinAt (fun s ↦ (γ s).2)
        ((-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1) / δ) (Ici t) t := by
      simpa [twSysField_apply] using hasDerivWithinAt_snd_pair hd_sub
    have hdh : HasDerivWithinAt (fun s ↦ h (γ s).1) (h' (γ t).1 * (γ t).2) (Ici t) t :=
      (hh (γ t).1 (hv_mem t ht)).comp_hasDerivWithinAt t hd1
    exact hd2.fun_add hdh
  have hγ_cont : ContinuousOn γ (Ico 0 T) := fun t ht ↦
    ((hderiv t ht).continuousWithinAt).mono fun s hs ↦ hs.1
  have hy_cont : ContinuousOn y (Ico 0 T) :=
    (continuous_snd.comp_continuousOn hγ_cont).add fun t ht ↦
      ((hh (γ t).1 (hv_mem t ht)).continuousAt.comp
        continuous_fst.continuousAt).comp_continuousWithinAt (hγ_cont t ht)
  let u : ℝ → ℝ := fun t ↦ -Real.exp (-L * t) * y t
  let u' : ℝ → ℝ := fun t ↦ -Real.exp (-L * t) * (y' t - L * y t)
  have hu_cont : ContinuousOn u (Ico 0 T) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).neg).continuousOn.mul hy_cont
  have hu_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (u' t) (Ici t) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun s ↦ -Real.exp (-L * s))
        (Real.exp (-L * t) * L) (Ici t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -L * s) (-L) t := by
        simpa using (hasDerivAt_id t).const_mul (-L)
      convert (h1.exp.neg).hasDerivWithinAt using 1
      ring
    convert (hexp.mul (hy_deriv t ht)).congr_deriv ?_ using 1
    simp only [u']; ring
  have hu_nonpos : ∀ t ∈ Ico 0 T, u t ≤ 0 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hu_cont hu_deriv
      (by simp only [u, mul_zero, Real.exp_zero]; linarith) fun t ht hut ↦ by
        have hy_neg : y t < 0 := by
          have hexp_pos : 0 < Real.exp (-L * t) := Real.exp_pos _
          nlinarith
        have hlow := barrier_y_deriv_lower hα hδ hε hbarrier hh_bd (hv_mem t ht) (w := (γ t).2)
        have habs : |(γ t).2 + h (γ t).1| = -y t := abs_of_neg hy_neg
        have hge : L * y t ≤ y' t := by
          change -L * |(γ t).2 + h (γ t).1| ≤ y' t at hlow
          rw [habs] at hlow
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (by linarith)
  intro t ht
  have hut := hu_nonpos t ht
  have hexp_pos : 0 < Real.exp (-L * t) := Real.exp_pos _
  have : 0 ≤ y t := by nlinarith
  linarith

theorem trap_above_strict_barrier {f : ℝ → ℝ} {uPlus uMinus α δ ε vL vR M_h T : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT : 0 < T) {h h' : ℝ → ℝ}
    (hh : ∀ x ∈ Ioo vL vR, HasDerivAt h (h' x) x) (hh_bd : ∀ x ∈ Ioo vL vR, |h' x| ≤ M_h)
    (hbarrier : ∀ x ∈ Ioo vL vR,
      δ * h' x * h x - reactionG f uPlus uMinus x ≤ ε * rosenauFlux α (h x))
    {γ : ℝ → ℝ × ℝ}
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t)
    (hv_mem : ∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo vL vR) (hinit : -h (γ 0).1 < (γ 0).2) :
    ∀ t ∈ Ico 0 T, -h (γ t).1 < (γ t).2 := by
  set L : ℝ := ε * (1 + 2 * α) / δ + max M_h 0
  let y : ℝ → ℝ := fun t ↦ (γ t).2 + h (γ t).1
  let y' : ℝ → ℝ := fun t ↦
    (-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1) / δ +
      h' (γ t).1 * (γ t).2
  have hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t := fun t ht ↦ by
    have hd_sub := (hderiv t ht).mono (Ici_subset_Ici.mpr ht.1)
    have hd1 : HasDerivWithinAt (fun s ↦ (γ s).1) (γ t).2 (Ici t) t := by
      simpa [twSysField_apply] using hasDerivWithinAt_fst_pair hd_sub
    have hd2 : HasDerivWithinAt (fun s ↦ (γ s).2)
        ((-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1) / δ) (Ici t) t := by
      simpa [twSysField_apply] using hasDerivWithinAt_snd_pair hd_sub
    have hdh : HasDerivWithinAt (fun s ↦ h (γ s).1) (h' (γ t).1 * (γ t).2) (Ici t) t :=
      (hh (γ t).1 (hv_mem t ht)).comp_hasDerivWithinAt t hd1
    exact hd2.fun_add hdh
  have hγ_cont : ContinuousOn γ (Ico 0 T) := fun t ht ↦
    ((hderiv t ht).continuousWithinAt).mono fun s hs ↦ hs.1
  have hy_cont : ContinuousOn y (Ico 0 T) :=
    (continuous_snd.comp_continuousOn hγ_cont).add fun t ht ↦
      ((hh (γ t).1 (hv_mem t ht)).continuousAt.comp
        continuous_fst.continuousAt).comp_continuousWithinAt (hγ_cont t ht)
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀, hy₀⟩ := hnot
  have hy₀' : y t₀ ≤ 0 := by dsimp only [y]; linarith
  let S : Set ℝ := {t ∈ Ico 0 T | y t ≤ 0}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hy₀'⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₁ : ℝ := sInf S
  have ht₁_le : t₁ ≤ t₀ := csInf_le hS_bdd ⟨ht₀, hy₀'⟩
  have ht₁_nonneg : 0 ≤ t₁ := le_csInf hS_ne fun t ht ↦ ht.1.1
  have ht₁_mem : t₁ ∈ Ico 0 T := ⟨ht₁_nonneg, ht₁_le.trans_lt ht₀.2⟩
  have hy_ge0_before : ∀ t ∈ Ico 0 t₁, 0 < y t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans ht₁_mem.2⟩, hle⟩)
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nonneg fun heq ↦ by
    have hnhds : ∀ᶠ t in 𝓝[Ico 0 T] 0, 0 < y t :=
      (hy_cont 0 ⟨le_rfl, hT⟩).eventually (Ioi_mem_nhds (by linarith : 0 < y 0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r, hr, hball⟩ := hnhds
    have hr_le : min r T ≤ t₁ := le_csInf hS_ne fun t ht ↦ by
      by_contra hlt; push Not at hlt
      have hd : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
        exact hlt.trans_le (min_le_left r T)
      exact (hball hd ht.1).not_ge ht.2
    linarith [lt_min hr hT]
  have hy_nonneg_Icc : ∀ t ∈ Icc 0 t₁, 0 ≤ y t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hcont_at : ContinuousWithinAt y (Icc 0 t₁) t₁ :=
        (hy_cont.mono (Icc_subset_Ico_right ht₁_mem.2)) t₁ ⟨ht₁_nonneg, le_rfl⟩
      exact ge_of_tendsto (hcont_at.tendsto.mono_left (nhdsWithin_le_of_mem
          (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun s hs ↦ ⟨le_of_lt hs.1, le_of_lt hs.2⟩)))
        (eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos)
          fun s hs ↦ (hy_ge0_before s ⟨le_of_lt hs.1, hs.2⟩).le)
    · exact (hy_ge0_before t ⟨ht.1, hlt⟩).le
  have hy_t₁_le0 : y t₁ ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hnhds : ∀ᶠ t in 𝓝[Ico 0 T] t₁, 0 < y t :=
      (hy_cont t₁ ht₁_mem).eventually (Ioi_mem_nhds hgt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r, hr, hball⟩ := hnhds
    have hr_le : t₁ + r ≤ t₁ := le_csInf hS_ne fun t ht ↦ by
      by_contra hlt; push Not at hlt
      have hd : dist t t₁ < r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd ht))]
        linarith
      exact (hball hd ht.1).not_ge ht.2
    linarith
  let φ : ℝ → ℝ := fun t ↦ Real.exp (L * t) * y t
  have hφ_cont : ContinuousOn φ (Icc 0 t₁) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hy_cont.mono (Icc_subset_Ico_right ht₁_mem.2))
  have hφ_deriv : ∀ t ∈ Ioo 0 t₁, HasDerivAt φ
      (Real.exp (L * t) * (y' t + L * y t)) t := fun t ht ↦ by
    have ht_Ico : t ∈ Ico 0 T := ⟨le_of_lt ht.1, ht.2.trans ht₁_mem.2⟩
    have hy_at : HasDerivAt y (y' t) t := by
      have hd := hderiv t ht_Ico
      have hnhds : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht.1
      have hd_at : HasDerivAt γ (twSysField f uPlus uMinus α δ ε (γ t)) t :=
        hd.hasDerivAt hnhds
      have hd1 : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
        simpa [twSysField_apply] using hasDerivAt_fst_pair hd_at
      have hd2 : HasDerivAt (fun s ↦ (γ s).2)
          ((-ε * rosenauFlux α (γ t).2 + reactionG f uPlus uMinus (γ t).1) / δ) t := by
        simpa [twSysField_apply] using hasDerivAt_snd_pair hd_at
      exact (hd2.fun_add ((hh (γ t).1 (hv_mem t ht_Ico)).comp t hd1)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (L * s)) (Real.exp (L * t) * L) t := by
      simpa using ((hasDerivAt_id t).const_mul L).exp
    exact (hexp.mul hy_at).congr_deriv (by ring)
  have hφ_mono : MonotoneOn φ (Icc 0 t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) hφ_cont ?_ ?_
    · intro t ht
      exact (hφ_deriv t (interior_Icc (a := 0) (b := t₁) ▸
        ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo 0 t₁ := interior_Icc (a := 0) (b := t₁) ▸ ht
      rw [(hφ_deriv t ht').deriv]
      have ht_Ico : t ∈ Ico 0 T := ⟨le_of_lt ht'.1, ht'.2.trans ht₁_mem.2⟩
      have hlow := barrier_y_deriv_lower hα hδ hε hbarrier hh_bd (hv_mem t ht_Ico) (w := (γ t).2)
      have hy_nn : 0 ≤ y t := hy_nonneg_Icc t ⟨le_of_lt ht'.1, le_of_lt ht'.2⟩
      have habs : |(γ t).2 + h (γ t).1| = y t := abs_of_nonneg hy_nn
      change -L * |(γ t).2 + h (γ t).1| ≤ y' t at hlow
      rw [habs] at hlow
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have h0_le : φ 0 ≤ φ t₁ := hφ_mono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
  have hφ0 : 0 < φ 0 := by simp only [φ, mul_zero, Real.exp_zero, one_mul]; linarith
  have hφt₁ : φ t₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hy_t₁_le0
  linarith

/-- Any forward trajectory continuing an unstable tail from `(u_-, 0)` inside
`(u_+, u_-) × (-∞, 0)` automatically obeys the energy velocity bound
`-√(2 ∫ |g| / δ) ≤ w(t)`. -/
theorem forward_vel_ge_neg_sqrt_of_unstable_tail {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε T : ℝ}
    (hu : uPlus < uMinus) (hδ : 0 < δ) (hε : 0 ≤ ε) (_hT : 0 < T) {γ₀ γ : ℝ → ℝ × ℝ}
    (hγ₀_deriv : ∀ t ≤ (0 : ℝ),
      HasDerivWithinAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) (Iic 0) t)
    (hγ₀_lim : Tendsto γ₀ atBot (𝓝 (uMinus, 0)))
    (hγ₀_mem : ∀ t ≤ (0 : ℝ), (γ₀ t).1 ∈ Ioo uPlus uMinus ∧ (γ₀ t).2 < 0)
    (hγ_init : γ 0 = γ₀ 0)
    (hγ_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t)
    (hγ_mem : ∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo uPlus uMinus ∧ (γ t).2 < 0) :
    ∀ t ∈ Ico 0 T,
      -Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ) ≤ (γ t).2 := by
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  let G : ℝ → ℝ := fun x ↦ ∫ s in uMinus..x, reactionG f uPlus uMinus s
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (reactionG f uPlus uMinus x) x := fun x ↦
    (hg_cont.integral_hasStrictDerivAt uMinus x).hasDerivAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt
  let E₀ : ℝ → ℝ := fun t ↦ δ * (γ₀ t).2 ^ 2 / 2 - G (γ₀ t).1
  have hγ₀_cont : ContinuousOn γ₀ (Iic 0) := fun t ht ↦ (hγ₀_deriv t ht).continuousWithinAt
  have hE₀_cont : ContinuousOn E₀ (Iic 0) :=
    ((continuousOn_const.mul
      ((continuous_snd.comp_continuousOn hγ₀_cont).pow 2)).div_const 2).sub
      (hG_cont.comp_continuousOn (continuous_fst.comp_continuousOn hγ₀_cont))
  have hE₀_deriv : ∀ t ∈ Iio (0 : ℝ), HasDerivAt E₀
      (-ε * (γ₀ t).2 * rosenauFlux α (γ₀ t).2) t := fun t ht ↦ by
    have hd_at : HasDerivAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) t :=
      (hγ₀_deriv t (le_of_lt ht)).hasDerivAt (Iic_mem_nhds ht)
    have hd1 : HasDerivAt (fun s ↦ (γ₀ s).1) (γ₀ t).2 t := by
      simpa [twSysField_apply] using hasDerivAt_fst_pair hd_at
    have hd2 : HasDerivAt (fun s ↦ (γ₀ s).2)
        ((-ε * rosenauFlux α (γ₀ t).2 + reactionG f uPlus uMinus (γ₀ t).1) / δ) t := by
      simpa [twSysField_apply] using hasDerivAt_snd_pair hd_at
    have hsq : HasDerivAt (fun s ↦ δ * (γ₀ s).2 ^ 2 / 2)
        ((γ₀ t).2 * (-ε * rosenauFlux α (γ₀ t).2 + reactionG f uPlus uMinus (γ₀ t).1)) t := by
      convert (((hd2.pow 2).const_mul δ).div_const 2).congr_deriv ?_ using 1
      field_simp [hδ.ne']; ring
    have hGt : HasDerivAt (fun s ↦ G (γ₀ s).1)
        (reactionG f uPlus uMinus (γ₀ t).1 * (γ₀ t).2) t :=
      show HasDerivAt (G ∘ fun s ↦ (γ₀ s).1)
        (reactionG f uPlus uMinus (γ₀ t).1 * (γ₀ t).2) t from
        HasDerivAt.comp (h₂ := G) (h := fun s ↦ (γ₀ s).1) t (hG_deriv (γ₀ t).1) hd1
    convert hsq.sub hGt using 1
    ring
  have hE₀_anti : AntitoneOn E₀ (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hE₀_cont ?_ ?_
    · intro t ht
      exact (hE₀_deriv t (interior_Iic (a := (0 : ℝ)) ▸ ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Iio (0 : ℝ) := interior_Iic (a := (0 : ℝ)) ▸ ht
      rw [(hE₀_deriv t ht').deriv]
      have hw_neg : (γ₀ t).2 < 0 := (hγ₀_mem t (le_of_lt ht')).2
      have hrf_neg : rosenauFlux α (γ₀ t).2 < 0 := rosenauFlux_neg hw_neg
      have hprod : 0 ≤ (γ₀ t).2 * rosenauFlux α (γ₀ t).2 :=
        mul_nonneg_of_nonpos_of_nonpos hw_neg.le hrf_neg.le
      nlinarith
  have hE₀_lim : Tendsto E₀ atBot (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ δ * (γ₀ t).2 ^ 2 / 2) atBot (𝓝 (δ * 0 ^ 2 / 2)) :=
      (((continuous_snd.continuousAt.tendsto.comp hγ₀_lim).pow 2).const_mul δ).div_const 2
    have h2 : Tendsto (fun t ↦ G (γ₀ t).1) atBot (𝓝 (G uMinus)) :=
      hG_cont.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hγ₀_lim)
    simpa [E₀, G, intervalIntegral.integral_same] using h1.sub h2
  have hE₀_0 : E₀ 0 ≤ 0 := ge_of_tendsto hE₀_lim
    (eventually_atBot.mpr ⟨0, fun t ht ↦ hE₀_anti ht le_rfl ht⟩)
  intro t ht
  let E : ℝ → ℝ := fun s ↦ δ * (γ s).2 ^ 2 / 2 - G (γ s).1
  have hE_le : E t ≤ E 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_rfl
    · have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
        ((hγ_deriv s (hsub hs)).continuousWithinAt).mono fun r hr ↦ hr.1
      have hE_cont : ContinuousOn E (Icc 0 t) :=
        ((continuousOn_const.mul
          ((continuous_snd.comp_continuousOn hγ_cont).pow 2)).div_const 2).sub
          (hG_cont.comp_continuousOn (continuous_fst.comp_continuousOn hγ_cont))
      have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E (-ε * (γ s).2 * rosenauFlux α (γ s).2) s :=
        fun s hs ↦ by
          have hd_at : HasDerivAt γ (twSysField f uPlus uMinus α δ ε (γ s)) s :=
            (hγ_deriv s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).hasDerivAt (Ici_mem_nhds hs.1)
          have hd1 : HasDerivAt (fun r ↦ (γ r).1) (γ s).2 s := by
            simpa [twSysField_apply] using hasDerivAt_fst_pair hd_at
          have hd2 : HasDerivAt (fun r ↦ (γ r).2)
              ((-ε * rosenauFlux α (γ s).2 + reactionG f uPlus uMinus (γ s).1) / δ) s := by
            simpa [twSysField_apply] using hasDerivAt_snd_pair hd_at
          have hsq : HasDerivAt (fun r ↦ δ * (γ r).2 ^ 2 / 2)
              ((γ s).2 * (-ε * rosenauFlux α (γ s).2 + reactionG f uPlus uMinus (γ s).1)) s := by
            convert (((hd2.pow 2).const_mul δ).div_const 2).congr_deriv ?_ using 1
            field_simp [hδ.ne']; ring
          have hGs : HasDerivAt (fun r ↦ G (γ r).1)
              (reactionG f uPlus uMinus (γ s).1 * (γ s).2) s :=
            show HasDerivAt (G ∘ fun r ↦ (γ r).1)
              (reactionG f uPlus uMinus (γ s).1 * (γ s).2) s from
              HasDerivAt.comp (h₂ := G) (h := fun r ↦ (γ r).1) s (hG_deriv (γ s).1) hd1
          convert hsq.sub hGs using 1
          ring
      have hE_anti : AntitoneOn E (Icc 0 t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hE_cont ?_ ?_
        · intro s hs
          have hs' : s ∈ Ioo 0 t := interior_Icc (a := 0) (b := t) ▸ hs
          exact (hE_deriv s hs').differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Ioo 0 t := interior_Icc (a := 0) (b := t) ▸ hs
          rw [(hE_deriv s hs').deriv]
          have hw_neg : (γ s).2 < 0 := (hγ_mem s (hsub ⟨le_of_lt hs'.1, le_of_lt hs'.2⟩)).2
          have hrf_neg : rosenauFlux α (γ s).2 < 0 := rosenauFlux_neg hw_neg
          have hprod : 0 ≤ (γ s).2 * rosenauFlux α (γ s).2 :=
            mul_nonneg_of_nonpos_of_nonpos hw_neg.le hrf_neg.le
          nlinarith
      exact hE_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  have hE_nonpos : E t ≤ 0 := hE_le.trans (by simpa [E, E₀, hγ_init] using hE₀_0)
  have hvt : (γ t).1 ∈ Ioo uPlus uMinus := (hγ_mem t ht).1
  have hG_eq : G (γ t).1 = ∫ s in (γ t).1..uMinus, |reactionG f uPlus uMinus s| := by
    dsimp only [G]
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hvt.2.le] at hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp
    · have hs' : s ∈ Ioo uPlus uMinus := ⟨hvt.1.trans_le hs.1, hs_lt⟩
      rw [abs_of_neg (reactionG_neg_on_Ioo hf hf_pos hu hs')]
  have hint_le : ∫ s in (γ t).1..uMinus, |reactionG f uPlus uMinus s| ≤
      ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.abs.intervalIntegrable uPlus (γ t).1)
      (hg_cont.abs.intervalIntegrable (γ t).1 uMinus)]
    have hnn : 0 ≤ ∫ s in uPlus..(γ t).1, |reactionG f uPlus uMinus s| :=
      intervalIntegral.integral_nonneg hvt.1.le fun _ _ ↦ abs_nonneg _
    linarith
  have hsq_le : (-(γ t).2) ^ 2 ≤
      2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ := by
    have h1 : δ * (γ t).2 ^ 2 / 2 ≤ ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| := by
      dsimp only [E] at hE_nonpos; linarith
    rw [neg_sq, le_div_iff₀ hδ]
    linarith
  have hrt := Real.le_sqrt_of_sq_le hsq_le
  linarith

theorem exists_monotoneTW_sol_of_compact_trapping {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε)
    {γ₀ : ℝ → ℝ × ℝ}
    (hγ₀_deriv : ∀ t ≤ (0 : ℝ),
      HasDerivWithinAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) (Iic 0) t)
    (hγ₀_lim : Tendsto γ₀ atBot (𝓝 (uMinus, 0)))
    (hγ₀_mem : ∀ t ≤ (0 : ℝ), (γ₀ t).1 ∈ Ioo uPlus uMinus ∧ (γ₀ t).2 < 0)
    (htrap : ∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), 0 < T → γ 0 = γ₀ 0 →
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t) →
      (∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo uPlus uMinus ∧ (γ t).2 < 0) →
      Tendsto (fun t ↦ (γ t).1) (𝓝[<] T) (𝓝 uPlus) →
      Tendsto (fun t ↦ (γ t).2) (𝓝[<] T) (𝓝 0)) :
    ∃ v : ℝ → ℝ, IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v ∧
      v 0 = (γ₀ 0).1 ∧ deriv v 0 = (γ₀ 0).2 ∧
      ∀ t ≥ 0,
        -Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ) ≤ deriv v t := by
  have hγ₀_init : (γ₀ 0).1 ∈ Ioo uPlus uMinus ∧ (γ₀ 0).2 < 0 := hγ₀_mem 0 le_rfl
  set M₀ : ℝ := Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ)
  set M : ℝ := M₀ + 1
  have hM : 0 < M := by positivity
  set K : Set (ℝ × ℝ) := Icc uPlus uMinus ×ˢ Icc (-M) 0
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hV_c1 : ContDiffOn ℝ 1 (twSysField f uPlus uMinus α δ ε) univ :=
    ((contDiff_twSysField hf uPlus uMinus α δ ε).of_le (by norm_num)).contDiffOn
  have hlip := locallyLipschitzOn_twSysField hf uPlus uMinus α δ ε
  have h_forward_Ioo : ∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), 0 < T → γ 0 = γ₀ 0 →
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo uPlus uMinus ∧ (γ t).2 < 0 := by
    intro T γ hT hγ_init hγ_d
    have hγ_cont : ContinuousOn γ (Ico 0 T) := fun t ht ↦
      ((hγ_d t ht).continuousWithinAt).mono fun s hs ↦ hs.1
    by_contra hexit
    simp only [not_forall] at hexit
    obtain ⟨t_bad, ht_bad, hbad⟩ := hexit
    let S : Set ℝ := {t ∈ Ico 0 T | ¬ ((γ t).1 ∈ Ioo uPlus uMinus ∧ (γ t).2 < 0)}
    have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, hbad⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    set t₁ : ℝ := sInf S
    have ht₁_le : t₁ ≤ t_bad := csInf_le hS_bdd ⟨ht_bad, hbad⟩
    have ht₁_nonneg : 0 ≤ t₁ := le_csInf hS_ne fun t ht ↦ ht.1.1
    have ht₁_mem : t₁ ∈ Ico 0 T := ⟨ht₁_nonneg, ht₁_le.trans_lt ht_bad.2⟩
    have hopen : IsOpen (Ioo uPlus uMinus ×ˢ Iio (0 : ℝ)) := isOpen_Ioo.prod isOpen_Iio
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nonneg fun heq ↦ by
      have hmem0 : γ 0 ∈ Ioo uPlus uMinus ×ˢ Iio (0 : ℝ) := by
        simpa [hγ_init] using hγ₀_init
      have hnhds : ∀ᶠ t in 𝓝[Ico 0 T] 0, γ t ∈ Ioo uPlus uMinus ×ˢ Iio (0 : ℝ) :=
        (hγ_cont 0 ⟨le_rfl, hT⟩).eventually (hopen.mem_nhds hmem0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
      obtain ⟨r, hr, hball⟩ := hnhds
      have hr_le : min r T ≤ t₁ := le_csInf hS_ne fun t ht ↦ by
        by_contra hlt; push Not at hlt
        have hd : dist t 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]
          exact hlt.trans_le (min_le_left r T)
        exact ht.2 (hball hd ht.1)
      linarith [lt_min hr hT]
    have hbefore : ∀ t ∈ Ico 0 t₁, (γ t).1 ∈ Ioo uPlus uMinus ∧ (γ t).2 < 0 := fun t ht ↦ by
      by_contra hnb
      exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans ht₁_mem.2⟩, hnb⟩)
    have hv_anti : StrictAntiOn (fun t ↦ (γ t).1) (Icc 0 t₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
        ((continuous_fst.comp_continuousOn hγ_cont).mono (Icc_subset_Ico_right ht₁_mem.2)) ?_
      intro t ht
      have ht' : t ∈ Ioo 0 t₁ := interior_Icc (a := 0) (b := t₁) ▸ ht
      have hd_at := (hγ_d t ⟨le_of_lt ht'.1, ht'.2.trans ht₁_mem.2⟩).hasDerivAt
        (Ici_mem_nhds ht'.1)
      have hd1 : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
        simpa [twSysField_apply] using hasDerivAt_fst_pair hd_at
      rw [hd1.deriv]
      exact (hbefore t ⟨le_of_lt ht'.1, ht'.2⟩).2
    have hv_lt_uMinus : (γ t₁).1 < uMinus :=
      (hv_anti ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos).trans
        (by simpa [hγ_init] using hγ₀_init.1.2)
    have hv_ge_uPlus : uPlus ≤ (γ t₁).1 := by
      have hcont1 := (continuous_fst.comp_continuousOn hγ_cont) t₁ ht₁_mem
      exact ge_of_tendsto (hcont1.tendsto.mono_left (nhdsWithin_le_of_mem
          (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
            fun s hs ↦ ⟨le_of_lt hs.1, hs.2.trans ht₁_mem.2⟩)))
        (eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos)
          fun s hs ↦ (hbefore s ⟨le_of_lt hs.1, hs.2⟩).1.1.le)
    have hw_le0 : (γ t₁).2 ≤ 0 := by
      have hcont2 := (continuous_snd.comp_continuousOn hγ_cont) t₁ ht₁_mem
      exact le_of_tendsto (hcont2.tendsto.mono_left (nhdsWithin_le_of_mem
          (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
            fun s hs ↦ ⟨le_of_lt hs.1, hs.2.trans ht₁_mem.2⟩)))
        (eventually_of_mem (Ioo_mem_nhdsLT ht₁_pos)
          fun s hs ↦ (hbefore s ⟨le_of_lt hs.1, hs.2⟩).2.le)
    have hbad_t₁ : ¬ ((γ t₁).1 ∈ Ioo uPlus uMinus ∧ (γ t₁).2 < 0) := by
      by_contra hok
      have hnhds : ∀ᶠ t in 𝓝[Ico 0 T] t₁, γ t ∈ Ioo uPlus uMinus ×ˢ Iio (0 : ℝ) :=
        (hγ_cont t₁ ht₁_mem).eventually (hopen.mem_nhds hok)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
      obtain ⟨r, hr, hball⟩ := hnhds
      have hr_le : t₁ + r ≤ t₁ := le_csInf hS_ne fun t ht ↦ by
        by_contra hlt; push Not at hlt
        have hd : dist t t₁ < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd ht))]
          linarith
        exact ht.2 (hball hd ht.1)
      linarith
    have hleft_eq : (γ t₁).1 = uPlus := by
      by_contra hne
      have hv_Ioo : (γ t₁).1 ∈ Ioo uPlus uMinus :=
        ⟨lt_of_le_of_ne hv_ge_uPlus (Ne.symm hne), hv_lt_uMinus⟩
      have hw_eq0 : (γ t₁).2 = 0 := by
        rcases lt_or_eq_of_le hw_le0 with hlt | heq
        · exact absurd ⟨hv_Ioo, hlt⟩ hbad_t₁
        · exact heq
      have hdw_at : HasDerivAt (fun s ↦ (γ s).2)
          (reactionG f uPlus uMinus (γ t₁).1 / δ) t₁ := by
        have hd_at := (hγ_d t₁ ht₁_mem).hasDerivAt (Ici_mem_nhds ht₁_pos)
        simpa [twSysField_apply, hw_eq0, rosenauFlux_apply] using hasDerivAt_snd_pair hd_at
      have hdw_neg : reactionG f uPlus uMinus (γ t₁).1 / δ < 0 :=
        div_neg_of_neg_of_pos (reactionG_neg_on_Ioo hf hf_pos hu hv_Ioo) hδ
      have hslope : Tendsto (slope (fun s ↦ (γ s).2) t₁) (𝓝[<] t₁)
          (𝓝 (reactionG f uPlus uMinus (γ t₁).1 / δ)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdw_at).mono_left
          (nhdsWithin_mono t₁ fun s hs ↦ ne_of_lt hs)
      obtain ⟨s, hss, hs_lt⟩ := ((hslope.eventually (Iio_mem_nhds hdw_neg)).and
        (Ioo_mem_nhdsLT ht₁_pos)).exists
      have hquot : ((γ s).2 - 0) / (s - t₁) < 0 := by
        simpa [slope_def_field, hw_eq0] using hss
      have hpos : 0 < (γ s).2 := by
        have hsub : s - t₁ < 0 := sub_neg.mpr hs_lt.2
        exact (div_neg_iff.mp hquot).elim (fun h ↦ by linarith [h.2, hsub])
          (fun h ↦ by linarith [h.1])
      exact hpos.not_gt (hbefore s ⟨le_of_lt hs_lt.1, hs_lt.2⟩).2
    have hlim1 : Tendsto (fun t ↦ (γ t).1) (𝓝[<] t₁) (𝓝 uPlus) := by
      rw [← hleft_eq]
      have hc := (continuous_fst.comp_continuousOn hγ_cont) t₁ ht₁_mem
      exact hc.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
        fun s hs ↦ ⟨le_of_lt hs.1, hs.2.trans ht₁_mem.2⟩))
    have hlim2 : Tendsto (fun t ↦ (γ t).2) (𝓝[<] t₁) (𝓝 0) :=
      htrap t₁ γ ht₁_pos hγ_init (fun t ht ↦ hγ_d t ⟨ht.1, ht.2.trans ht₁_mem.2⟩) hbefore hlim1
    have hw_eq0 : (γ t₁).2 = 0 := by
      have hc := (continuous_snd.comp_continuousOn hγ_cont) t₁ ht₁_mem
      have hc' := hc.tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
          fun s hs ↦ ⟨le_of_lt hs.1, hs.2.trans ht₁_mem.2⟩))
      exact tendsto_nhds_unique hc' hlim2
    have hsol1 : ODE.IsLocalODESolIcc (twSysField f uPlus uMinus α δ ε) univ 0 t₁ γ := by
      refine ⟨ht₁_pos.le, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      exact (hγ_d t ⟨ht.1, ht.2.trans_lt ht₁_mem.2⟩).mono fun s hs ↦ hs.1
    have hsol2 : ODE.IsLocalODESolIcc (twSysField f uPlus uMinus α δ ε) univ 0 t₁
        (fun _ ↦ (uPlus, 0)) :=
      ⟨ht₁_pos.le, fun _ _ ↦ mem_univ _, fun t _ ↦ by
        rw [twSysField_uPlus uPlus uMinus α δ ε hu.ne]
        exact hasDerivWithinAt_const t (Icc 0 t₁) (uPlus, 0)⟩
    have heq_on := ODE.eqOn_Icc_of_locallyLipschitzOn_right hlip hsol1 hsol2
      (Prod.ext hleft_eq hw_eq0)
    have h0_eq : γ 0 = (uPlus, 0) := heq_on ⟨le_rfl, ht₁_pos.le⟩
    have hv0_gt : uPlus < (γ 0).1 := by simpa [hγ_init] using hγ₀_init.1.1
    linarith [congrArg Prod.fst h0_eq]
  have htrap_K : ∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), 0 < T → γ 0 = γ₀ 0 →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (ℝ × ℝ)) ∧
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ hT hγ_init hγ_sol
    have hγ_d : ∀ t ∈ Ico 0 T,
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t :=
      fun t ht ↦ (hγ_sol t ht).2
    have h_in_Ioo := h_forward_Ioo T γ hT hγ_init hγ_d
    have hbd := forward_vel_ge_neg_sqrt_of_unstable_tail hf hf_pos hu hδ hε hT
      hγ₀_deriv hγ₀_lim hγ₀_mem hγ_init hγ_d h_in_Ioo
    intro t ht
    have hmem := h_in_Ioo t ht
    exact ⟨⟨hmem.1.1.le, hmem.1.2.le⟩, by linarith [hbd t ht], hmem.2.le⟩
  obtain ⟨γ₁, hγ₁_0, hγ₁_sol, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ hV_c1 (mem_univ (γ₀ 0)) hK (subset_univ K) htrap_K
  let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ 0 then γ₀ t else γ₁ t
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (twSysField f uPlus uMinus α δ ε (γ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : γ =ᶠ[𝓝 t] γ₀ :=
        eventually_of_mem (Iic_mem_nhds ht) fun s hs ↦ by
          dsimp only [γ]; rw [ite_eq_left (show s ≤ 0 from hs)]
      have hγ_eq : γ t = γ₀ t := by dsimp only [γ]; rw [ite_eq_left (le_of_lt ht)]
      rw [hγ_eq]
      exact ((hγ₀_deriv t (le_of_lt ht)).hasDerivAt (Iic_mem_nhds ht)).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ 0)) (Iic 0) 0 := by
        have h1 : γ =ᶠ[𝓝[Iic 0] 0] γ₀ :=
          eventually_nhdsWithin_of_forall fun s hs ↦ by
            dsimp only [γ]; rw [ite_eq_left (show s ≤ 0 from hs)]
        have h0 : γ 0 = γ₀ 0 := by dsimp only [γ]; rw [ite_eq_left le_rfl]
        rw [h0]
        exact (hγ₀_deriv 0 le_rfl).congr_of_eventuallyEq h1 h0
      have hright : HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ 0)) (Ici 0) 0 := by
        have h1 : γ =ᶠ[𝓝[Ici 0] 0] γ₁ := eventually_nhdsWithin_of_forall fun s hs ↦ by
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with rfl | hs_pos
          · dsimp only [γ]; rw [ite_eq_left le_rfl, hγ₁_0]
          · dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hs_pos)]
        have h0 : γ 0 = γ₁ 0 := by dsimp only [γ]; rw [ite_eq_left le_rfl, hγ₁_0]
        rw [h0]
        exact ((hγ₁_sol 0 le_rfl).2.2.hasDerivWithinAt).congr_of_eventuallyEq h1 h0
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · have hev : γ =ᶠ[𝓝 t] γ₁ :=
        eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
          dsimp only [γ]; rw [ite_eq_right (not_le_of_gt (show (0 : ℝ) < s from hs))]
      have hγ_eq : γ t = γ₁ t := by dsimp only [γ]; rw [ite_eq_right (not_le_of_gt ht)]
      rw [hγ_eq]
      exact (hγ₁_sol t (le_of_lt ht)).2.2.congr_of_eventuallyEq hev
  let v : ℝ → ℝ := fun t ↦ (γ t).1
  let w : ℝ → ℝ := fun t ↦ (γ t).2
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (w t) t := fun t ↦ by
    simpa [v, w, twSysField_apply] using hasDerivAt_fst_pair (hγ_deriv t)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w
      ((-ε * rosenauFlux α (w t) + reactionG f uPlus uMinus (v t)) / δ) t := fun t ↦ by
    simpa [v, w, twSysField_apply] using hasDerivAt_snd_pair (hγ_deriv t)
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv_deriv t).continuousAt
  have hdv_eq : deriv v = w := funext fun t ↦ (hv_deriv t).deriv
  have hdw_eq : deriv w = fun t ↦ (-ε * rosenauFlux α (w t) + reactionG f uPlus uMinus (v t)) / δ :=
    funext fun t ↦ (hw_deriv t).deriv
  have hw_c1 : ContDiff ℝ 1 w := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hw_deriv t).differentiableAt, by simp, ?_⟩
    rw [hdw_eq]
    exact contDiff_zero.mpr (((((contDiff_rosenauFlux α).continuous.comp hw_cont).const_mul
      (-ε)).add ((contDiff_reactionG hf uPlus uMinus).continuous.comp hv_cont)).div_const δ)
  have hv_c2 : ContDiff ℝ 2 v := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, by simp, ?_⟩
    rwa [hdv_eq]
  have hγ₁_in_Ioo : ∀ t ≥ (0 : ℝ), (γ₁ t).1 ∈ Ioo uPlus uMinus ∧ (γ₁ t).2 < 0 := fun t ht ↦
    h_forward_Ioo (t + 1) γ₁ (by linarith) hγ₁_0
      (fun s hs ↦ (hγ₁_sol s hs.1).2.2.hasDerivWithinAt) t ⟨ht, by linarith⟩
  have hγ₁_bd : ∀ t ≥ (0 : ℝ), -M₀ ≤ (γ₁ t).2 := fun t ht ↦
    forward_vel_ge_neg_sqrt_of_unstable_tail hf hf_pos hu hδ hε (by linarith : 0 < t + 1)
      hγ₀_deriv hγ₀_lim hγ₀_mem hγ₁_0 (fun s hs ↦ (hγ₁_sol s hs.1).2.2.hasDerivWithinAt)
      (fun s hs ↦ hγ₁_in_Ioo s hs.1) t ⟨ht, by linarith⟩
  have hvw_mem : ∀ t : ℝ, v t ∈ Ioo uPlus uMinus ∧ w t < 0 := fun t ↦ by
    by_cases ht : t ≤ 0
    · simpa [v, w, γ, ht] using hγ₀_mem t ht
    · have ht0 : 0 ≤ t := (not_le.mp ht).le
      simpa [v, w, γ, ht] using hγ₁_in_Ioo t ht0
  have hv_anti : Antitone v :=
    antitone_of_deriv_nonpos (fun t ↦ (hv_deriv t).differentiableAt) fun t ↦ by
      rw [hdv_eq]; exact (hvw_mem t).2.le
  have hv_atBot : Tendsto v atBot (𝓝 uMinus) := by
    have hev : v =ᶠ[atBot] fun t ↦ (γ₀ t).1 :=
      eventually_atBot.mpr ⟨0, fun t ht ↦ by dsimp only [v, γ]; rw [ite_eq_left ht]⟩
    exact (continuous_fst.continuousAt.tendsto.comp hγ₀_lim).congr' hev.symm
  let L : ℝ := ⨅ t : ℝ, v t
  have hv_bdd : BddBelow (Set.range v) := ⟨uPlus, fun _ ⟨t, ht⟩ ↦ ht ▸ (hvw_mem t).1.1.le⟩
  have hv_lim_L : Tendsto v atTop (𝓝 L) := tendsto_atTop_ciInf hv_anti hv_bdd
  have hL_ge : uPlus ≤ L := le_ciInf fun t ↦ (hvw_mem t).1.1.le
  have hL_lt : L < uMinus := (ciInf_le hv_bdd 0).trans_lt (hvw_mem 0).1.2
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    obtain ⟨uBar, ⟨-, -, -, -, hmin, hS⟩, -⟩ := exists_unique_minimizer_reactionG hf hf_pos hu
    set S : ℝ := maxNegG f uPlus uMinus
    have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
    set M_d : ℝ := (ε * M₀ + S) / δ
    have hMd : 0 < M_d := div_pos (by positivity) hδ
    refine tendsto_deriv_atTop_zero_of_eventually_bounded_deriv (A := 0) hMd hv_lim_L hv_deriv
      (fun t ↦ (hvw_mem t).2) (fun t ↦ (hw_deriv t).differentiableAt) fun ζ hζ ↦ ?_
    have hw_neg : w ζ < 0 := (hvw_mem ζ).2
    have hw_bd_ζ : -M₀ ≤ w ζ := by
      rcases eq_or_lt_of_le hζ with rfl | hpos
      · have h0 : w 0 = (γ₁ 0).2 := by dsimp only [w, γ]; rw [ite_eq_left le_rfl, hγ₁_0]
        rw [h0]; exact hγ₁_bd 0 le_rfl
      · have hpos' : w ζ = (γ₁ ζ).2 := by
          dsimp only [w, γ]; rw [ite_eq_right (not_le_of_gt hpos)]
        rw [hpos']; exact hγ₁_bd ζ (le_of_lt hpos)
    have hw_abs : |w ζ| ≤ M₀ := by rw [abs_of_neg hw_neg]; linarith
    have hg_abs : |reactionG f uPlus uMinus (v ζ)| ≤ S := by
      have hneg := reactionG_neg_on_Ioo hf hf_pos hu (hvw_mem ζ).1
      rw [abs_of_neg hneg]
      have hm := hmin (v ζ) ⟨(hvw_mem ζ).1.1.le, (hvw_mem ζ).1.2.le⟩
      linarith [hS]
    have hr_abs : |rosenauFlux α (w ζ)| ≤ M₀ := (abs_rosenauFlux_le_abs hα _).trans hw_abs
    rw [hdw_eq, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    calc |-ε * rosenauFlux α (w ζ) + reactionG f uPlus uMinus (v ζ)|
        ≤ |-ε * rosenauFlux α (w ζ)| + |reactionG f uPlus uMinus (v ζ)| := abs_add_le _ _
      _ = ε * |rosenauFlux α (w ζ)| + |reactionG f uPlus uMinus (v ζ)| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hε]
      _ ≤ ε * M₀ + S := by gcongr
  have hL_eq : L = uPlus := by
    by_contra hne
    have hL_Ioo : L ∈ Ioo uPlus uMinus := ⟨lt_of_le_of_ne hL_ge (Ne.symm hne), hL_lt⟩
    set gL : ℝ := reactionG f uPlus uMinus L / δ
    have hgL_neg : gL < 0 := div_neg_of_neg_of_pos (reactionG_neg_on_Ioo hf hf_pos hu hL_Ioo) hδ
    have hdw_lim : Tendsto (deriv w) atTop (𝓝 gL) := by
      rw [hdw_eq]
      have h1 : Tendsto (fun t ↦ -ε * rosenauFlux α (w t)) atTop (𝓝 0) := by
        have hrf := (differentiable_rosenauFlux α).continuous.continuousAt.tendsto.comp hw_lim
        have hrf0 : rosenauFlux α 0 = 0 := by simp [rosenauFlux_apply]
        simpa [hrf0] using (tendsto_const_nhds (x := -ε)).mul hrf
      have h2 : Tendsto (fun t ↦ reactionG f uPlus uMinus (v t)) atTop
          (𝓝 (reactionG f uPlus uMinus L)) :=
        (contDiff_reactionG hf uPlus uMinus).continuous.continuousAt.tendsto.comp hv_lim_L
      simpa [gL] using (h1.add h2).div_const δ
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((hdw_lim.eventually (Iio_mem_nhds (by linarith : gL < gL / 2))).and (eventually_ge_atTop 1))
    set Δ : ℝ := (2 * (w T₀ + M₀ + 1)) / (-gL)
    have hwT₀_ge : -M₀ ≤ w T₀ := by
      have hpos : 0 < T₀ := by linarith [(hT₀ T₀ le_rfl).2]
      have hwT : w T₀ = (γ₁ T₀).2 := by
        dsimp only [w, γ]; rw [ite_eq_right (not_le_of_gt hpos)]
      rw [hwT]; exact hγ₁_bd T₀ (le_of_lt hpos)
    have hΔ_pos : 0 < Δ := div_pos (by linarith) (by linarith)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope w (deriv w)
      (lt_add_of_pos_right T₀ hΔ_pos) hw_cont.continuousOn
      fun x _ ↦ by rw [hdw_eq]; exact hw_deriv x
    have hdw_le : deriv w ξ ≤ gL / 2 := (hT₀ ξ hξ_mem.1.le).1.le
    have hw_lt : w (T₀ + Δ) < -M₀ := by
      have hsub : T₀ + Δ - T₀ = Δ := by ring
      have h1 : w (T₀ + Δ) - w T₀ ≤ (gL / 2) * Δ := by
        rw [hξ_eq, hsub, div_le_iff₀ hΔ_pos] at hdw_le
        exact hdw_le
      have h2 : (gL / 2) * Δ = -(w T₀ + M₀ + 1) := by
        dsimp only [Δ]; field_simp [hgL_neg.ne]
      linarith
    have hpos : 0 < T₀ + Δ := by linarith [(hT₀ T₀ le_rfl).2]
    have hge : -M₀ ≤ w (T₀ + Δ) := by
      have hwT' : w (T₀ + Δ) = (γ₁ (T₀ + Δ)).2 := by
        dsimp only [w, γ]; rw [ite_eq_right (not_le_of_gt hpos)]
      rw [hwT']; exact hγ₁_bd (T₀ + Δ) (le_of_lt hpos)
    linarith
  have hv_atTop : Tendsto v atTop (𝓝 uPlus) := hL_eq ▸ hv_lim_L
  have hode : ∀ ζ : ℝ, -ε * deriv v ζ / (1 + deriv v ζ ^ 2) ^ α =
      δ * deriv (deriv v) ζ - reactionG f uPlus uMinus (v ζ) := fun ζ ↦ by
    have h1 : deriv (deriv v) ζ =
        (-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ := by
      rw [hdv_eq, hdw_eq]
    rw [rosenauFlux_apply] at h1
    field_simp [hδ.ne'] at h1 ⊢
    linarith
  refine ⟨v, isMonotoneTravellingWaveSol_iff.mpr ⟨hv_c2, hv_anti, hv_atBot, hv_atTop, hode⟩,
    by dsimp only [v, γ]; rw [ite_eq_left le_rfl], ?_, ?_⟩
  · rw [hdv_eq]; dsimp only [w, γ]; rw [ite_eq_left le_rfl]
  · intro t ht
    rw [hdv_eq]
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have hw0 : w 0 = (γ₁ 0).2 := by dsimp only [w, γ]; rw [ite_eq_left le_rfl, hγ₁_0]
      rw [hw0]; exact hγ₁_bd 0 le_rfl
    · have hwt : w t = (γ₁ t).2 := by dsimp only [w, γ]; rw [ite_eq_right (not_le_of_gt hpos)]
      rw [hwt]; exact hγ₁_bd t (le_of_lt hpos)

theorem exists_monotoneTW_of_compact_trapping {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε)
    {γ₀ : ℝ → ℝ × ℝ}
    (hγ₀_deriv : ∀ t ≤ (0 : ℝ),
      HasDerivWithinAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) (Iic 0) t)
    (hγ₀_lim : Tendsto γ₀ atBot (𝓝 (uMinus, 0)))
    (hγ₀_mem : ∀ t ≤ (0 : ℝ), (γ₀ t).1 ∈ Ioo uPlus uMinus ∧ (γ₀ t).2 < 0)
    (htrap : ∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), 0 < T → γ 0 = γ₀ 0 →
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt γ (twSysField f uPlus uMinus α δ ε (γ t)) (Ici 0) t) →
      (∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo uPlus uMinus ∧ (γ t).2 < 0) →
      Tendsto (fun t ↦ (γ t).1) (𝓝[<] T) (𝓝 uPlus) →
      Tendsto (fun t ↦ (γ t).2) (𝓝[<] T) (𝓝 0)) :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε :=
  let ⟨v, hv, _⟩ := exists_monotoneTW_sol_of_compact_trapping hf hf_pos hu hα hδ hε
    hγ₀_deriv hγ₀_lim hγ₀_mem htrap
  isMonotoneTravellingWave_iff.mpr ⟨v, hv⟩

/-- A `C^1` upper barrier `w = -h(v)` on `(u_+, v_R)` starting above `(γ₀ 0)` yields a monotone
travelling wave. -/
theorem exists_monotoneTW_of_barrier {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε vR M_h : ℝ}
    (hu : uPlus < uMinus) (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε)
    {γ₀ : ℝ → ℝ × ℝ}
    (hγ₀_deriv : ∀ t ≤ (0 : ℝ),
      HasDerivWithinAt γ₀ (twSysField f uPlus uMinus α δ ε (γ₀ t)) (Iic 0) t)
    (hγ₀_lim : Tendsto γ₀ atBot (𝓝 (uMinus, 0)))
    (hγ₀_mem : ∀ t ≤ (0 : ℝ), (γ₀ t).1 ∈ Ioo uPlus uMinus ∧ (γ₀ t).2 < 0)
    (hvR : (γ₀ 0).1 < vR ∧ vR ≤ uMinus) {h h' : ℝ → ℝ}
    (hh : ∀ x ∈ Ioo uPlus vR, HasDerivAt h (h' x) x)
    (hh_cont : ContinuousWithinAt h (Ici uPlus) uPlus) (hh0 : h uPlus = 0)
    (hh_bd : ∀ x ∈ Ioo uPlus vR, |h' x| ≤ M_h)
    (hbarrier : ∀ x ∈ Ioo uPlus vR,
      δ * h' x * h x - reactionG f uPlus uMinus x ≤ ε * rosenauFlux α (h x))
    (hinit : -h (γ₀ 0).1 ≤ (γ₀ 0).2) :
    IsMonotoneTravellingWave f uPlus uMinus α δ ε := by
  refine exists_monotoneTW_of_compact_trapping hf hf_pos hu hα hδ hε hγ₀_deriv hγ₀_lim hγ₀_mem ?_
  intro T γ hT hγ_init hγ_d hγ_mem hlim1
  have hv_mem : ∀ t ∈ Ico 0 T, (γ t).1 ∈ Ioo uPlus vR := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hcont : ContinuousOn (fun s ↦ (γ s).1) (Icc 0 t) := fun s hs ↦
      (hasDerivWithinAt_fst_pair
        ((hγ_d s (hsub hs)).mono Icc_subset_Ici_self)).continuousWithinAt
    have hanti : AntitoneOn (fun s ↦ (γ s).1) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont ?_ ?_
      · intro s hs
        have hs' : s ∈ Ioo 0 t := interior_Icc (a := 0) (b := t) ▸ hs
        have hd_at := (hγ_d s (hsub ⟨le_of_lt hs'.1, le_of_lt hs'.2⟩)).hasDerivAt
          (Ici_mem_nhds hs'.1)
        exact (hasDerivAt_fst_pair hd_at).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Ioo 0 t := interior_Icc (a := 0) (b := t) ▸ hs
        have hd_at := (hγ_d s (hsub ⟨le_of_lt hs'.1, le_of_lt hs'.2⟩)).hasDerivAt
          (Ici_mem_nhds hs'.1)
        have hd1 : HasDerivAt (fun r ↦ (γ r).1) (γ s).2 s := by
          simpa [twSysField_apply] using hasDerivAt_fst_pair hd_at
        rw [hd1.deriv]
        exact (hγ_mem s (hsub ⟨le_of_lt hs'.1, le_of_lt hs'.2⟩)).2.le
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact ⟨(hγ_mem 0 ⟨le_rfl, hT⟩).1.1, by simpa [hγ_init] using hvR.1⟩
    · have hle : (γ t).1 ≤ (γ 0).1 := hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      exact ⟨(hγ_mem t ht).1.1, hle.trans_lt (by simpa [hγ_init] using hvR.1)⟩
  have hge := trap_above_barrier hα hδ hε hT hh hh_bd hbarrier hγ_d hv_mem
    (by simpa [hγ_init] using hinit)
  have hlow_lim : Tendsto (fun t ↦ -h (γ t).1) (𝓝[<] T) (𝓝 0) := by
    have ht_nhds : Tendsto (fun t ↦ (γ t).1) (𝓝[<] T) (𝓝[Ici uPlus] uPlus) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim1,
        eventually_of_mem (Ioo_mem_nhdsLT hT)
          fun t ht ↦ (hγ_mem t ⟨le_of_lt ht.1, ht.2⟩).1.1.le⟩
    simpa [hh0] using (hh_cont.tendsto.comp ht_nhds).neg
  have h_ev : ∀ᶠ t in 𝓝[<] T, -h (γ t).1 ≤ (γ t).2 ∧ (γ t).2 ≤ 0 :=
    eventually_of_mem (Ioo_mem_nhdsLT hT)
      fun t ht ↦ ⟨hge t ⟨le_of_lt ht.1, ht.2⟩, (hγ_mem t ⟨le_of_lt ht.1, ht.2⟩).2.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

end BarrierTrapping

end Papers.arxiv_2408_14631

end
