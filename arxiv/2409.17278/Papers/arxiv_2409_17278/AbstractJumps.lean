module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17278.AbstractFinalSize
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.Monotone

/-!
# Differentiability, Jump Discontinuities, and Threshold Criteria for the Final-Size Curve

This module formalizes the differentiability and jump-discontinuity analysis for the abstract
final-size equation $z(x) = F(z(x)) + x$ in Joan Ponce and Horst R. Thieme, *"A
Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
application to Covid-19)"* (`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations

- `strictMonoOn_excessMap_Icc`, `finalSizeCurve_comp_excessMap_of_le`,
  `continuousOn_finalSizeCurve_Icc_excessMap`, `hasDerivWithinAt_finalSizeCurve_Ico`,
  `hasDerivAt_finalSizeCurve_Ioo`: local strict monotonicity of $E$, local inverse identity,
  continuity, and derivative formula $z'(x) = (1 - F'(z(x)))^{-1}$ when $F' < 1$ on $[0, b)$.
- `sol_nojumps_app`, `sol_nojumps_of_R_lt_inv_sup_deriv`: global absence of jumps, two-sided
  invertibility, and differential equation $z'(x) = (E'(z(x)))^{-1} = (1 - F'(z(x)))^{-1}$ when
  $F' < 1$ on $[0, \infty)$.
- `sol_jumps01`, `remark_sol_jumps01_printed_false`, `remark_sol_jumps01_repaired`: jump
  location $x_1 = \max E([0, z_2])$ and post-jump lower bound $z_3$ when $E(z_2) < E(z_1)$,
  together with the direction note and sharp threshold repair for $F = \mathcal{R}_\diamond
  \tilde F$.
- `sol_jumps`, `point_discon`: existence and variational characterization of a jump in $[0, z_2)$
  whenever $F'(z_2) > 1$ at some $z_2 > 0$.
- `threshold_jumps_lt_one`, `threshold_jumps_gt_one`: threshold role of $\mathcal{T} = \sup_{y \ge
  0} F'(y)$ separating smooth invertibility ($\mathcal{T} < 1$) from jump discontinuities
  ($\mathcal{T} > 1$).
- `sol_jumps02`, `sol_jumps02_rare_iff`: jump discontinuity caused by a flat plateau of an
  increasing excess map $E$ and its affine kernel characterization.

## Source correspondence

- `main.tex`, Subsection `subsec:abs-jumps`: `(eq:discon)`,
  `re:sol-nojumps-app` (`(eq:final-size-curve-der)`), `re:sol-jumps01` (`(eq:jump-point)`),
  `re:sol-jumps`, `re:point-discon`, `re:threshold-jumps-exist` (`(eq:threshold-jumps-exist)`),
  `re:sol-jumps02`, and `re:sol-jumps02-rare`.

## Formalization Notes

- In the unnumbered remark following `re:sol-jumps01` (compiled `main.tex`, line 1630), the
  printed inequality $\tilde F(z_1) > \tilde F(z_2)$ for $0 \le z_1 < z_2$ has the reversed
  inequality sign relative to the monotonicity of $\tilde F$ and the positive denominator of
  $(z_2 - z_1) / (\tilde F(z_2) - \tilde F(z_1))$; see `remark_sol_jumps01_printed_false` and the
  repaired equivalence `remark_sol_jumps01_repaired` ($\tilde F(z_1) < \tilde F(z_2)$).
-/

public section

namespace Papers.arxiv_2409_17278

open Filter Set Topology

/-! ### Local inverse and differentiability on $[0, b)$ when $F' < 1$ -/

/-- If $F$ is continuous on $[0, \infty)$, differentiable on $[0, b)$, and satisfies
$F'_+(y) < 1$ on $[0, b)$, then the excess map $E(y) = y - F(y)$ is strictly increasing on
$[0, b]$. -/
theorem strictMonoOn_excessMap_Icc {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0)) {b : ℝ}
    (hF_diff : DifferentiableOn ℝ F (Ico 0 b))
    (hF_deriv : ∀ y ∈ Ico 0 b, derivWithin F (Ici 0) y < 1) :
    StrictMonoOn (excessMap F) (Icc 0 b) := by
  have hE_cont : ContinuousOn (excessMap F) (Icc 0 b) := by
    rw [excessMap_def]; exact (continuousOn_id.sub hF_cont).mono Icc_subset_Ici_self
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) hE_cont fun y hy ↦ ?_
  rw [interior_Icc] at hy
  have hF_at : DifferentiableAt ℝ F y :=
    (hF_diff y ⟨hy.1.le, hy.2⟩).differentiableAt (Ico_mem_nhds hy.1 hy.2)
  have hF_eq : derivWithin F (Ici 0) y = deriv F y :=
    derivWithin_of_mem_nhds (Ici_mem_nhds hy.1)
  have hEd : HasDerivAt (excessMap F) (1 - deriv F y) y := by
    rw [excessMap_def]; exact (hasDerivAt_id y).sub hF_at.hasDerivAt
  rw [hEd.deriv, sub_pos, ← hF_eq]
  exact hF_deriv y ⟨hy.1.le, hy.2⟩

/-- Under $F'_+ < 1$ on $[0, b)$, every $y \in [0, b]$ satisfies $0 \le E(y)$ and
$z(E(y)) = y$. -/
theorem finalSizeCurve_comp_excessMap_of_le {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {b : ℝ}
    (hF_diff : DifferentiableOn ℝ F (Ico 0 b))
    (hF_deriv : ∀ y ∈ Ico 0 b, derivWithin F (Ici 0) y < 1) {y : ℝ} (hy : y ∈ Icc 0 b) :
    0 ≤ excessMap F y ∧ finalSizeCurve F (excessMap F y) = y := by
  have hsm := strictMonoOn_excessMap_Icc hF_cont hF_diff hF_deriv
  have hEy : 0 ≤ excessMap F y := by
    rcases hy.1.eq_or_lt with rfl | hpos
    · simp [hF0]
    · have h0 := hsm ⟨le_rfl, hy.1.trans hy.2⟩ hy hpos
      rw [excessMap_apply, excessMap_apply, hF0] at h0; rw [excessMap_apply]; linarith
  refine ⟨hEy, ?_⟩
  have hleast := isLeast_preimage_excessMap hF_cont hF_mono hF_bdd hF0 hEy
  have hzy_le : finalSizeCurve F (excessMap F y) ≤ y := hleast.2 ⟨hy.1, rfl⟩
  have hzy_mem : finalSizeCurve F (excessMap F y) ∈ Icc 0 b :=
    ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hEy, hzy_le.trans hy.2⟩
  exact hsm.injOn hzy_mem hy hleast.1.2

/-- If $F'_+ < 1$ on $[0, b)$ with $b > 0$, then $x_1 = E(b) > 0$, the final-size curve $z$ is
continuous on $[0, x_1]$, $z(x_1) = b$, and $z(x) < b$ for all $x \in [0, x_1)$. -/
theorem continuousOn_finalSizeCurve_Icc_excessMap {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {b : ℝ} (hb : 0 < b) (hF_diff : DifferentiableOn ℝ F (Ico 0 b))
    (hF_deriv : ∀ y ∈ Ico 0 b, derivWithin F (Ici 0) y < 1) :
    0 < excessMap F b ∧ ContinuousOn (finalSizeCurve F) (Icc 0 (excessMap F b)) ∧
      finalSizeCurve F (excessMap F b) = b ∧
      ∀ x ∈ Ico 0 (excessMap F b), finalSizeCurve F x < b := by
  have hsm := strictMonoOn_excessMap_Icc hF_cont hF_diff hF_deriv
  have hx₁_pos : 0 < excessMap F b := by
    have h0 := hsm ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
    rw [excessMap_apply, hF0, sub_zero] at h0; exact h0
  have hzb : finalSizeCurve F (excessMap F b) = b :=
    (finalSizeCurve_comp_excessMap_of_le hF_cont hF_mono hF_bdd hF0 hF_diff hF_deriv
      ⟨hb.le, le_rfl⟩).2
  have hz_lt : ∀ x ∈ Ico 0 (excessMap F b), finalSizeCurve F x < b := fun x hx ↦ by
    rw [← hzb]
    exact strictMonoOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx.1 hx₁_pos.le hx.2
  refine ⟨hx₁_pos, fun x hx ↦ ?_, hzb, hz_lt⟩
  rw [continuousWithinAt_iff_continuous_left_right]
  have hleft_set : Icc 0 (excessMap F b) ∩ Iic x = Icc 0 x := by
    ext u; simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩
  have hright_set : Icc 0 (excessMap F b) ∩ Ici x = Icc x (excessMap F b) := by
    ext u; simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩
  rw [hleft_set, hright_set]
  refine ⟨continuousWithinAt_finalSizeCurve_Icc hF_cont hF_mono hF_bdd hF0 hx.1, ?_⟩
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [Icc_self]; exact continuousWithinAt_singleton
  · rw [continuousWithinAt_Icc_iff_Ici hlt, ← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have hne : (Ioo x (excessMap F b)).Nonempty :=
      ⟨(x + excessMap F b) / 2, by linarith, by linarith⟩
    have hmono : MonotoneOn (finalSizeCurve F) (Ioo x (excessMap F b)) :=
      (monotoneOn_finalSizeCurve hF_mono hF_bdd hF0).mono fun u hu ↦ hx.1.trans hu.1.le
    have hbdd : BddBelow (finalSizeCurve F '' Ioo x (excessMap F b)) := ⟨finalSizeCurve F x, by
      rintro _ ⟨u, hu, rfl⟩
      exact monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hx.1 (hx.1.trans hu.1.le) hu.1.le⟩
    set R := sInf (finalSizeCurve F '' Ioo x (excessMap F b))
    have hlim : Tendsto (finalSizeCurve F) (𝓝[>] x) (𝓝 R) :=
      hmono.tendsto_nhdsWithin_Ioo_right hne hbdd
    have hzx_le : finalSizeCurve F x ≤ R := le_csInf (hne.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      exact monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hx.1 (hx.1.trans hu.1.le) hu.1.le)
    have hR_le_b : R ≤ b := by
      obtain ⟨u₀, hu₀⟩ := hne
      exact (csInf_le hbdd ⟨u₀, hu₀, rfl⟩).trans (hz_lt u₀ ⟨hx.1.trans hu₀.1.le, hu₀.2⟩).le
    have hR_mem : R ∈ Icc 0 b :=
      ⟨(finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1).trans hzx_le, hR_le_b⟩
    have hE_cont : ContinuousOn (excessMap F) (Ici 0) := by
      rw [excessMap_def]; exact continuousOn_id.sub hF_cont
    have hlim_Ici : Tendsto (finalSizeCurve F) (𝓝[>] x) (𝓝[Ici 0] R) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_of_mem (Ioo_mem_nhdsGT hlt) fun u hu ↦
        finalSizeCurve_nonneg hF_mono hF_bdd hF0 (hx.1.trans hu.1.le)⟩
    have hlim_ER := (hE_cont R hR_mem.1).tendsto.comp hlim_Ici
    have hlim_Ex : Tendsto (fun u ↦ excessMap F (finalSizeCurve F u)) (𝓝[>] x) (𝓝 x) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
        exact (excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 (hx.1.trans hu.1.le)).symm)
    have hER_eq : excessMap F R = excessMap F (finalSizeCurve F x) := by
      rw [tendsto_nhds_unique hlim_ER hlim_Ex,
        excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx.1]
    have hzx_mem : finalSizeCurve F x ∈ Icc 0 b :=
      ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1, (hz_lt x ⟨hx.1, hlt⟩).le⟩
    rwa [hsm.injOn hR_mem hzx_mem hER_eq] at hlim

/-- If $F'_+ < 1$ on $[0, b)$ with $b > 0$, then at every $x \in [0, E(b))$ the final-size curve
has right-hand derivative $(1 - F'_+(z(x)))^{-1}$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_finalSizeCurve_Ico {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {b : ℝ} (hb : 0 < b) (hF_diff : DifferentiableOn ℝ F (Ico 0 b))
    (hF_deriv : ∀ y ∈ Ico 0 b, derivWithin F (Ici 0) y < 1)
    {x : ℝ} (hx : x ∈ Ico 0 (excessMap F b)) :
    HasDerivWithinAt (finalSizeCurve F)
      ((1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x := by
  obtain ⟨_, hz_cont_Icc, _, hz_lt⟩ :=
    continuousOn_finalSizeCurve_Icc_excessMap hF_cont hF_mono hF_bdd hF0 hb hF_diff hF_deriv
  set y := finalSizeCurve F x
  have hy_mem : y ∈ Ico 0 b := ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx.1, hz_lt x hx⟩
  have hIco_nhds : Ico 0 b ∈ 𝓝[Ici 0] y :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hy_mem.2, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
  have hF_dwa : DifferentiableWithinAt ℝ F (Ici 0) y :=
    (hF_diff y hy_mem).mono_of_mem_nhdsWithin hIco_nhds
  have hE_hdw : HasDerivWithinAt (excessMap F) (1 - derivWithin F (Ici 0) y) (Ici 0) y := by
    rw [excessMap_def]; exact (hasDerivWithinAt_id y (Ici 0)).sub hF_dwa.hasDerivWithinAt
  have hE_slope : Tendsto (slope (excessMap F) y) (𝓝[Ici 0 \ {y}] y)
      (𝓝 (1 - derivWithin F (Ici 0) y)) := hasDerivWithinAt_iff_tendsto_slope.mp hE_hdw
  have hIcc_nhds : Icc 0 (excessMap F b) ∈ 𝓝[Ici 0] x :=
    mem_nhdsWithin.mpr ⟨Iio (excessMap F b), isOpen_Iio, hx.2, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
  have hz_cwa : ContinuousWithinAt (finalSizeCurve F) (Ici 0) x :=
    (hz_cont_Icc x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin hIcc_nhds
  have hz_tendsto : Tendsto (finalSizeCurve F) (𝓝[Ici 0 \ {x}] x) (𝓝[Ici 0 \ {y}] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz_cwa.tendsto.mono_left (nhdsWithin_mono x sdiff_subset),
      eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ⟨?_, ?_⟩⟩
    · exact finalSizeCurve_nonneg hF_mono hF_bdd hF0 hu.1
    · intro heq
      exact hu.2 ((strictMonoOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0).injOn hu.1 hx.1 heq)
  have hne0 : 1 - derivWithin F (Ici 0) y ≠ 0 := sub_ne_zero.mpr (hF_deriv y hy_mem).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine ((hE_slope.comp hz_tendsto).inv₀ hne0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  dsimp only [Function.comp_def, y]
  simp only [slope_def_field, excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hu.1,
    excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx.1, inv_div]

/-- If $F'_+ < 1$ on $[0, b)$ with $b > 0$, then at every interior point $x \in (0, E(b))$ the
final-size curve is differentiable with $z'(x) = (1 - F'(z(x)))^{-1}$. -/
theorem hasDerivAt_finalSizeCurve_Ioo {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {b : ℝ} (hb : 0 < b) (hF_diff : DifferentiableOn ℝ F (Ico 0 b))
    (hF_deriv : ∀ y ∈ Ico 0 b, derivWithin F (Ici 0) y < 1)
    {x : ℝ} (hx : x ∈ Ioo 0 (excessMap F b)) :
    HasDerivAt (finalSizeCurve F) ((1 - deriv F (finalSizeCurve F x))⁻¹) x := by
  have hdw := hasDerivWithinAt_finalSizeCurve_Ico hF_cont hF_mono hF_bdd hF0 hb hF_diff hF_deriv
    ⟨hx.1.le, hx.2⟩
  have hzx_pos : 0 < finalSizeCurve F x :=
    hx.1.trans_le (le_finalSizeCurve hF_mono hF_bdd hF0 hx.1.le)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hzx_pos)] at hdw
  exact hdw.hasDerivAt (Ici_mem_nhds hx.1)

/-! ### Global differentiability and absence of jumps when $F' < 1$ -/

/-- When $F$ is differentiable on $[0, \infty)$ with $F'_+(y) < 1$ for all $y \ge 0$, the excess
map $E$ is strictly increasing on $[0, \infty)$, $z$ and $E$ are mutual inverses on $[0, \infty)$
with $z(0) = 0$, and $z$ is differentiable on $[0, \infty)$ with
$z'_+(x) = (E'_+(z(x)))^{-1} = (1 - F'_+(z(x)))^{-1}$ (and $z'(x) = (1 - F'(z(x)))^{-1}$ for
$x > 0$). -/
theorem sol_nojumps_app {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hF_diff : DifferentiableOn ℝ F (Ici 0))
    (hF_deriv : ∀ y ∈ Ici 0, derivWithin F (Ici 0) y < 1) :
    StrictMonoOn (excessMap F) (Ici 0) ∧
      InvOn (finalSizeCurve F) (excessMap F) (Ici 0) (Ici 0) ∧
      finalSizeCurve F 0 = 0 ∧
      DifferentiableOn ℝ (finalSizeCurve F) (Ici 0) ∧
      (∀ x ∈ Ici 0, HasDerivWithinAt (finalSizeCurve F)
          ((derivWithin (excessMap F) (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x ∧
        derivWithin (finalSizeCurve F) (Ici 0) x =
          (1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) ∧
      (∀ x > 0, HasDerivAt (finalSizeCurve F) ((1 - deriv F (finalSizeCurve F x))⁻¹) x) := by
  have hE_sm : StrictMonoOn (excessMap F) (Ici 0) := fun y₁ hy₁ y₂ hy₂ hlt ↦
    strictMonoOn_excessMap_Icc hF_cont (hF_diff.mono Ico_subset_Ici_self)
      (fun u hu ↦ hF_deriv u hu.1) ⟨hy₁, hlt.le.trans (by linarith : y₂ ≤ y₂ + 1)⟩
      ⟨hy₂, by linarith⟩ hlt
  have hhdw : ∀ x ∈ Ici 0, HasDerivWithinAt (finalSizeCurve F)
      ((1 - derivWithin F (Ici 0) (finalSizeCurve F x))⁻¹) (Ici 0) x := fun x hx ↦ by
    set b := finalSizeCurve F (x + 1)
    have hx1 : 0 < x + 1 := by linarith [show (0 : ℝ) ≤ x from hx]
    have hb : 0 < b := hx1.trans_le (le_finalSizeCurve hF_mono hF_bdd hF0 hx1.le)
    have hEb : excessMap F b = x + 1 := excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx1.le
    exact hasDerivWithinAt_finalSizeCurve_Ico hF_cont hF_mono hF_bdd hF0 hb
      (hF_diff.mono Ico_subset_Ici_self) (fun u hu ↦ hF_deriv u hu.1) ⟨hx, by linarith⟩
  have hE_dw : ∀ y ∈ Ici 0, derivWithin (excessMap F) (Ici 0) y = 1 - derivWithin F (Ici 0) y := by
    intro y hy
    have hEd : HasDerivWithinAt (excessMap F) (1 - derivWithin F (Ici 0) y) (Ici 0) y := by
      rw [excessMap_def]; exact (hasDerivWithinAt_id y (Ici 0)).sub (hF_diff y hy).hasDerivWithinAt
    exact hEd.derivWithin (uniqueDiffOn_Ici 0 y hy)
  refine ⟨hE_sm, invOn_finalSizeCurve_excessMap hF_cont hF_mono hF_bdd hF0 hE_sm,
    finalSizeCurve_zero hF0, fun x hx ↦ (hhdw x hx).differentiableWithinAt,
    fun x hx ↦ ⟨?_, (hhdw x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)⟩, fun x hx ↦ ?_⟩
  · rw [hE_dw (finalSizeCurve F x) (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx)]
    exact hhdw x hx
  · set b := finalSizeCurve F (x + 1)
    have hx1 : 0 < x + 1 := by linarith
    have hb : 0 < b := hx1.trans_le (le_finalSizeCurve hF_mono hF_bdd hF0 hx1.le)
    have hEb : excessMap F b = x + 1 := excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx1.le
    exact hasDerivAt_finalSizeCurve_Ioo hF_cont hF_mono hF_bdd hF0 hb
      (hF_diff.mono Ico_subset_Ici_self) (fun u hu ↦ hF_deriv u hu.1) ⟨hx, by linarith⟩

/-- Sufficient condition for $F'_+ < 1$ on $[0, \infty)$ when $F(y) = \mathcal{R}_\diamond
\tilde F(y)$ on $[0, \infty)$ with $\mathcal{R}_\diamond \ge 0$, bounded $\tilde F'_+$, and
$\mathcal{R}_\diamond \sup_{y \ge 0} \tilde F'_+(y) < 1$. -/
theorem sol_nojumps_of_R_lt_inv_sup_deriv {F F_tilde : ℝ → ℝ} {R_d : ℝ} (hR : 0 ≤ R_d)
    (hF_eq : EqOn F (fun y ↦ R_d * F_tilde y) (Ici 0))
    (hFt_diff : DifferentiableOn ℝ F_tilde (Ici 0))
    (hFt_bdd : BddAbove (derivWithin F_tilde (Ici 0) '' Ici 0))
    (hR_lt : R_d * sSup (derivWithin F_tilde (Ici 0) '' Ici 0) < 1) :
    DifferentiableOn ℝ F (Ici 0) ∧ ∀ y ∈ Ici 0, derivWithin F (Ici 0) y < 1 := by
  have hhdw : ∀ y ∈ Ici 0,
      HasDerivWithinAt F (R_d * derivWithin F_tilde (Ici 0) y) (Ici 0) y := fun y hy ↦
    ((hFt_diff y hy).hasDerivWithinAt.const_mul R_d).congr hF_eq (hF_eq hy)
  refine ⟨fun y hy ↦ (hhdw y hy).differentiableWithinAt, fun y hy ↦ ?_⟩
  rw [(hhdw y hy).derivWithin (uniqueDiffOn_Ici 0 y hy)]
  exact (mul_le_mul_of_nonneg_left (le_csSup hFt_bdd ⟨y, hy, rfl⟩) hR).trans_lt hR_lt

/-! ### Jump discontinuities when $E(z_2) < E(z_1)$ or $F'(z_2) > 1$ -/

/-- If $0 \le z_1 < z_2$ and $E(z_2) < E(z_1)$, then $x_1 = \max E([0, z_2])$ is attained and
satisfies $0 \le x_1 < z_2$, the final-size curve $z$ is discontinuous at $x_1$ within
$[0, \infty)$ with $z(x_1) < z_2$, and there exists a least $z_3 > z_2$ solving $E(z_3) = x_1$,
for which $z_3 \le z(x)$ holds for all $x > x_1$. -/
theorem sol_jumps01 {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂) (hE_lt : excessMap F z₂ < excessMap F z₁) :
    let x₁ := sSup (excessMap F '' Icc 0 z₂)
    IsGreatest (excessMap F '' Icc 0 z₂) x₁ ∧
      x₁ ∈ Ico 0 z₂ ∧
      ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁ ∧
      finalSizeCurve F x₁ < z₂ ∧
      ∃ z₃, IsLeast {y ∈ Ioi z₂ | excessMap F y = x₁} z₃ ∧
        ∀ x > x₁, z₃ ≤ finalSizeCurve F x := by
  intro x₁
  have hz₂0 : 0 ≤ z₂ := hz₁.trans hz₁₂.le
  have hE_cont : ContinuousOn (excessMap F) (Ici 0) := by
    rw [excessMap_def]; exact continuousOn_id.sub hF_cont
  have hcomp : IsCompact (excessMap F '' Icc 0 z₂) :=
    isCompact_Icc.image_of_continuousOn (hE_cont.mono Icc_subset_Ici_self)
  have hgreat : IsGreatest (excessMap F '' Icc 0 z₂) x₁ :=
    hcomp.isClosed.isGreatest_csSup ⟨excessMap F 0, 0, ⟨le_rfl, hz₂0⟩, rfl⟩ hcomp.bddAbove
  have hx₁0 : 0 ≤ x₁ := by
    have h0 := hgreat.2 ⟨0, ⟨le_rfl, hz₂0⟩, rfl⟩
    rw [excessMap_apply, hF0, sub_zero] at h0; exact h0
  have hEz₂_lt : excessMap F z₂ < x₁ :=
    hE_lt.trans_le (hgreat.2 ⟨z₁, ⟨hz₁, hz₁₂.le⟩, rfl⟩)
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hgreat.1
  have hy₀_lt : y₀ < z₂ := lt_of_le_of_ne hy₀_mem.2 fun h ↦ hEz₂_lt.ne (h ▸ hy₀_eq)
  have hx₁_lt : x₁ < z₂ := by
    rw [← hy₀_eq, excessMap_apply]
    linarith [F_nonneg_of_nonneg hF_mono hF0 hy₀_mem.1]
  have hzx₁_lt : finalSizeCurve F x₁ < z₂ :=
    ((isLeast_preimage_excessMap hF_cont hF_mono hF_bdd hF0 hx₁0).2
      ⟨hy₀_mem.1, hy₀_eq⟩).trans_lt hy₀_lt
  set S := {y ∈ Ioi z₂ | excessMap F y = x₁}
  set S' := {y ∈ Ici z₂ | excessMap F y = x₁}
  have hSS' : S = S' := by
    ext y; simp only [S, S', mem_ofPred_eq, mem_Ioi, mem_Ici]
    exact ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 fun heq ↦
      hEz₂_lt.ne (heq ▸ h.2), h.2⟩⟩
  have hS'_closed : IsClosed S' :=
    (hE_cont.mono (Ici_subset_Ici.mpr hz₂0)).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton
  have hS'_ne : S'.Nonempty := by
    have hivt := intermediate_value_Ici (hE_cont.mono (Ici_subset_Ici.mpr hz₂0))
      (tendsto_excessMap_atTop hF_bdd) hEz₂_lt.le
    rcases hivt with ⟨y, hy, hy_eq⟩; exact ⟨y, hy, hy_eq⟩
  set z₃ := sInf S
  have hz₃_least : IsLeast S z₃ := by
    have hz₃_eq : z₃ = sInf S' := by rw [← hSS']
    rw [hSS', hz₃_eq]; exact hS'_closed.isLeast_csInf hS'_ne ⟨z₂, fun y hy ↦ hy.1⟩
  have hE_le_on_z₃ : ∀ y ∈ Icc 0 z₃, excessMap F y ≤ x₁ := fun y hy ↦ by
    by_cases hyz₂ : y ≤ z₂
    · exact hgreat.2 ⟨y, ⟨hy.1, hyz₂⟩, rfl⟩
    · push Not at hyz₂
      rcases hy.2.eq_or_lt with rfl | hy_lt_z₃
      · exact hz₃_least.1.2.le
      · by_contra! hgt
        obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hyz₂.le
          (hE_cont.mono fun u hu ↦ hz₂0.trans hu.1) ⟨hEz₂_lt.le, hgt.le⟩
        have hw_gt : z₂ < w := lt_of_le_of_ne hw_mem.1 fun heq ↦ hEz₂_lt.ne (heq ▸ hw_eq)
        exact (hy_lt_z₃.trans_le (hz₃_least.2 ⟨hw_gt, hw_eq⟩)).not_ge hw_mem.2
  have hz_ge_z₃ : ∀ x > x₁, z₃ ≤ finalSizeCurve F x := fun x hx ↦ by
    by_contra! hlt
    have hx0 : 0 ≤ x := hx₁0.trans hx.le
    have hle := hE_le_on_z₃ (finalSizeCurve F x)
      ⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx0, hlt.le⟩
    rw [excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx0] at hle
    exact hx.not_ge hle
  have hdiscont : ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁ := fun hcont ↦ by
    have hlim_gt : Tendsto (finalSizeCurve F) (𝓝[>] x₁) (𝓝 (finalSizeCurve F x₁)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono x₁ fun u (hu : x₁ < u) ↦ hx₁0.trans hu.le)
    have hz₃_le_zx₁ : z₃ ≤ finalSizeCurve F x₁ :=
      ge_of_tendsto hlim_gt (eventually_of_mem self_mem_nhdsWithin hz_ge_z₃)
    exact (hzx₁_lt.trans hz₃_least.1.1).not_ge hz₃_le_zx₁
  exact ⟨hgreat, ⟨hx₁0, hx₁_lt⟩, hdiscont, hzx₁_lt, z₃, hz₃_least, hz_ge_z₃⟩

/-- Counterexample to the reversed inequality $\tilde F(z_1) > \tilde F(z_2)$ printed in the
remark after the jump criterion: no monotone $\tilde F$ on $[0, \infty)$ satisfies
$\tilde F(z_2) < \tilde F(z_1)$ for $0 \le z_1 < z_2$, and for any $\tilde F$ with
$\tilde F(z_2) < \tilde F(z_1)$ and $\mathcal{R}_\diamond > 0$, the printed bound holds
automatically while $E(z_1) < E(z_2)$. -/
theorem remark_sol_jumps01_printed_false :
    (∀ {F_tilde : ℝ → ℝ} {z₁ z₂ : ℝ}, MonotoneOn F_tilde (Ici 0) → 0 ≤ z₁ → z₁ < z₂ →
      ¬ (F_tilde z₂ < F_tilde z₁)) ∧
    (∀ {F_tilde : ℝ → ℝ} {z₁ z₂ R_d : ℝ}, z₁ < z₂ → F_tilde z₂ < F_tilde z₁ → 0 < R_d →
      (z₂ - z₁) / (F_tilde z₂ - F_tilde z₁) < R_d ∧
        excessMap (fun y ↦ R_d * F_tilde y) z₁ < excessMap (fun y ↦ R_d * F_tilde y) z₂) := by
  refine ⟨fun hmono hz₁ hz₁₂ hlt ↦ hlt.not_ge (hmono hz₁ (hz₁.trans hz₁₂.le) hz₁₂.le),
    fun hz₁₂ hFt hR ↦ ⟨?_, ?_⟩⟩
  · exact (div_neg_of_pos_of_neg (sub_pos.mpr hz₁₂) (sub_neg.mpr hFt)).trans hR
  · rw [excessMap_apply, excessMap_apply]; nlinarith

/-- Repaired secant threshold condition: for $0 \le z_1 < z_2$ with $\tilde F(z_1) < \tilde F(z_2)$
and $F(y) = \mathcal{R}_\diamond \tilde F(y)$ on $[0, \infty)$, the jump hypothesis
$E(z_2) < E(z_1)$ holds if and only if
$\mathcal{R}_\diamond > (z_2 - z_1) / (\tilde F(z_2) - \tilde F(z_1))$. -/
theorem remark_sol_jumps01_repaired {F F_tilde : ℝ → ℝ} {z₁ z₂ R_d : ℝ} (hz₁ : 0 ≤ z₁)
    (hz₁₂ : z₁ < z₂) (hFt : F_tilde z₁ < F_tilde z₂)
    (hF : EqOn F (fun y ↦ R_d * F_tilde y) (Ici 0)) :
    excessMap F z₂ < excessMap F z₁ ↔ (z₂ - z₁) / (F_tilde z₂ - F_tilde z₁) < R_d := by
  have hz₂ : 0 ≤ z₂ := hz₁.trans hz₁₂.le
  rw [excessMap_apply, excessMap_apply, hF hz₁, hF hz₂, div_lt_iff₀ (sub_pos.mpr hFt)]
  constructor <;> intro h <;> linarith

/-- If $F$ is differentiable at $z_2 > 0$ with $F'(z_2) > 1$, then at
$x_1 = \max E([0, z_2]) \in [0, z_2)$ the final-size curve $z$ is discontinuous within
$[0, \infty)$, satisfies $z(x_1) < z_2$ and $z(x) \ge z_3$ for $x > x_1$ where $z_3$ is the least
$y > z_2$ solving $E(y) = x_1$, and $z(x_1)$ is the smallest point in $[0, z_2]$ where $E$
attains its local maximum $x_1$. -/
theorem point_discon {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {z₂ : ℝ} (hz₂ : 0 < z₂) (hF_diff : DifferentiableAt ℝ F z₂) (hF_deriv : 1 < deriv F z₂) :
    let x₁ := sSup (excessMap F '' Icc 0 z₂)
    x₁ ∈ Ico 0 z₂ ∧
      ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁ ∧
      finalSizeCurve F x₁ < z₂ ∧
      (∃ z₃, IsLeast {y ∈ Ioi z₂ | excessMap F y = x₁} z₃ ∧
        ∀ x > x₁, z₃ ≤ finalSizeCurve F x) ∧
      (IsLocalMaxOn (excessMap F) (Ici 0) (finalSizeCurve F x₁) ∧
        excessMap F (finalSizeCurve F x₁) = x₁) ∧
      IsLeast {y ∈ Icc 0 z₂ | excessMap F y = x₁} (finalSizeCurve F x₁) := by
  intro x₁
  have hEd : HasDerivAt (excessMap F) (1 - deriv F z₂) z₂ := by
    rw [excessMap_def]; exact (hasDerivAt_id z₂).sub hF_diff.hasDerivAt
  have hslope : Tendsto (slope (excessMap F) z₂) (𝓝[<] z₂) (𝓝 (1 - deriv F z₂)) :=
    (hasDerivAt_iff_tendsto_slope.mp hEd).mono_left (nhdsLT_le_nhdsNE z₂)
  have hev : ∀ᶠ z in 𝓝[<] z₂, slope (excessMap F) z₂ z < 0 :=
    hslope.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨z₁, hz₁_sl, hz₁_mem⟩ := (hev.and (Ioo_mem_nhdsLT hz₂)).exists
  have hE_lt : excessMap F z₂ < excessMap F z₁ := by
    rw [slope_def_field] at hz₁_sl
    have hneg : z₁ - z₂ < 0 := sub_neg.mpr hz₁_mem.2
    have hpos : 0 < (excessMap F z₁ - excessMap F z₂) / (z₁ - z₂) * (z₁ - z₂) :=
      mul_pos_of_neg_of_neg hz₁_sl hneg
    rw [div_mul_cancel₀ _ hneg.ne] at hpos; linarith
  obtain ⟨hgreat, hx₁_mem, hdiscont, hzx₁_lt, z₃, hz₃_least, hz_ge⟩ :=
    sol_jumps01 hF_cont hF_mono hF_bdd hF0 hz₁_mem.1.le hz₁_mem.2 hE_lt
  have hEzx₁ : excessMap F (finalSizeCurve F x₁) = x₁ :=
    excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx₁_mem.1
  have hlocmax : IsLocalMaxOn (excessMap F) (Ici 0) (finalSizeCurve F x₁) := by
    have hnhds : Icc 0 z₂ ∈ 𝓝[Ici 0] (finalSizeCurve F x₁) :=
      mem_nhdsWithin.mpr ⟨Iio z₂, isOpen_Iio, hzx₁_lt, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
    filter_upwards [hnhds] with u hu
    rw [hEzx₁]; exact hgreat.2 ⟨u, hu, rfl⟩
  have hleast_Icc : IsLeast {y ∈ Icc 0 z₂ | excessMap F y = x₁} (finalSizeCurve F x₁) :=
    ⟨⟨⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx₁_mem.1, hzx₁_lt.le⟩, hEzx₁⟩, fun y hy ↦
      (isLeast_preimage_excessMap hF_cont hF_mono hF_bdd hF0 hx₁_mem.1).2 ⟨hy.1.1, hy.2⟩⟩
  exact ⟨hx₁_mem, hdiscont, hzx₁_lt, ⟨z₃, hz₃_least, hz_ge⟩, ⟨hlocmax, hEzx₁⟩, hleast_Icc⟩

/-- If $F$ is differentiable at some $z_2 > 0$ with $F'(z_2) > 1$, then the final-size curve $z$
is discontinuous within $[0, \infty)$ at some point $x_1 \in [0, z_2)$. -/
theorem sol_jumps {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {z₂ : ℝ} (hz₂ : 0 < z₂) (hF_diff : DifferentiableAt ℝ F z₂) (hF_deriv : 1 < deriv F z₂) :
    ∃ x₁ ∈ Ico 0 z₂, ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁ := by
  have hp := point_discon hF_cont hF_mono hF_bdd hF0 hz₂ hF_diff hF_deriv
  exact ⟨sSup (excessMap F '' Icc 0 z₂), hp.1, hp.2.1⟩

/-! ### Jump threshold $\mathcal{T} = \sup_{y \ge 0} F'(y)$ -/

/-- If $F$ is differentiable on $[0, \infty)$ with bounded derivative and $\mathcal{T} =
\sup_{y \ge 0} F'_+(y) < 1$, then $z$ is continuous and differentiable on $[0, \infty)$ (no
jumps). -/
theorem threshold_jumps_lt_one {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hF_diff : DifferentiableOn ℝ F (Ici 0))
    (hF'_bdd : BddAbove (derivWithin F (Ici 0) '' Ici 0)) (hT : jumpThreshold F < 1) :
    ContinuousOn (finalSizeCurve F) (Ici 0) ∧ DifferentiableOn ℝ (finalSizeCurve F) (Ici 0) := by
  have hlt : ∀ y ∈ Ici 0, derivWithin F (Ici 0) y < 1 := fun y hy ↦ by
    rw [jumpThreshold_def] at hT; exact (le_csSup hF'_bdd ⟨y, hy, rfl⟩).trans_lt hT
  have hno := sol_nojumps_app hF_cont hF_mono hF_bdd hF0 hF_diff hlt
  exact ⟨(strictMonoOn_excessMap_iff_continuousOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0).mp
    hno.1, hno.2.2.2.1⟩

/-- If $F$ is differentiable on $[0, \infty)$ and $\mathcal{T} = \sup_{y \ge 0} F'_+(y) > 1$,
then the final-size curve $z$ has at least one jump discontinuity on $[0, \infty)$. -/
theorem threshold_jumps_gt_one {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hF_diff : DifferentiableOn ℝ F (Ici 0)) (hT : 1 < jumpThreshold F) :
    (∃ x₁ ∈ Ici 0, ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁) ∧
      ¬ ContinuousOn (finalSizeCurve F) (Ici 0) := by
  rw [jumpThreshold_def] at hT
  have hne : (derivWithin F (Ici 0) '' Ici (0 : ℝ)).Nonempty :=
    ⟨derivWithin F (Ici 0) 0, 0, le_rfl, rfl⟩
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_gt⟩ := exists_lt_of_lt_csSup hne hT
  have hex : ∃ x₁ ∈ Ici 0, ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁ := by
    rcases (show 0 ≤ y₀ from hy₀).eq_or_lt with rfl | hy₀_pos
    · have hEd : HasDerivWithinAt (excessMap F) (1 - derivWithin F (Ici 0) 0) (Ici 0) 0 := by
        rw [excessMap_def]
        exact (hasDerivWithinAt_id 0 (Ici 0)).sub (hF_diff 0 le_rfl).hasDerivWithinAt
      have hsl : Tendsto (slope (excessMap F) 0) (𝓝[>] 0) (𝓝 (1 - derivWithin F (Ici 0) 0)) := by
        simpa [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.mp hEd
      have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), slope (excessMap F) 0 z < 0 :=
        hsl.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨z₂, hz₂_sl, hz₂_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      have hpos : 0 < z₂ := hz₂_pos
      have hE_lt : excessMap F z₂ < excessMap F 0 := by
        rw [slope_def_field, sub_zero] at hz₂_sl
        have := mul_neg_of_neg_of_pos hz₂_sl hpos
        rw [div_mul_cancel₀ _ hpos.ne'] at this; linarith
      obtain ⟨_, hx₁_mem, hdiscont, _⟩ :=
        sol_jumps01 hF_cont hF_mono hF_bdd hF0 le_rfl hpos hE_lt
      exact ⟨sSup (excessMap F '' Icc 0 z₂), hx₁_mem.1, hdiscont⟩
    · have hF_at : DifferentiableAt ℝ F y₀ :=
        (hF_diff y₀ hy₀).differentiableAt (Ici_mem_nhds hy₀_pos)
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy₀_pos)] at hy₀_gt
      obtain ⟨x₁, hx₁_mem, hdiscont⟩ :=
        sol_jumps hF_cont hF_mono hF_bdd hF0 hy₀_pos hF_at hy₀_gt
      exact ⟨x₁, hx₁_mem.1, hdiscont⟩
  exact ⟨hex, fun hcont ↦ by obtain ⟨x₁, hx₁, hd⟩ := hex; exact hd (hcont x₁ hx₁)⟩

/-! ### Jumps from flat plateaus of an increasing excess map -/

/-- If $E$ is monotone increasing on $[0, \infty)$ but not strictly increasing, then there exist
$0 \le z_1 < z_2$ such that $E$ is constant on $[z_1, z_2]$, and at
$x_1 = \max E([0, z_2]) = E(z_1) \ge 0$ the final-size curve $z$ is discontinuous within
$[0, \infty)$ with $z(x_1) \le z_1$ and $z(x) > z_2$ for all $x > x_1$. -/
theorem sol_jumps02 {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hE_mono : MonotoneOn (excessMap F) (Ici 0))
    (hE_not_strict : ¬ StrictMonoOn (excessMap F) (Ici 0)) :
    ∃ z₁ z₂, 0 ≤ z₁ ∧ z₁ < z₂ ∧
      (∀ y ∈ Icc z₁ z₂, excessMap F y = excessMap F z₁) ∧
      let x₁ := sSup (excessMap F '' Icc 0 z₂)
      x₁ = excessMap F z₁ ∧ 0 ≤ x₁ ∧
      ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁ ∧
      finalSizeCurve F x₁ ≤ z₁ ∧
      ∀ x > x₁, z₂ < finalSizeCurve F x := by
  simp only [StrictMonoOn, not_forall, not_lt] at hE_not_strict
  obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂, hE_ge⟩ := hE_not_strict
  have hE_eq : excessMap F z₁ = excessMap F z₂ :=
    le_antisymm (hE_mono hz₁ hz₂ hz₁₂.le) hE_ge
  have hconst : ∀ y ∈ Icc z₁ z₂, excessMap F y = excessMap F z₁ := fun y hy ↦
    le_antisymm ((hE_mono (hz₁.trans hy.1) hz₂ hy.2).trans_eq hE_eq.symm)
      (hE_mono hz₁ (hz₁.trans hy.1) hy.1)
  set x₁ := sSup (excessMap F '' Icc 0 z₂)
  have hx₁_eq : x₁ = excessMap F z₁ := by
    rw [hE_eq]
    refine le_antisymm (csSup_le ⟨excessMap F z₂, z₂, ⟨hz₂, le_rfl⟩, rfl⟩ ?_)
      (le_csSup ⟨excessMap F z₂, ?_⟩ ⟨z₂, ⟨hz₂, le_rfl⟩, rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩; exact hE_mono hu.1 hz₂ hu.2
    · rintro _ ⟨u, hu, rfl⟩; exact hE_mono hu.1 hz₂ hu.2
  have hx₁0 : 0 ≤ x₁ := by
    have h0 := hE_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hz₁ hz₁
    rw [excessMap_apply, hF0, sub_zero] at h0; linarith
  have hzx₁_le : finalSizeCurve F x₁ ≤ z₁ :=
    (isLeast_preimage_excessMap hF_cont hF_mono hF_bdd hF0 hx₁0).2 ⟨hz₁, hx₁_eq.symm⟩
  have hz_gt : ∀ x > x₁, z₂ < finalSizeCurve F x := fun x hx ↦ by
    by_contra! hle
    have hx0 : 0 ≤ x := hx₁0.trans hx.le
    have hE_le := hE_mono (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx0) hz₂ hle
    rw [excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx0, ← hE_eq, ← hx₁_eq] at hE_le
    exact hx.not_ge hE_le
  have hdiscont : ¬ ContinuousWithinAt (finalSizeCurve F) (Ici 0) x₁ := fun hcont ↦ by
    have hlim_gt : Tendsto (finalSizeCurve F) (𝓝[>] x₁) (𝓝 (finalSizeCurve F x₁)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono x₁ fun u (hu : x₁ < u) ↦ hx₁0.trans hu.le)
    have hz₂_le : z₂ ≤ finalSizeCurve F x₁ :=
      ge_of_tendsto hlim_gt (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ (hz_gt u hu).le)
    exact hz₁₂.not_ge (hz₂_le.trans hzx₁_le)
  exact ⟨z₁, z₂, hz₁, hz₁₂, hconst, hx₁_eq, hx₁0, hdiscont, hzx₁_le, hz_gt⟩

/-- For $F(y) = \mathcal{R}_\diamond \tilde F(y)$ on $[0, \infty)$ with $\mathcal{R}_\diamond > 0$
and $z_1 \ge 0$, the excess map $E$ is constant on $[z_1, z_2]$ if and only if
$\tilde F(y) - \tilde F(z_1) = \mathcal{R}_\diamond^{-1} (y - z_1)$ for all $y \in [z_1, z_2]$. -/
theorem sol_jumps02_rare_iff {F F_tilde : ℝ → ℝ} {z₁ z₂ R_d : ℝ} (hz₁ : 0 ≤ z₁)
    (hR : 0 < R_d) (hF : EqOn F (fun y ↦ R_d * F_tilde y) (Ici 0)) :
    (∀ y ∈ Icc z₁ z₂, excessMap F y = excessMap F z₁) ↔
      ∀ y ∈ Icc z₁ z₂, F_tilde y - F_tilde z₁ = R_d⁻¹ * (y - z₁) := by
  refine forall₂_congr fun y hy ↦ ?_
  have hy0 : 0 ≤ y := hz₁.trans hy.1
  rw [excessMap_apply, excessMap_apply, hF hy0, hF hz₁]
  constructor
  · intro h
    have hmul : R_d * (F_tilde y - F_tilde z₁) = y - z₁ := by linarith
    calc F_tilde y - F_tilde z₁ = R_d⁻¹ * (R_d * (F_tilde y - F_tilde z₁)) := by
          rw [inv_mul_cancel_left₀ hR.ne']
      _ = R_d⁻¹ * (y - z₁) := by rw [hmul]
  · intro h
    have hmul : R_d * (F_tilde y - F_tilde z₁) = y - z₁ := by
      calc R_d * (F_tilde y - F_tilde z₁) = R_d * (R_d⁻¹ * (y - z₁)) := by rw [h]
        _ = y - z₁ := mul_inv_cancel_left₀ hR.ne' (y - z₁)
    linarith

end Papers.arxiv_2409_17278
