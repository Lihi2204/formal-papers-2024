module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.Sampling

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Horizontal Slice Sampling Bound and Inner Whitney Lattice Estimate (`lem:estimate-p-norm`)

Formalization of the horizontal $L^p$ slice sampling bound (`\label{lem:estimate-p-norm}`,
`eq:estimate-p-norm`) and the per-strip inner Whitney lattice $\ell^p$ estimate from
Subsection 4.3.2 of Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba,
*Boundedness of the Bergman projection on some weighted mixed norm Lebesgue spaces of the
upper-half space* (`arXiv:2401.02507v1`, `main.tex`, ll. 702–745).

## Main declarations

* `slice_eLpNorm_rpow_le_Ioo`:
  horizontal $L^p$ slice sampling bound (`lem:estimate-p-norm`, `eq:estimate-p-norm`).
* `tsum_whitneyLattice_slice_le`:
  inner horizontal Whitney lattice $\ell^p$ bound on a single vertical strip $J_j$ used in
  `thm:sampling` (`eq:sampling1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`, ll. 702–745):
* `\label{lem:estimate-p-norm}` (`eq:estimate-p-norm`, `ll. 702–724`): `slice_eLpNorm_rpow_le_Ioo`.
* `\label{thm:sampling}` inner horizontal lattice sum (`ll. 737–745`):
  `tsum_whitneyLattice_slice_le`.

## Formalization Notes

In `main.tex` (`arXiv:2401.02507v1`, line 715), the proof of
Lemma `lem:estimate-p-norm` raises $|F(x + i)|$ to power $p$ before integrating in $v$ and
invokes Jensen's inequality for $q < p$, which reverses the inequality direction. Applying
Minkowski's integral inequality in $L^p(\mathbb{R})$ (`eLpNorm_integral_le_integral_eLpNorm`)
first yields $\|F(\cdot + i)\|_{L^p(\mathbb{R})} \le C \int_{1-r}^{1+r}
\|F(\cdot + iv)\|_{L^p(\mathbb{R})}\, dv$, and raising to power $q \ge 1$ via Hölder's
inequality (`lintegral_le_rpow_mul_measure_univ_slice`) proves `eq:estimate-p-norm` for all
$1 \le p, q < \infty$.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Horizontal $L^p$ Slice Sampling Bound (`lem:estimate-p-norm`, `eq:estimate-p-norm`) -/

section SliceSamplingBound

private lemma measurable_uhp_norm_piecewise {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    {v : α → ℝ} {x : α → ℝ} (hv : Continuous v) (hx : Continuous x) :
    Measurable (fun a : α ↦ if 0 < v a then ‖F (uhpCoord (v a, x a))‖ else 0) := by
  let U : Set α := {a | 0 < v a}
  have hcont : ContinuousOn (fun a : α ↦ if 0 < v a then ‖F (uhpCoord (v a, x a))‖ else 0) U :=
    ((hF.continuousOn.comp (continuous_uhpCoord.comp (hv.prodMk hx)).continuousOn
      fun _ ha ↦ uhpCoord_mem_upperHalfPlaneSet ha).norm).congr
      fun _ ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h
  rw [show (fun a : α ↦ if 0 < v a then ‖F (uhpCoord (v a, x a))‖ else 0) =
      U.piecewise (fun a : α ↦ if 0 < v a then ‖F (uhpCoord (v a, x a))‖ else 0) 0 from by
    ext a; by_cases h : (0 : ℝ) < v a <;> simp [U, h]]
  exact hcont.measurable_piecewise continuous_zero.continuousOn
    (isOpen_lt continuous_const hv).measurableSet

private lemma slice_eLpNorm_at_one_le {δ p q : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ),
      DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet →
      (eLpNorm (fun x : ℝ ↦ F (uhpCoord (1, x))) (ENNReal.ofReal p) volume) ^ q ≤
        ENNReal.ofReal C *
          ∫⁻ v in Set.Ioo (1 - δ ^ 2 / 4) (1 + δ ^ 2 / 4),
            (eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) (ENNReal.ofReal p) volume) ^ q := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  let r : ℝ := δ ^ 2 / 4; have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 / 4 := by dsimp [r]; nlinarith
  let C₁ : ℝ := (2 / (Real.pi * r ^ 2)) * (2 * r)
  let C : ℝ := C₁ ^ q * (2 * r) ^ (q - 1)
  refine ⟨C, by positivity, fun F hF ↦ ?_⟩
  let I_r : Set ℝ := Set.Ioo (1 - r) (1 + r)
  let J_r : Set ℝ := Set.Ioo (-r) r
  have hIr_vol : volume I_r = ENNReal.ofReal (2 * r) := by
    dsimp [I_r]; rw [Real.volume_Ioo]; congr 1; ring
  let Sp : ℝ → ℝ≥0∞ := fun v ↦ eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) (ENNReal.ofReal p) volume
  by_cases htop : (∫⁻ v in I_r, (Sp v) ^ q) = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hae_Sp : AEMeasurable Sp (volume.restrict I_r) := by
    refine aemeasurable_slice_eLpNorm_of_continuousOn
      (g := fun v x ↦ F (uhpCoord (v, x))) hp₀ ?_
      (hF.continuousOn.comp continuous_uhpCoord.continuousOn
        fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv)
    rw [Measure.restrict_apply measurableSet_Ioi.compl]
    refine measure_mono_null (fun v hv ↦ ?_) measure_empty
    have h1 : 1 - r < v := hv.2.1
    have hvle : v ≤ 0 := not_lt.mp hv.1
    dsimp [r] at h1; nlinarith
  have hSp_int_le : (∫⁻ v in I_r, Sp v) ≤
      (∫⁻ v in I_r, (Sp v) ^ q) ^ (1 / q) * (ENNReal.ofReal (2 * r)) ^ (1 - 1 / q) := by
    have h1 := lintegral_le_rpow_mul_measure_univ_slice hae_Sp hq
    rwa [Measure.restrict_apply_univ, hIr_vol] at h1
  have hSp_lint_lt : (∫⁻ v in I_r, Sp v) < ∞ :=
    hSp_int_le.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) htop)
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr ((div_le_one hq₀).mpr hq))
        ENNReal.ofReal_ne_top))
  have hae_Sp_fin : ∀ᵐ v ∂volume.restrict I_r, Sp v < ∞ := ae_lt_top' hae_Sp hSp_lint_lt.ne
  have hint_Sp_real : IntegrableOn (fun v : ℝ ↦ ENNReal.toReal (Sp v)) I_r :=
    integrable_toReal_of_lintegral_ne_top hae_Sp hSp_lint_lt.ne
  let K : (ℝ × ℝ) × ℝ → ℝ := fun q_vxs ↦
    if 0 < q_vxs.1.1 then ‖F (uhpCoord (q_vxs.1.1, q_vxs.1.2 + q_vxs.2))‖ else 0
  have hK_meas : Measurable K := measurable_uhp_norm_piecewise hF
    (continuous_fst.comp continuous_fst) ((continuous_snd.comp continuous_fst).add continuous_snd)
  let H : ℝ → ℝ → ℝ := fun v x ↦ if 0 < v then ∫ s in J_r, ‖F (uhpCoord (v, x + s))‖ else 0
  have hH_meas : Measurable (Function.uncurry H) := by
    have heq : Function.uncurry H =
        fun vx : ℝ × ℝ ↦ ∫ s : ℝ, J_r.indicator (fun s ↦ K (vx, s)) s := by
      ext ⟨v, x⟩; by_cases hv : 0 < v
      · have hK_eq : (fun s : ℝ ↦ K ((v, x), s)) = fun s : ℝ ↦ ‖F (uhpCoord (v, x + s))‖ := by
          ext s; simp [K, hv]
        simp only [Function.uncurry, H, hv, ↓reduceIte]
        rw [hK_eq, ← integral_indicator measurableSet_Ioo]
      · simp [H, K, hv]
    rw [heq]
    exact (StronglyMeasurable.integral_prod_right'
      ((hK_meas.indicator (measurableSet_Ioo.preimage measurable_snd)).stronglyMeasurable))
      |>.measurable
  have hH_nn : ∀ v x : ℝ, 0 ≤ H v x := fun v x ↦ by
    dsimp [H]; split_ifs; · exact integral_nonneg fun _ ↦ norm_nonneg _
    · exact le_rfl
  have hH_bd_v : ∀ᵐ v ∂volume.restrict I_r,
      eLpNorm (fun x : ℝ ↦ H v x) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (2 * r) * Sp v := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_Sp_fin ⊢
    filter_upwards [hae_Sp_fin] with v hv_fin hv
    have hv₀ : 0 < v := by linarith [hv.1]
    have hHv : (fun x : ℝ ↦ H v x) = fun x : ℝ ↦ ∫ s in J_r, ‖F (uhpCoord (v, x + s))‖ := by
      ext x; dsimp [H]; exact ite_eq_left_iff.mpr fun h ↦ absurd hv₀ h
    rw [hHv]; exact eLpNorm_setIntegral_slice_shift_le hF hp hr₀ hv₀ (hv_fin hv)
  have hH_outer : eLpNorm (fun x : ℝ ↦ ∫ v in I_r, H v x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * r) * ∫⁻ v in I_r, Sp v := by
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · have haes_outer : AEStronglyMeasurable (fun x : ℝ ↦ ∫ v in I_r, H v x) volume := by
        have heq : (fun x : ℝ ↦ ∫ v in I_r, H v x) =
            fun x : ℝ ↦ ∫ v : ℝ, I_r.indicator (fun v ↦ H v x) v := by
          ext x; rw [integral_indicator measurableSet_Ioo]
        rw [heq]
        exact (StronglyMeasurable.integral_prod_right'
          (((hH_meas.comp measurable_swap).indicator
            (measurableSet_Ioo.preimage measurable_snd)).stronglyMeasurable)).aestronglyMeasurable
      rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm haes_outer]
      calc ∫⁻ x : ℝ, ‖∫ v in I_r, H v x‖ₑ
          ≤ ∫⁻ x : ℝ, ∫⁻ v in I_r, ‖H v x‖ₑ :=
            lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ v in I_r, ∫⁻ x : ℝ, ‖H v x‖ₑ :=
            (lintegral_lintegral_swap hH_meas.eNorm.aemeasurable).symm
        _ ≤ ∫⁻ v in I_r, ENNReal.ofReal (2 * r) * Sp v := by
            refine setLIntegral_mono_ae (hae_Sp.const_mul (ENNReal.ofReal (2 * r))) ?_
            rw [ae_restrict_iff' measurableSet_Ioo] at hH_bd_v
            filter_upwards [hH_bd_v] with v hv_bd hv
            have h1 := hv_bd hv
            rwa [← eLpNorm_one_eq_lintegral_eNorm (f := H v)
              (hH_meas.of_uncurry_left).aestronglyMeasurable, ← ENNReal.ofReal_one]
        _ = ENNReal.ofReal (2 * r) * ∫⁻ v in I_r, Sp v :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    · have hmem_H : ∀ᵐ v ∂volume.restrict I_r,
          MemLp (fun x : ℝ ↦ H v x) (ENNReal.ofReal p) volume := by
        filter_upwards [hH_bd_v, hae_Sp_fin] with v hv_bd hv_fin
        exact lt_of_le_of_lt hv_bd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_fin)
      have hint_H : IntegrableOn (fun v : ℝ ↦
          ENNReal.toReal (eLpNorm (fun x : ℝ ↦ H v x) (ENNReal.ofReal p) volume)) I_r := by
        refine (hint_Sp_real.const_mul (2 * r)).mono'
          ((ENNReal.measurable_toReal.comp_aemeasurable
            (measurable_eLpNorm_real_right hH_meas hH_nn hp₀).aemeasurable).aestronglyMeasurable)
          ?_
        filter_upwards [hH_bd_v, hae_Sp_fin] with v hv_bd hv_fin
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_fin.ne) hv_bd
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      refine (eLpNorm_integral_le_integral_eLpNorm hp_gt.le measurableSet_Ioo
        hH_meas hH_nn hint_H hmem_H).trans ?_
      have hle_real : (∫ v in I_r,
          ENNReal.toReal (eLpNorm (fun x : ℝ ↦ H v x) (ENNReal.ofReal p) volume)) ≤
          ∫ v in I_r, (2 * r) * ENNReal.toReal (Sp v) := by
        refine setIntegral_mono_ae_restrict hint_H (hint_Sp_real.const_mul (2 * r)) ?_
        filter_upwards [hH_bd_v, hae_Sp_fin] with v hv_bd hv_fin
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_fin.ne) hv_bd
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
      rw [integral_const_mul, ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_Sp_real
          (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [hae_Sp_fin] with v hv_fin; exact ENNReal.ofReal_toReal hv_fin.ne
  have hpoint_x : ∀ x : ℝ,
      ‖F (uhpCoord (1, x))‖ ≤ (2 / (Real.pi * r ^ 2)) * ∫ v in I_r, H v x := by
    intro x
    refine (norm_le_disk_average_box hF (y := 1) (x := x) hr₀ (by linarith : r < 1 / 2)).trans_eq ?_
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hv₀ : 0 < v := by linarith [hv.1]
    dsimp [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hv₀ h]
    let e_x : ℝ ≃ᵐ ℝ := (Homeomorph.addLeft x).toMeasurableEquiv
    have he_x : ∀ s : ℝ, e_x s = x + s := fun _ ↦ rfl
    have hmap : Measure.map e_x volume = volume := (measurePreserving_add_left volume x).map_eq
    have hpre : e_x ⁻¹' Set.Ioo (x - r) (x + r) = J_r := by ext s; simp [e_x, J_r, Set.mem_Ioo]
    have haes_u : AEStronglyMeasurable (fun u : ℝ ↦ ‖F (uhpCoord (v, u))‖)
        (Measure.map e_x volume) := by
      rw [hmap]; exact (aestronglyMeasurable_uhpCoord_slice hF hv₀).norm
    have hint_eq := setIntegral_map (s := Set.Ioo (x - r) (x + r))
      measurableSet_Ioo haes_u e_x.measurable.aemeasurable
    rw [hmap, hpre] at hint_eq
    simp_rw [he_x] at hint_eq
    exact hint_eq
  have hSp1_le : Sp 1 ≤ ENNReal.ofReal C₁ * ∫⁻ v in I_r, Sp v := by
    have h1 : Sp 1 ≤ eLpNorm (fun x : ℝ ↦ (2 / (Real.pi * r ^ 2)) * ∫ v in I_r, H v x)
        (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono_eNorm_ae
        (aestronglyMeasurable_uhpCoord_slice hF zero_lt_one) (Eventually.of_forall fun x ↦ ?_)
      rw [← ofReal_norm, Real.eNorm_of_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioo fun v _ ↦ hH_nn v x))]
      exact ENNReal.ofReal_le_ofReal (hpoint_x x)
    have h2 : eLpNorm (fun x : ℝ ↦ (2 / (Real.pi * r ^ 2)) * ∫ v in I_r, H v x)
        (ENNReal.ofReal p) volume = ENNReal.ofReal (2 / (Real.pi * r ^ 2)) *
          eLpNorm (fun x : ℝ ↦ ∫ v in I_r, H v x) (ENNReal.ofReal p) volume := by
      change eLpNorm ((2 / (Real.pi * r ^ 2)) • fun x : ℝ ↦ ∫ v in I_r, H v x) _ _ = _
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
    calc Sp 1 ≤ ENNReal.ofReal (2 / (Real.pi * r ^ 2)) *
            eLpNorm (fun x : ℝ ↦ ∫ v in I_r, H v x) (ENNReal.ofReal p) volume := h1.trans_eq h2
      _ ≤ ENNReal.ofReal (2 / (Real.pi * r ^ 2)) * (ENNReal.ofReal (2 * r) * ∫⁻ v in I_r, Sp v) :=
          mul_le_mul_of_nonneg_left hH_outer bot_le
      _ = ENNReal.ofReal C₁ * ∫⁻ v in I_r, Sp v := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  calc (Sp 1) ^ q ≤ (ENNReal.ofReal C₁ * ∫⁻ v in I_r, Sp v) ^ q :=
        ENNReal.rpow_le_rpow hSp1_le hq₀.le
    _ ≤ (ENNReal.ofReal C₁ *
          ((∫⁻ v in I_r, (Sp v) ^ q) ^ (1 / q) * (ENNReal.ofReal (2 * r)) ^ (1 - 1 / q))) ^ q :=
        ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hSp_int_le bot_le) hq₀.le
    _ = ENNReal.ofReal C * ∫⁻ v in I_r, (Sp v) ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le, ENNReal.mul_rpow_of_nonneg _ _ hq₀.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq₀.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_mul, show (1 - 1 / q) * q = q - 1 by field_simp [hq₀.ne'],
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hq)]
        calc ENNReal.ofReal (C₁ ^ q) *
              ((∫⁻ v in I_r, (Sp v) ^ q) * ENNReal.ofReal ((2 * r) ^ (q - 1)))
            = (ENNReal.ofReal (C₁ ^ q) * ENNReal.ofReal ((2 * r) ^ (q - 1))) *
                ∫⁻ v in I_r, (Sp v) ^ q := by ring
          _ = ENNReal.ofReal C * ∫⁻ v in I_r, (Sp v) ^ q := by
              rw [← ENNReal.ofReal_mul (by positivity)]

/-- **Lemma 4.5** (`\label{lem:estimate-p-norm}`, `eq:estimate-p-norm`, `ll. 702–724`):
for $\delta \in (0, 1)$ and $1 \le p, q < \infty$, there exists $C > 0$ such that for every
holomorphic $F$ on $\mathbb{C}_+$ and every $y > 0$,
$$\|F(\cdot + iy)\|_{L^p(\mathbb{R})}^q \le
  C \int_{|v - y| < y \delta^2 / 4} \|F(\cdot + iv)\|_{L^p(\mathbb{R})}^q \, \frac{dv}{v}.$$ -/
theorem slice_eLpNorm_rpow_le_Ioo {δ p q : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ),
      DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet →
      ∀ {y : ℝ}, 0 < y →
        (eLpNorm (fun x : ℝ ↦ F (uhpCoord (y, x))) (ENNReal.ofReal p) volume) ^ q ≤
          ENNReal.ofReal C *
            ∫⁻ v in Set.Ioo ((1 - δ ^ 2 / 4) * y) ((1 + δ ^ 2 / 4) * y),
              (eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) (ENNReal.ofReal p) volume) ^ q *
                ENNReal.ofReal v⁻¹ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨C₀, hC₀, hbase⟩ := slice_eLpNorm_at_one_le hδ₀ hδ₁ hp hq
  refine ⟨C₀ * (5 / 4 : ℝ), by positivity, fun F hF {y} hy ↦ ?_⟩
  let r : ℝ := δ ^ 2 / 4; have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 / 4 := by dsimp [r]; nlinarith
  let Fy : ℂ → ℂ := fun w ↦ F ((y : ℂ) * w)
  have hFy : DifferentiableOn ℂ Fy UpperHalfPlane.upperHalfPlaneSet :=
    hF.comp (differentiableOn_const (y : ℂ) |>.mul differentiableOn_id) fun w hw ↦ by
      change 0 < ((y : ℂ) * w).im; simpa using mul_pos hy hw
  have hscale : ∀ t : ℝ,
      (eLpNorm (fun x : ℝ ↦ Fy (uhpCoord (t, x))) (ENNReal.ofReal p) volume) ^ q =
        ENNReal.ofReal (y ^ (-q / p)) *
          (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y * t, u))) (ENNReal.ofReal p) volume) ^ q := by
    intro t
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ y hy.ne').toMeasurableEquiv
    have hcomp : (fun x : ℝ ↦ Fy (uhpCoord (t, x))) =
        (fun u : ℝ ↦ F (uhpCoord (y * t, u))) ∘ e := by
      ext x; have hex : e x = y * x := rfl
      simp only [Fy, Function.comp_apply, hex, uhpCoord_def, Complex.ofReal_mul]; ring_nf
    have hmap : Measure.map e volume = ENNReal.ofReal y⁻¹ • volume := by
      change Measure.map (y * ·) volume = ENNReal.ofReal y⁻¹ • volume
      rw [Real.map_volume_mul_left hy.ne', abs_of_pos (inv_pos.mpr hy)]
    rw [hcomp, eLpNorm_comp_measurableEquiv e _ (ENNReal.ofReal p) volume, hmap,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hy)).ne',
      smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hq₀.le, ← ENNReal.rpow_mul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp₀.le]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos hy, ENNReal.inv_rpow,
      ENNReal.ofReal_rpow_of_pos hy, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hy _),
      ← Real.rpow_neg hy.le]
    congr 2; ring
  have h1 := hbase Fy hFy
  rw [hscale 1, mul_one] at h1; simp_rw [hscale] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm] at h1
  have hpos_pow : ENNReal.ofReal (y ^ (-q / p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy _)).ne'
  have h2 : (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y, u))) (ENNReal.ofReal p) volume) ^ q ≤
      ENNReal.ofReal C₀ *
        ∫⁻ t in Set.Ioo (1 - r) (1 + r),
          (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y * t, u))) (ENNReal.ofReal p) volume) ^ q :=
    (ENNReal.mul_le_mul_iff_right hpos_pow ENNReal.ofReal_ne_top).mp h1
  let ev : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ y hy.ne').toMeasurableEquiv
  have hev : ∀ t : ℝ, ev t = y * t := fun _ ↦ rfl
  have hmapv : Measure.map ev volume = ENNReal.ofReal y⁻¹ • volume := by
    change Measure.map (y * ·) volume = ENNReal.ofReal y⁻¹ • volume
    rw [Real.map_volume_mul_left hy.ne', abs_of_pos (inv_pos.mpr hy)]
  have hprev : ev ⁻¹' Set.Ioo ((1 - r) * y) ((1 + r) * y) = Set.Ioo (1 - r) (1 + r) := by
    ext t; simp only [Set.mem_preimage, hev, Set.mem_Ioo]
    exact ⟨fun ⟨hl, hu⟩ ↦ ⟨(mul_lt_mul_iff_of_pos_left hy).mp (by linarith),
        (mul_lt_mul_iff_of_pos_left hy).mp (by linarith)⟩,
      fun ⟨hl, hu⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  let G_pos : ℝ → ℝ → ℝ := fun v u ↦ if 0 < v then ‖F (uhpCoord (v, u))‖ else 0
  have hG_pos_meas : Measurable (Function.uncurry G_pos) :=
    measurable_uhp_norm_piecewise hF continuous_fst continuous_snd
  have hmeas_slice : Measurable
      (fun v : ℝ ↦ (eLpNorm (fun u : ℝ ↦ G_pos v u) (ENNReal.ofReal p) volume) ^ q) :=
    (measurable_eLpNorm_real_right hG_pos_meas
      (fun v u ↦ by dsimp [G_pos]; split_ifs <;> positivity) hp₀).pow_const q
  have hslice_eq : ∀ {v : ℝ}, 0 < v →
      (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q =
        (eLpNorm (fun u : ℝ ↦ G_pos v u) (ENNReal.ofReal p) volume) ^ q := by
    intro v hv
    have hfn : (fun u : ℝ ↦ G_pos v u) = fun u : ℝ ↦ ‖F (uhpCoord (v, u))‖ := by
      ext u; dsimp [G_pos]; exact ite_eq_left_iff.mpr fun h ↦ absurd hv h
    rw [hfn, eLpNorm_norm (hf := aestronglyMeasurable_uhpCoord_slice hF hv)]
  have hchg : (∫⁻ t in Set.Ioo (1 - r) (1 + r),
      (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y * t, u))) (ENNReal.ofReal p) volume) ^ q) =
      ENNReal.ofReal y⁻¹ *
        ∫⁻ v in Set.Ioo ((1 - r) * y) ((1 + r) * y),
          (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q := by
    rw [setLIntegral_congr_fun measurableSet_Ioo
        fun t ht ↦ hslice_eq (mul_pos hy (by linarith [ht.1])),
      setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ hslice_eq (by nlinarith [hv.1]),
      ← hprev]
    simp_rw [← hev]
    rw [← setLIntegral_map measurableSet_Ioo hmeas_slice ev.measurable,
      hmapv, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  refine h2.trans ?_
  rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul hC₀.le,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun v hv ↦ ?_)
  have hv₀ : 0 < v := by nlinarith [hv.1]
  have hv_le : C₀ * y⁻¹ ≤ C₀ * (5 / 4 : ℝ) * v⁻¹ := by
    have hv_up : v ≤ (5 / 4 : ℝ) * y := by nlinarith [hv.2]
    have hinv : y⁻¹ ≤ (5 / 4 : ℝ) * v⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hy, mul_comm, ← mul_assoc, ← div_eq_mul_inv, one_le_div hv₀]
      linarith
    calc C₀ * y⁻¹ ≤ C₀ * ((5 / 4 : ℝ) * v⁻¹) := mul_le_mul_of_nonneg_left hinv hC₀.le
      _ = C₀ * (5 / 4 : ℝ) * v⁻¹ := by ring
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
    mul_comm ((eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) (ENNReal.ofReal p) volume) ^ q)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hv_le) bot_le

end SliceSamplingBound

/-! ### 2. Product-Measure Helpers and Per-Strip Inner Whitney Lattice Bound -/

section InnerLatticeBound

lemma aestronglyMeasurable_uhpCoord_prod {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet) :
    AEStronglyMeasurable (fun vu : ℝ × ℝ ↦ F (uhpCoord vu))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have h1 := aestronglyMeasurable_uhpCoord_of_differentiableOn (fun _ ↦ 1) 0 hF
  have hmeas_eq : uhpVerticalMeasure (fun _ : ℝ ↦ (1 : ℝ)) 0 = volume.restrict (Set.Ioi 0) := by
    rw [uhpVerticalMeasure_def]; simp
  rwa [hmeas_eq] at h1

lemma lintegral_indicator_prod_Ioi {S : Set (ℝ × ℝ)}
    (hSsub : S ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) (g : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ vu : ℝ × ℝ, S.indicator g vu ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ∫⁻ vu : ℝ × ℝ, S.indicator g vu ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hmeas_prod : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    Measure.restrict_prod_eq_prod_univ (Set.Ioi (0 : ℝ))
  rw [hmeas_prod, ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  refine lintegral_congr fun vu ↦ ?_
  by_cases hvu : vu ∈ S
  · rw [Set.indicator_of_mem hvu, Set.indicator_of_mem (hSsub hvu), Set.indicator_of_mem hvu]
  · rw [Set.indicator_of_notMem hvu]; simp [Set.indicator_apply, hvu]

lemma lintegral_slice_ofReal_rpow_eq {F : ℂ → ℂ} {p v : ℝ} (hp₀ : 0 < p)
    (hsm : AEStronglyMeasurable (fun u : ℝ ↦ F (uhpCoord (v, u))) volume) :
    (∫⁻ u : ℝ, ENNReal.ofReal (‖F (uhpCoord (v, u))‖ ^ p)) =
      (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ p := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top hsm,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp₀.le, one_div,
    ENNReal.rpow_inv_rpow hp₀.ne']
  refine lintegral_congr fun u ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]

lemma eMixedUhNorm_rpow_eq_lintegral {w : ℝ → ℝ} {α p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet) :
    (eMixedUhNorm w α p q F) ^ q =
      ∫⁻ y : ℝ, (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y, u))) (ENNReal.ofReal p) volume) ^ q
        ∂(uhpVerticalMeasure w α) := by
  have hsm_outer : AEMeasurable
      (fun y : ℝ ↦ eLpNorm (fun u : ℝ ↦ F (uhpCoord (y, u))) (ENNReal.ofReal p) volume)
      (uhpVerticalMeasure w α) :=
    aemeasurable_slice_eLpNorm_of_continuousOn (g := fun y u ↦ F (uhpCoord (y, u))) hp₀
      (uhpVerticalMeasure_compl_Ioi _ _)
      (hF.continuousOn.comp continuous_uhpCoord.continuousOn
        fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv)
  rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq₀).ne' ENNReal.ofReal_ne_top
      hsm_outer.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq₀.le, one_div,
    ENNReal.rpow_inv_rpow hq₀.ne']
  refine lintegral_congr fun y ↦ ?_; rw [eNorm_eq_self]

/-- Per-strip inner Whitney lattice $\ell^p$ estimate (`thm:sampling`, `ll. 737–745`):
for fixed $j \in \mathbb{Z}$, $\sum_{l \in \mathbb{Z}} |F(z_{l,j})|^p$ is bounded by a
constant multiple of $2^{-\gamma j} \|F(\cdot + i (1 - \delta^2 / 20) 2^{\gamma j})\|_{L^p}^p$. -/
lemma tsum_whitneyLattice_slice_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (ε : Bool × Bool) (k : ℝ) {F : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F)
    {C_a : ℝ} (hC_a : 0 < C_a)
    (hball_est : ∀ (G : ℂ → ℂ), DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet →
      ∀ (r : ℝ), 0 < r → r < 1 → ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        ENNReal.ofReal (‖G z‖ ^ p) ≤
          ENNReal.ofReal (C_a * r ^ (-2 : ℝ)) *
            ∫⁻ vu : ℝ × ℝ,
              (bergmanBall r z).indicator
                (fun w ↦ ENNReal.ofReal (‖G w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
              ∂(volume.prod volume)) (j : ℤ) :
    (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ≤
      ENNReal.ofReal ((C_a * (δ ^ 2 / 80) ^ (-2 : ℝ) * (400 / 361 : ℝ)) *
          (δ ^ 2 / 10) * (whitneyY γ j)⁻¹) *
        (eLpNorm (fun u : ℝ ↦ F (uhpCoord ((1 - δ ^ 2 / 20) * whitneyY γ j, u)))
          (ENNReal.ofReal p) volume) ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hd₂₁ : δ ^ 2 < 1 := by nlinarith
  let r_b : ℝ := δ ^ 2 / 80; have hrb₀ : 0 < r_b := by dsimp [r_b]; positivity
  have hrb₁ : r_b < 1 := by dsimp [r_b]; linarith
  let lam : ℝ := 1 - δ ^ 2 / 20; have hlam_lo : (19 / 20 : ℝ) < lam := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  let C₁ : ℝ := C_a * r_b ^ (-2 : ℝ) * (400 / 361 : ℝ)
  have hant := antitoneOn_slice_eLpNorm hΦ hα hp.le hq.le ε k hf
  have hsm_prod := aestronglyMeasurable_uhpCoord_prod hf.1
  have hyj_pos : 0 < whitneyY γ j := whitneyY_pos γ j
  have hbox_bound : ∀ l : ℤ,
      (∫⁻ vu : ℝ × ℝ,
        (bergmanBall r_b (whitneyLattice δ γ l j)).indicator
          (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
        ∂(volume.prod volume)) ≤
      ENNReal.ofReal ((400 / 361 : ℝ) * (whitneyY γ j) ^ (-2 : ℝ)) *
        ∫⁻ vu : ℝ × ℝ,
          (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
            (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu
          ∂((volume.restrict (Set.Ioi 0)).prod volume) := by
    intro l
    let B_lj : Set (ℝ × ℝ) := whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j
    have hBlj_sub : B_lj ⊆ Set.Ioi 0 ×ˢ Set.univ :=
      fun _ hvu ↦ ⟨(whitneyIntervalJ'_subset_Ioi δ γ j) hvu.1, Set.mem_univ _⟩
    rw [← lintegral_indicator_prod_Ioi hBlj_sub, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun vu ↦ ?_
    by_cases hball : uhpCoord vu ∈ bergmanBall r_b (whitneyLattice δ γ l j)
    · have hbox := bergmanBall_subset_whitneyBox' hδ₀ hδ₁ l j hball
      have hvu1 : vu.1 ∈ whitneyIntervalJ' δ γ j := by simpa [uhpCoord_im] using hbox.2
      have hvu2 : vu.2 ∈ whitneyIntervalI' δ γ l j := by simpa [uhpCoord_re] using hbox.1
      rw [Set.indicator_of_mem hball, Set.indicator_of_mem (⟨hvu1, hvu2⟩ : vu ∈ B_lj),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hv_lo : (19 / 20 : ℝ) * whitneyY γ j ≤ vu.1 := by
        have h1 := one_sub_sq_div_20_mul_whitneyY_lt_of_mem_whitneyIntervalJ' (by linarith) hvu1
        have h2 : (19 / 20 : ℝ) * whitneyY γ j ≤ (1 - δ ^ 2 / 20) * whitneyY γ j :=
          mul_le_mul_of_nonneg_right hlam_lo.le hyj_pos.le
        linarith
      have hv_pow : vu.1 ^ (-2 : ℝ) ≤ (400 / 361 : ℝ) * (whitneyY γ j) ^ (-2 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (19 / 20) * whitneyY γ j)
          hv_lo (by norm_num : (-2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by norm_num) hyj_pos.le] at h1
        have h2 : ((19 / 20 : ℝ) ^ (-2 : ℝ)) = 400 / 361 := by norm_num
        rwa [h2] at h1
      calc ‖F (uhpCoord vu)‖ ^ p * (uhpCoord vu).im ^ (-2 : ℝ)
          = ‖F (uhpCoord vu)‖ ^ p * vu.1 ^ (-2 : ℝ) := by simp [uhpCoord_im]
        _ ≤ ‖F (uhpCoord vu)‖ ^ p * ((400 / 361 : ℝ) * (whitneyY γ j) ^ (-2 : ℝ)) := by gcongr
        _ = (400 / 361 : ℝ) * (whitneyY γ j) ^ (-2 : ℝ) * ‖F (uhpCoord vu)‖ ^ p := by ring
    · simp [hball]
  have hterm_l : ∀ l : ℤ,
      ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p) ≤
        ENNReal.ofReal (C₁ * (whitneyY γ j) ^ (-2 : ℝ)) *
          ∫⁻ vu : ℝ × ℝ,
            (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
              (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu
            ∂((volume.restrict (Set.Ioi 0)).prod volume) := by
    intro l
    calc ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)
        ≤ ENNReal.ofReal (C_a * r_b ^ (-2 : ℝ)) *
            ∫⁻ vu : ℝ × ℝ,
              (bergmanBall r_b (whitneyLattice δ γ l j)).indicator
                (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
              ∂(volume.prod volume) :=
          hball_est F hf.1 r_b hrb₀ hrb₁ _ (whitneyLattice_mem_upperHalfPlaneSet δ γ l j)
      _ ≤ ENNReal.ofReal (C_a * r_b ^ (-2 : ℝ)) *
            (ENNReal.ofReal ((400 / 361 : ℝ) * (whitneyY γ j) ^ (-2 : ℝ)) *
              ∫⁻ vu : ℝ × ℝ,
                (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
                  (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu
                ∂((volume.restrict (Set.Ioi 0)).prod volume)) :=
          mul_le_mul_of_nonneg_left (hbox_bound l) bot_le
      _ = ENNReal.ofReal (C₁ * (whitneyY γ j) ^ (-2 : ℝ)) *
            ∫⁻ vu : ℝ × ℝ,
              (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
                (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu
              ∂((volume.restrict (Set.Ioi 0)).prod volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; dsimp [C₁]; ring
  have hmeas_g : AEMeasurable (fun vu : ℝ × ℝ ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p))
      ((volume.restrict (Set.Ioi 0)).prod volume) :=
    (hsm_prod.norm.aemeasurable.pow_const p).ennreal_ofReal
  have hpoint_l : ∀ vu : ℝ × ℝ,
      (∑' l : ℤ, (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
        (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu) ≤
      (whitneyIntervalJ' δ γ j ×ˢ Set.univ).indicator
        (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu := by
    intro vu
    by_cases hv : vu.1 ∈ whitneyIntervalJ' δ γ j
    · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hv, Set.mem_univ _⟩)]
      by_cases hex : ∃ l₀ : ℤ, vu.2 ∈ whitneyIntervalI' δ γ l₀ j
      · obtain ⟨l₀, hl₀⟩ := hex
        rw [tsum_eq_single l₀]
        · exact (Set.indicator_of_mem (Set.mem_prod.mpr ⟨hv, hl₀⟩) _).le
        · intro l hne
          exact Set.indicator_of_notMem
            (s := whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j)
            (fun h ↦ Set.disjoint_left.mp (pairwise_disjoint_whitneyIntervalI' δ γ j hne)
              (Set.mem_prod.mp h).2 hl₀) _
      · push Not at hex
        have hzero : (fun l : ℤ ↦
            (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
              (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu) = 0 := by
          ext l
          exact Set.indicator_of_notMem
            (s := whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j)
            (fun h ↦ hex l (Set.mem_prod.mp h).2) _
        rw [hzero]; change (∑' _ : ℤ, (0 : ℝ≥0∞)) ≤ _; rw [tsum_zero]; exact zero_le
    · have hzero : (fun l : ℤ ↦
          (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
            (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu) = 0 := by
        ext l
        exact Set.indicator_of_notMem
          (s := whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j)
          (fun h ↦ hv (Set.mem_prod.mp h).1) _
      rw [hzero]; change (∑' _ : ℤ, (0 : ℝ≥0∞)) ≤ _; rw [tsum_zero]; exact zero_le
  calc (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p))
      ≤ ∑' l : ℤ, ENNReal.ofReal (C₁ * (whitneyY γ j) ^ (-2 : ℝ)) *
          ∫⁻ vu : ℝ × ℝ,
            (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
              (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu
            ∂((volume.restrict (Set.Ioi 0)).prod volume) := tsum_le_tsum hterm_l
    _ = ENNReal.ofReal (C₁ * (whitneyY γ j) ^ (-2 : ℝ)) *
          ∫⁻ vu : ℝ × ℝ, ∑' l : ℤ,
            (whitneyIntervalJ' δ γ j ×ˢ whitneyIntervalI' δ γ l j).indicator
              (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) vu
            ∂((volume.restrict (Set.Ioi 0)).prod volume) := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum fun l ↦ hmeas_g.indicator
          ((measurableSet_whitneyIntervalJ' δ γ j).prod
            (measurableSet_whitneyIntervalI' δ γ l j))]
    _ ≤ ENNReal.ofReal (C₁ * (whitneyY γ j) ^ (-2 : ℝ)) *
          ∫⁻ v : ℝ, (∫⁻ u : ℝ,
            (whitneyIntervalJ' δ γ j ×ˢ Set.univ).indicator
              (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) (v, u))
            ∂(volume.restrict (Set.Ioi 0)) := by
        rw [← MeasureTheory.lintegral_prod _ (hmeas_g.indicator
          ((measurableSet_whitneyIntervalJ' δ γ j).prod MeasurableSet.univ))]
        exact mul_le_mul_of_nonneg_left (lintegral_mono hpoint_l) bot_le
    _ ≤ ENNReal.ofReal (C₁ * (whitneyY γ j) ^ (-2 : ℝ)) *
          (ENNReal.ofReal ((δ ^ 2 / 10) * whitneyY γ j) *
            (eLpNorm (fun u : ℝ ↦ F (uhpCoord (lam * whitneyY γ j, u)))
              (ENNReal.ofReal p) volume) ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have h_ae : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)),
            (∫⁻ u : ℝ, (whitneyIntervalJ' δ γ j ×ˢ Set.univ).indicator
              (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) (v, u)) ≤
            (whitneyIntervalJ' δ γ j).indicator
              (fun _ ↦ (eLpNorm (fun u : ℝ ↦ F (uhpCoord (lam * whitneyY γ j, u)))
                (ENNReal.ofReal p) volume) ^ p) v := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          by_cases hvj : v ∈ whitneyIntervalJ' δ γ j
          · rw [Set.indicator_of_mem hvj]
            have heq_u : (fun u : ℝ ↦ (whitneyIntervalJ' δ γ j ×ˢ Set.univ).indicator
                (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) (v, u)) =
                fun u : ℝ ↦ ENNReal.ofReal (‖F (uhpCoord (v, u))‖ ^ p) := by
              ext u; exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨hvj, Set.mem_univ u⟩) _
            rw [heq_u, lintegral_slice_ofReal_rpow_eq hp₀
              (aestronglyMeasurable_uhpCoord_slice hf.1 hv)]
            have hlam_le : lam * whitneyY γ j ≤ v :=
              (one_sub_sq_div_20_mul_whitneyY_lt_of_mem_whitneyIntervalJ' (by linarith) hvj).le
            exact ENNReal.rpow_le_rpow
              (hant (Set.mem_Ioi.mpr (mul_pos hlam_pos hyj_pos)) hv hlam_le) hp₀.le
          · have hzero : (fun u : ℝ ↦ (whitneyIntervalJ' δ γ j ×ˢ Set.univ).indicator
                (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p)) (v, u)) = 0 := by
              ext u; exact Set.indicator_of_notMem (fun h ↦ hvj (Set.mem_prod.mp h).1) _
            simp [hvj]
        refine (lintegral_mono_ae h_ae).trans ?_
        rw [lintegral_indicator (measurableSet_whitneyIntervalJ' δ γ j),
          Measure.restrict_restrict_of_subset (whitneyIntervalJ'_subset_Ioi δ γ j),
          setLIntegral_const, whitneyIntervalJ'_eq_Ioo (by linarith) j, Real.volume_Ioo]
        have hlen : (1 + δ ^ 2 / 20) * whitneyY γ j - (1 - δ ^ 2 / 20) * whitneyY γ j =
            (δ ^ 2 / 10) * whitneyY γ j := by ring
        rw [hlen, mul_comm]
    _ = ENNReal.ofReal (C₁ * (δ ^ 2 / 10) * (whitneyY γ j)⁻¹) *
          (eLpNorm (fun u : ℝ ↦ F (uhpCoord (lam * whitneyY γ j, u)))
            (ENNReal.ofReal p) volume) ^ p := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
        have hy_pow : (whitneyY γ j) ^ (-2 : ℝ) * whitneyY γ j = (whitneyY γ j)⁻¹ := by
          nth_rw 2 [← Real.rpow_one (whitneyY γ j)]
          rw [← Real.rpow_add hyj_pos, show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]
        calc C₁ * (whitneyY γ j) ^ (-2 : ℝ) * ((δ ^ 2 / 10) * whitneyY γ j)
            = C₁ * (δ ^ 2 / 10) * ((whitneyY γ j) ^ (-2 : ℝ) * whitneyY γ j) := by ring
          _ = C₁ * (δ ^ 2 / 10) * (whitneyY γ j)⁻¹ := by rw [hy_pow]

end InnerLatticeBound

end
end Papers.arxiv_2401_02507
