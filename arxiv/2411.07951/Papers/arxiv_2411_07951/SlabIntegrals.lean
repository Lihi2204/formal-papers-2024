module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.RadialBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ball and Cylindrical Slab Integral Bounds for Premoselli–Vétois Estimates

Radial inner-ball estimates (`B(ξ_{t,0}, (2k)⁻¹)`), cylindrical `(x₂, (x₁, x₃))` Fubini slab
estimates on `Ω₁ ∩ B(0, 2) \ B(ξ_{t,0}, (2k)⁻¹)`, and the `γ = 0` slab estimate for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.pv_ball_radial_bound`, `pv_ball_bound`,
  `rpow_half_mul_f2_zero`:
  inner radial estimate near `ξ_{t,0}`.
* `splitCoord1`, `center2`, `max_half_le_norm_sub_xi0`, `abs_coord1_le_of_mem_Omega1_ball`,
  `slabRadWeightHi`, `slabRadWeight`, `slab_max_bound_hi`, `slab_max_bound`,
  `pv_slab_gamma_zero`:
  cylindrical slab width bound `|x₂| ≤ 16 / k` on `Ω₁ ∩ B(0, 2)`, radial weight bounds, and
  the `γ = 0` slab estimate.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Ball and slab bounds for Lemma `\ref{L.PremoselliVetois}` (L812–840).

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Inner-Ball Radial Estimates near `ξ_{t,0}` -/

private lemma pv_ball_small_rpow_le {ε ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν) :
    ∫⁻ r in Ioo 0 (2 * ε), ENNReal.ofReal (r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(ν / 2))) ≤
      ENNReal.ofReal (8 * ε ^ (3 - ν)) := by
  have hpt : ∀ r ∈ Ioo (0 : ℝ) (2 * ε),
      r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(ν / 2)) ≤ 4 * ε ^ (2 - ν) := fun r hr ↦ by
    have h1 := rpow_neg_half_sq_add_le_left (b := r) hε hν
    have hr2 : r ^ 2 ≤ 4 * ε ^ 2 := by nlinarith [hr.1, hr.2]
    calc r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(ν / 2)) ≤ (4 * ε ^ 2) * ε ^ (-ν) := by gcongr
      _ = 4 * ε ^ (2 : ℝ) * ε ^ (-ν) := by rw [Real.rpow_two]
      _ = 4 * ε ^ (2 - ν) := by rw [mul_assoc, ← Real.rpow_add hε, sub_eq_add_neg]
  calc ∫⁻ r in Ioo 0 (2 * ε), ENNReal.ofReal (r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(ν / 2)))
      ≤ ENNReal.ofReal (4 * ε ^ (2 - ν)) * volume (Ioo 0 (2 * ε)) :=
        (setLIntegral_mono' measurableSet_Ioo fun r hr ↦
          ENNReal.ofReal_le_ofReal (hpt r hr)).trans_eq (setLIntegral_const _ _)
    _ = ENNReal.ofReal (8 * ε ^ (3 - ν)) := by
        rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [show (3 - ν : ℝ) = (2 - ν) + 1 by ring, Real.rpow_add hε, Real.rpow_one]
        ring

/-- Inner radial integral bound `ε^{ν/2} ∫_0^{(2k)⁻¹} r² (ε² + r²)^{-ν/2} dr ≤ C f₂(δ, k, ν, 0)`
for `ε = t δ_β < 1/2`. -/
theorem pv_ball_radial_bound {ν : ℝ} (hν : 0 ≤ ν) (_hν6 : ν ≤ 6)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ (k : ℕ), 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ∈ Set.Icc a b → t * deltaBeta β < 1 / 2 →
      ENNReal.ofReal ((t * deltaBeta β) ^ (ν / 2)) *
          ∫⁻ r in Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹),
            ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(ν / 2))) ≤
        ENNReal.ofReal (C * f2 (deltaBeta β) k ν 0) := by
  have hb : 0 < b := ha.trans hab
  have hpt_far {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
      r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(ν / 2)) ≤ r ^ (2 - ν) :=
    (mul_le_mul_of_nonneg_left (rpow_neg_half_sq_add_le_right (a := ε) hr hν)
      (sq_nonneg r)).trans_eq (by rw [← Real.rpow_two, ← Real.rpow_add hr, sub_eq_add_neg])
  have hε_rpow {t β p : ℝ} (ht : t ∈ Set.Icc a b) (hβ : β < -Real.sqrt 2) (hp : 0 ≤ p) :
      (t * deltaBeta β) ^ p ≤ b ^ p * deltaBeta β ^ p :=
    (Real.rpow_le_rpow (mul_nonneg (ha.trans_le ht.1).le (deltaBeta_pos hβ).le)
      (mul_le_mul_of_nonneg_right ht.2 (deltaBeta_pos hβ).le) hp).trans_eq
      (Real.mul_rpow hb.le (deltaBeta_pos hβ).le)
  by_cases h3 : ν < 3
  · refine ⟨b ^ (ν / 2) * (2 ^ (ν - 3) / (3 - ν)), by positivity, fun k hk β hβ t ht _ ↦ ?_⟩
    have hε_pos : 0 < t * deltaBeta β := mul_pos (ha.trans_le ht.1) (deltaBeta_pos hβ)
    have hint : ∫⁻ r in Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹), ENNReal.ofReal (r ^ (2 - ν)) ≤
        ENNReal.ofReal (2 ^ (ν - 3) / (3 - ν) * (k : ℝ) ^ (ν - 3)) := by
      have hk0 : (0 : ℝ) < k := by positivity
      refine (lintegral_Ioo_rpow_of_neg_one_lt (s := 2 - ν) (by linarith) le_rfl
        (by positivity : (0 : ℝ) ≤ (2 * k : ℝ)⁻¹)).trans_eq (congrArg ENNReal.ofReal ?_)
      rw [show (2 - ν) + 1 = 3 - ν by ring, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), show -(3 - ν) = ν - 3 by ring,
        Real.mul_rpow (by norm_num) hk0.le]; ring
    calc ENNReal.ofReal ((t * deltaBeta β) ^ (ν / 2)) * _
        ≤ ENNReal.ofReal ((t * deltaBeta β) ^ (ν / 2) *
            (2 ^ (ν - 3) / (3 - ν) * (k : ℝ) ^ (ν - 3))) := by
          rw [ENNReal.ofReal_mul (by positivity)]; gcongr
          exact (setLIntegral_mono' measurableSet_Ioo fun r hr ↦
            ENNReal.ofReal_le_ofReal (hpt_far hε_pos hr.1)).trans hint
      _ ≤ ENNReal.ofReal (b ^ (ν / 2) * (2 ^ (ν - 3) / (3 - ν)) * f2 (deltaBeta β) k ν 0) := by
          refine ENNReal.ofReal_le_ofReal ?_; rw [f2_def]; split_ifs; rw [add_zero]
          exact (mul_le_mul_of_nonneg_right (hε_rpow ht hβ (by positivity))
            (by positivity)).trans_eq (by ring)
  · by_cases heq3 : ν = 3
    · subst heq3
      let K : ℝ := b ^ (3 / 2 : ℝ) * (8 + (max (-Real.log a) 0) / 2 + 1)
      refine ⟨K, by positivity, fun k hk β hβ t ht htδ ↦ ?_⟩
      set ε := t * deltaBeta β
      have hε_pos : 0 < ε := mul_pos (ha.trans_le ht.1) (deltaBeta_pos hβ)
      have hk_le : (2 * k : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k))
      have hsub : Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹) ⊆ Ioo 0 (2 * ε) ∪ Ioo ε 1 := fun r hr ↦ by
        by_cases hre : r ≤ ε
        · exact Or.inl ⟨hr.1, by linarith⟩
        · exact Or.inr ⟨not_le.mp hre, hr.2.trans_le hk_le⟩
      have hI1 : ∫⁻ r in Ioo 0 (2 * ε),
            ENNReal.ofReal (r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(3 / 2 : ℝ))) ≤ ENNReal.ofReal 8 := by
        simpa using pv_ball_small_rpow_le hε_pos (by norm_num : (0 : ℝ) ≤ 3)
      have hI2 : ∫⁻ r in Ioo ε 1,
            ENNReal.ofReal (r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(3 / 2 : ℝ))) ≤
          ENNReal.ofReal (-Real.log ε) :=
        (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal
          ((hpt_far hε_pos (hε_pos.trans hr.1)).trans_eq
            (by rw [show (2 - (3 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]))).trans
          (by rw [lintegral_Ioo_inv_eq hε_pos (by linarith), one_div, Real.log_inv])
      have hneg_log_nn : 0 ≤ -Real.log ε := by
        rw [← Real.log_inv]; exact Real.log_nonneg ((one_le_inv₀ hε_pos).mpr (by linarith))
      have hlog_bd : 8 + (-Real.log ε) ≤
          (8 + (max (-Real.log a) 0) / 2 + 1) * |Real.log (deltaBeta β)| := by
        have hlog_pos : 2 < |Real.log (deltaBeta β)| := two_lt_abs_log_deltaBeta hβ
        have hm : 0 ≤ max (-Real.log a) 0 := le_max_right _ _
        have hlt_a : -Real.log t ≤ max (-Real.log a) 0 :=
          (neg_le_neg (Real.log_le_log ha ht.1)).trans (le_max_left _ _)
        have hlog_e : -Real.log ε = -Real.log t + |Real.log (deltaBeta β)| := by
          rw [Real.log_mul (ha.trans_le ht.1).ne' (deltaBeta_pos hβ).ne',
            abs_log_deltaBeta_eq_neg_log hβ]; ring
        have h2a : 8 + max (-Real.log a) 0 ≤
            (8 + (max (-Real.log a) 0) / 2) * |Real.log (deltaBeta β)| := by nlinarith
        linarith
      calc ENNReal.ofReal (ε ^ (3 / 2 : ℝ)) * _
          ≤ ENNReal.ofReal (ε ^ (3 / 2 : ℝ)) *
              (ENNReal.ofReal 8 + ENNReal.ofReal (-Real.log ε)) :=
            mul_le_mul_of_nonneg_left ((lintegral_mono_set hsub).trans
              ((lintegral_union_le _ _ _).trans (add_le_add hI1 hI2))) zero_le
        _ = ENNReal.ofReal (ε ^ (3 / 2 : ℝ) * (8 + (-Real.log ε))) := by
            rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 8) hneg_log_nn,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]
        _ ≤ ENNReal.ofReal (K * f2 (deltaBeta β) k 3 0) := by
            refine ENNReal.ofReal_le_ofReal ?_; rw [f2_def]; split_ifs with heq
            · rw [add_zero]
              have hnn1 : 0 ≤ 8 + (-Real.log ε) := by linarith
              have hnn2 : 0 ≤ b ^ (3 / 2 : ℝ) * deltaBeta β ^ (3 / 2 : ℝ) :=
                mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
              exact (mul_le_mul (hε_rpow ht hβ (by positivity)) hlog_bd hnn1 hnn2).trans_eq
                (by dsimp only [K]; ring)
            · exact absurd rfl heq
    · have hgt : 3 < ν := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm heq3)
      let K : ℝ := b ^ (3 - ν / 2) * (8 + (ν - 3)⁻¹)
      refine ⟨K, by positivity, fun k hk β hβ t ht _ ↦ ?_⟩
      set ε := t * deltaBeta β
      have hε_pos : 0 < ε := mul_pos (ha.trans_le ht.1) (deltaBeta_pos hβ)
      have hsub : Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹) ⊆ Ioo 0 (2 * ε) ∪ Ioi ε := fun r hr ↦ by
        by_cases hre : r ≤ ε
        · exact Or.inl ⟨hr.1, by linarith⟩
        · exact Or.inr (not_le.mp hre)
      have hI2 : ∫⁻ r in Ioi ε, ENNReal.ofReal (r ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(ν / 2))) ≤
          ENNReal.ofReal (ε ^ (3 - ν) / (ν - 3)) := by
        refine (setLIntegral_mono' measurableSet_Ioi fun r hr ↦
          ENNReal.ofReal_le_ofReal (hpt_far hε_pos (hε_pos.trans hr))).trans ?_
        rw [lintegral_Ioi_rpow_le (s := 2 - ν) (by linarith) hε_pos]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [show 2 - ν + 1 = -(ν - 3) by ring, neg_div_neg_eq,
          show -(ν - 3) = 3 - ν by ring, div_eq_mul_inv]
      calc ENNReal.ofReal (ε ^ (ν / 2)) * _
          ≤ ENNReal.ofReal (ε ^ (ν / 2)) *
              (ENNReal.ofReal (8 * ε ^ (3 - ν)) + ENNReal.ofReal (ε ^ (3 - ν) / (ν - 3))) :=
            mul_le_mul_of_nonneg_left ((lintegral_mono_set hsub).trans
              ((lintegral_union_le _ _ _).trans
                (add_le_add (pv_ball_small_rpow_le hε_pos hν) hI2))) zero_le
        _ = ENNReal.ofReal (ε ^ (ν / 2) * (8 * ε ^ (3 - ν) + ε ^ (3 - ν) / (ν - 3))) := by
            rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 8 * ε ^ (3 - ν))
                (by positivity : (0 : ℝ) ≤ ε ^ (3 - ν) / (ν - 3)),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]
        _ ≤ ENNReal.ofReal (K * f2 (deltaBeta β) k ν 0) := by
            refine ENNReal.ofReal_le_ofReal ?_; rw [f2_def]; split_ifs
            have hpow : ε ^ (ν / 2) * ε ^ (3 - ν) = ε ^ (3 - ν / 2) := by
              rw [← Real.rpow_add hε_pos]; congr 1; ring
            calc ε ^ (ν / 2) * (8 * ε ^ (3 - ν) + ε ^ (3 - ν) / (ν - 3))
                = (8 + (ν - 3)⁻¹) * ε ^ (3 - ν / 2) := by rw [← hpow]; ring
              _ ≤ (8 + (ν - 3)⁻¹) * (b ^ (3 - ν / 2) * deltaBeta β ^ (3 - ν / 2)) := by
                  gcongr; exact hε_rpow ht hβ (by linarith)
              _ = _ := by dsimp only [K]; ring_nf

/-- Multiplicative identity `δ^{γ/2} f₂(δ, k, ν, 0) = f₂(δ, k, ν, γ)` for `δ > 0`. -/
theorem rpow_half_mul_f2_zero {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (ν γ : ℝ) :
    δ ^ (γ / 2) * f2 δ k ν 0 = f2 δ k ν γ := by
  rw [f2_def, f2_def]; split_ifs <;> simp only [add_zero, zero_sub]
  · rw [← mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
  · rw [← mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
  · rw [← Real.rpow_add hδ]; congr 1; ring

private lemma pv_ball_radial_setLIntegral_le {k : ℕ} [NeZero k] (t β ν : ℝ) :
    ∫⁻ x in Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹),
        ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β 0‖ ^ 2) ^ (-(ν / 2))) ≤
      ENNReal.ofReal (sphereVol 3) * ∫⁻ r in Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹),
        ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(ν / 2))) := by
  let S := Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹)
  let g : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)).indicator fun r ↦
    ENNReal.ofReal (((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(ν / 2)))
  have hg : Measurable g :=
    ((measurable_const.add (measurable_id.pow_const 2)).pow_const _).ennreal_ofReal.indicator
      measurableSet_Ioo
  have hle1 : ∫⁻ x in S,
        ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β 0‖ ^ 2) ^ (-(ν / 2))) ≤
      ∫⁻ x, g ‖x - xi k t β 0‖ := by
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
    have hne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ xi k t β 0 :=
      compl_mem_ae_iff.mpr (measure_singleton (xi k t β 0))
    filter_upwards [ae_restrict_of_ae hne,
      ae_restrict_mem ((measurableSet_Omega1 k t β).inter measurableSet_ball)] with x hx0 hx
    have hn : ‖x - xi k t β 0‖ ∈ Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹) :=
      ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hx0), by simpa [mem_ball, dist_eq_norm] using hx.2⟩
    simp only [g, indicator_of_mem hn, le_refl]
  have hrew : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (3 - 1)) * g r =
      ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)).indicator
        (fun r ↦ ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(ν / 2)))) r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    by_cases hr' : r ∈ Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹)
    · dsimp only [g]; rw [indicator_of_mem hr', indicator_of_mem hr',
        ← ENNReal.ofReal_mul (pow_nonneg hr.le _), show (3 - 1 : ℕ) = 2 by decide]
    · dsimp only [g]; rw [indicator_of_notMem hr', indicator_of_notMem hr', mul_zero]
  refine hle1.trans ?_
  rw [lintegral_radial_fin_ofReal 3 (by omega) (xi k t β 0) g hg, hrew,
    setLIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_left.mpr fun _ (hr : _ ∈ Ioo _ _) ↦ hr.1]

/-- Inner-ball estimate on `Ω₁ ∩ B(ξ_{t,0}, (2k)⁻¹)` for `t δ_β < 1/2`. -/
theorem pv_ball_bound {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hνγ : ν + γ ≤ 6)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ∈ Set.Icc a b → t * deltaBeta β < 1 / 2 →
      ∫⁻ x in Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹),
          ENNReal.ofReal (pvIntegrand k t β ν γ x) ≤
        ENNReal.ofReal (C * (((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨Cs, hCs, hsum⟩ := sum_Utj_Omega1_le hb
  obtain ⟨Cr, hCr, hrad⟩ := pv_ball_radial_bound hν (by linarith) ha hab
  let K : ℝ := constUBall (6 - ν - γ) * (3 : ℝ) ^ (ν / 4) * Cs ^ γ * sphereVol 3 * Cr
  have hsv : 0 < sphereVol 3 := sphereVol_pos (by omega)
  have hcb_pos : 0 < constUBall (6 - ν - γ) := constUBall_pos _
  refine ⟨K, mul_pos (mul_pos (mul_pos (mul_pos hcb_pos (by positivity))
    (Real.rpow_pos_of_pos hCs _)) hsv) hCr, fun k _ hk β hβ t ht htδ ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have htd : 0 < t * deltaBeta β := mul_pos ht0 (deltaBeta_pos hβ)
  have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by nlinarith
  have hk_log : 0 ≤ (k : ℝ) * Real.log k :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
  let A : ℝ := constUBall (6 - ν - γ) * (3 : ℝ) ^ (ν / 4) * Cs ^ γ *
    deltaBeta β ^ (γ / 2) * ((k : ℝ) * Real.log k) ^ γ
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcb_pos.le (by positivity))
    (Real.rpow_nonneg hCs.le _)) (Real.rpow_nonneg (deltaBeta_pos hβ).le _))
    (Real.rpow_nonneg hk_log _)
  have hA_td : 0 ≤ A * (t * deltaBeta β) ^ (ν / 2) := mul_nonneg hA (Real.rpow_nonneg htd.le _)
  have hpt : ∀ x ∈ Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹),
      pvIntegrand k t β ν γ x ≤
        A * (t * deltaBeta β) ^ (ν / 2) *
          ((t * deltaBeta β) ^ 2 + ‖x - xi k t β 0‖ ^ 2) ^ (-(ν / 2)) := fun x hx ↦ by
    have hxi0 := norm_xi_le_one htd2 (0 : Fin k)
    have hball : ‖x‖ < 2 := by
      have h1 : ‖x - xi k t β 0‖ < (2 * k : ℝ)⁻¹ := by
        simpa [mem_ball, dist_eq_norm] using hx.2
      have h2 : (2 * k : ℝ)⁻¹ ≤ 1 / 4 := by
        rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast (by omega : 4 ≤ 2 * k))
      have htr : ‖x‖ ≤ ‖x - xi k t β 0‖ + ‖xi k t β 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - xi k t β 0) (xi k t β 0)
      linarith
    have hS : (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) ^ γ ≤
        Cs ^ γ * deltaBeta β ^ (γ / 2) * ((k : ℝ) * Real.log k) ^ γ := by
      have h1 := Real.rpow_le_rpow
        (Finset.sum_nonneg fun (j : Fin k) _ ↦ Utj_nonneg ht0.le hβ j x)
        (hsum k hk hβ ht0 ht.2 htδ x hx.1) hγ
      rw [Real.mul_rpow (by positivity) hk_log, Real.mul_rpow hCs.le (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (deltaBeta_pos hβ).le] at h1
      simpa only [one_div_mul_eq_div] using h1
    have h0 : Utj k t β 0 x ^ ν = (3 : ℝ) ^ (ν / 4) * (t * deltaBeta β) ^ (ν / 2) *
        ((t * deltaBeta β) ^ 2 + ‖x - xi k t β 0‖ ^ 2) ^ (-(ν / 2)) := by
      rw [Utj_def, bubble_eq_sqrt_div htd, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul htd.le, ← Real.rpow_mul (by positivity)]
      congr 1
      · congr 1
        · rw [show (1 / 4 : ℝ) * ν = ν / 4 by ring]
        · rw [show (1 / 2 : ℝ) * ν = ν / 2 by ring]
      · rw [show -(1 / 2 : ℝ) * ν = -(ν / 2) by ring]
    rw [pvIntegrand_def, h0]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (U_rpow_le_on_ball_two hball _)
      (by positivity)) hS
      (Real.rpow_nonneg (Finset.sum_nonneg fun (j : Fin k) _ ↦ Utj_nonneg ht0.le hβ j x) _)
      (mul_nonneg (constUBall_pos _).le (by positivity))).trans_eq ?_
    dsimp only [A]; ring
  let S := Omega1 k t β ∩ ball (xi k t β 0) ((2 * k : ℝ)⁻¹)
  calc ∫⁻ x in S, ENNReal.ofReal (pvIntegrand k t β ν γ x)
      ≤ ENNReal.ofReal (A * (t * deltaBeta β) ^ (ν / 2)) *
          ∫⁻ x in S,
            ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β 0‖ ^ 2) ^ (-(ν / 2))) := by
        have hm_rad : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
            ENNReal.ofReal (((t * deltaBeta β) ^ 2 + ‖x - xi k t β 0‖ ^ 2) ^ (-(ν / 2))) :=
          ((measurable_const.add
            ((continuous_id.sub continuous_const).norm.measurable.pow_const 2)).pow_const
              _).ennreal_ofReal
        rw [← lintegral_const_mul (μ := volume.restrict S) _ hm_rad]
        exact setLIntegral_mono' ((measurableSet_Omega1 k t β).inter measurableSet_ball) fun x hx ↦
          (ENNReal.ofReal_le_ofReal (hpt x hx)).trans_eq (ENNReal.ofReal_mul hA_td)
    _ ≤ ENNReal.ofReal (A * sphereVol 3) * (ENNReal.ofReal ((t * deltaBeta β) ^ (ν / 2)) *
          ∫⁻ r in Ioo (0 : ℝ) ((2 * k : ℝ)⁻¹),
            ENNReal.ofReal (r ^ 2 * ((t * deltaBeta β) ^ 2 + r ^ 2) ^ (-(ν / 2)))) := by
        refine (mul_le_mul_of_nonneg_left (pv_ball_radial_setLIntegral_le t β ν)
          zero_le).trans_eq ?_
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hA, mul_assoc, mul_left_comm
          (ENNReal.ofReal ((t * deltaBeta β) ^ (ν / 2))) (ENNReal.ofReal (sphereVol 3)),
          ← mul_assoc]
    _ ≤ ENNReal.ofReal (K * (((k : ℝ) * Real.log k) ^ γ * f2 (deltaBeta β) k ν γ)) := by
        refine (mul_le_mul_of_nonneg_left (hrad k hk hβ ht htδ) zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hA hsv.le)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        dsimp only [A, K]
        calc (constUBall (6 - ν - γ) * (3 : ℝ) ^ (ν / 4) * Cs ^ γ *
                deltaBeta β ^ (γ / 2) * ((k : ℝ) * Real.log k) ^ γ * sphereVol 3) *
              (Cr * f2 (deltaBeta β) k ν 0)
            = (constUBall (6 - ν - γ) * (3 : ℝ) ^ (ν / 4) * Cs ^ γ * sphereVol 3 * Cr) *
                (((k : ℝ) * Real.log k) ^ γ *
                  (deltaBeta β ^ (γ / 2) * f2 (deltaBeta β) k ν 0)) := by ring
          _ = _ := by rw [rpow_half_mul_f2_zero (deltaBeta_pos hβ)]

/-! ### 2. Cylindrical `(x₂, (x₁, x₃))` Splitting and Slab Bounds -/

/-- Coordinate projection `ℝ³ ≃ᵐ ℝ × ℝ²` isolating `x₁` (index `1`, second plane coordinate)
for Fubini slab integration. -/
def splitCoord1 : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 1).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma volumePreserving_splitCoord1 :
    MeasurePreserving splitCoord1 volume (volume.prod volume) :=
  (PiLp.volume_preserving_ofLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 1).trans
      ((MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin 2))))

/-- Planar center `(R, 0) ∈ ℝ²` in the `(x₁, x₃)` coordinates. -/
def center2 (R : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![R, 0]

private lemma lintegral_slab_le (M : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hH : ∀ x, H x ≤ (Set.Icc (-M) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x 1) *
      g ‖(splitCoord1 x).2 - c‖) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), H x ≤
      ENNReal.ofReal (2 * M) *
        (ENNReal.ofReal (sphereVol 2) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r) := by
  let F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun p ↦ (Set.Icc (-M) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * g ‖p.2 - c‖
  have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin 3), H x ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), F (splitCoord1 x) := lintegral_mono hH
  have h2 := volumePreserving_splitCoord1.lintegral_comp_emb splitCoord1.measurableEmbedding F
  have h3 := lintegral_prod_mul (μ := volume) (ν := volume)
    (f := fun t : ℝ ↦ (Set.Icc (-M) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t)
    (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ g ‖y - c‖)
    (measurable_const.indicator measurableSet_Icc).aemeasurable
    (hg.comp (continuous_id.sub continuous_const).norm.measurable).aemeasurable
  have h4 : ∫⁻ t : ℝ, (Set.Icc (-M) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t =
      ENNReal.ofReal (2 * M) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul, Real.volume_Icc]
    congr 1; ring
  have h5 := lintegral_radial_fin_ofReal 2 (by omega) c g hg
  simp only [Nat.reduceSub, pow_one] at h5
  rw [h2, h3, h4, h5] at h1; exact h1

/-- Projection bound `max (r/2) ‖(splitCoord1 x).2 - (R, 0)‖ ≤ ‖x - ξ_{t,0}‖`. -/
theorem max_half_le_norm_sub_xi0 {r : ℝ} (hr : 0 ≤ r) {k : ℕ} [NeZero k] {t β : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : r ≤ ‖x - xi k t β 0‖) :
    max (r / 2) ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ ≤
      ‖x - xi k t β 0‖ := by
  refine max_le (by linarith) ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  have hc0 : (splitCoord1 x).2 0 = x 0 := rfl
  have hc1 : (splitCoord1 x).2 1 = x 2 := rfl
  have hce0 : center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)) 0 =
      Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) := rfl
  have hce1 : center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)) 1 = 0 := rfl
  simp only [PiLp.sub_apply, hc0, hc1, hce0, hce1, xi_apply_zero, xi_apply_one, xi_apply_two,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
    mul_one, Real.sin_zero, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 1)]

/-- Slab thickness bound `|x 1| ≤ 16 / k` on `Ω₁ ∩ B(0, 2)` when `t δ_β < 1/2`. -/
theorem abs_coord1_le_of_mem_Omega1_ball {k : ℕ} [NeZero k] (hk : 2 ≤ k) {t β : ℝ}
    (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β < 1 / 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Omega1 k t β ∩ ball 0 2) :
    |x 1| ≤ 16 / (k : ℝ) := by
  have hx2 : ‖x‖ < 2 := by simpa [mem_ball, dist_zero_right] using hx.2
  have hcoord (l : Fin 3) : |x l| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x l
  by_cases hk6 : k ≤ 6
  · calc |x 1| ≤ ‖x‖ := hcoord 1
      _ ≤ 2 := hx2.le
      _ ≤ 16 / (k : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by omega : 2 * k ≤ 16)
  · push Not at hk6
    have hk0 : (0 : ℝ) < k := by positivity
    have htd2 : t ^ 2 * deltaBeta β ^ 2 < 1 / 4 := by nlinarith [mul_pos ht (deltaBeta_pos hβ)]
    set R := Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
    have hside (j : Fin k) (hj : j ≠ 0) :
        x 1 * Real.sin (2 * Real.pi * (j : ℕ) / k) <
          x 0 * (1 - Real.cos (2 * Real.pi * (j : ℕ) / k)) := by
      have hlt : ‖x - xi k t β 0‖ ^ 2 < ‖x - xi k t β j‖ ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
          exact (mem_Omega1_iff.mp hx.1) j hj)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three] at hlt
      simp only [PiLp.sub_apply, xi_apply_zero, xi_apply_one, xi_apply_two, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, Real.sin_zero,
        sub_zero, Real.norm_eq_abs, sq_abs] at hlt
      set α := 2 * Real.pi * (j : ℕ) / k
      have hc : (x 0 - R * Real.cos α) ^ 2 + (x 1 - R * Real.sin α) ^ 2 =
          x 0 ^ 2 + x 1 ^ 2 - 2 * R * (x 0 * Real.cos α + x 1 * Real.sin α) +
            R ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      rw [hc, Real.cos_sq_add_sin_sq] at hlt
      have h2R : 2 * R * (x 1 * Real.sin α) < 2 * R * (x 0 * (1 - Real.cos α)) := by linarith
      exact lt_of_mul_lt_mul_left h2R (by positivity)
    set θ := 2 * Real.pi / (k : ℝ)
    have hθ_pos : 0 < θ := by positivity
    have hθ_pi : θ ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hk0 two_pos]; have : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
      nlinarith [Real.pi_pos]
    have hs1 : x 1 * Real.sin θ < x 0 * (1 - Real.cos θ) := by
      simpa [θ] using hside ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have hs2 : -x 1 * Real.sin θ < x 0 * (1 - Real.cos θ) := by
      have h := hside ⟨k - 1, by omega⟩ (by simp [Fin.ext_iff]; omega)
      have hang : 2 * Real.pi * ((k - 1 : ℕ) : ℝ) / k = 2 * Real.pi - θ := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; dsimp only [θ]; field_simp [hk0.ne']
      rw [hang, Real.cos_two_pi_sub, Real.sin_two_pi_sub] at h; linarith
    have habs_sin : |x 1| * Real.sin θ ≤ 2 * (1 - cos θ) := by
      have h1 : |x 1| * Real.sin θ ≤ x 0 * (1 - cos θ) := by
        rcases le_total 0 (x 1) with hx1 | hx1
        · rw [abs_of_nonneg hx1]; exact hs1.le
        · rw [abs_of_nonpos hx1]; exact hs2.le
      have hcos : 0 ≤ 1 - cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
      calc |x 1| * Real.sin θ ≤ x 0 * (1 - cos θ) := h1
        _ ≤ |x 0| * (1 - cos θ) := mul_le_mul_of_nonneg_right (le_abs_self _) hcos
        _ ≤ 2 * (1 - cos θ) := mul_le_mul_of_nonneg_right ((hcoord 0).trans hx2.le) hcos
    have hcos_hi : 1 - cos θ ≤ θ ^ 2 / 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, eq_sub_of_add_eq (Real.cos_sq_add_sin_sq (θ / 2))] at h2
      have hs_nn : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hs_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
      nlinarith
    have hθ_bd : (|x 1| * (2 / Real.pi)) * θ ≤ (θ / 2 * 2) * θ := by
      calc (|x 1| * (2 / Real.pi)) * θ = |x 1| * ((2 / Real.pi) * θ) := by ring
        _ ≤ |x 1| * Real.sin θ :=
            mul_le_mul_of_nonneg_left (Real.mul_le_sin hθ_pos.le hθ_pi) (abs_nonneg _)
        _ ≤ 2 * (1 - cos θ) := habs_sin
        _ ≤ 2 * (θ ^ 2 / 2) := by linarith
        _ = (θ / 2 * 2) * θ := by ring
    have hcancel : |x 1| * (2 / Real.pi) ≤ θ / 2 * 2 :=
      le_of_mul_le_mul_right hθ_bd hθ_pos
    have hpi4 : Real.pi ^ 2 ≤ 16 := by
      have hpi_lt : Real.pi < 4 := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    have hx1_le : |x 1| ≤ Real.pi ^ 2 / (k : ℝ) := by
      rw [le_div_iff₀ hk0]; dsimp only [θ] at hcancel
      have hmul : |x 1| * (2 / Real.pi) * (Real.pi * k) ≤ (2 * Real.pi / k) * (Real.pi * k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h1 : |x 1| * (2 / Real.pi) * (Real.pi * k) = 2 * (|x 1| * k) := by
        field_simp [Real.pi_ne_zero]
      have h2 : (2 * Real.pi / k) * (Real.pi * k) = 2 * Real.pi ^ 2 := by
        field_simp [hk0.ne']
      linarith
    exact hx1_le.trans (div_le_div_of_nonneg_right hpi4 hk0.le)

/-- 2D radial weight with upper cutoff `rHi` for cylindrical slab integration. -/
def slabRadWeightHi (p r0 rHi : ℝ) : ℝ :=
  if p < 2 then rHi ^ (2 - p)
  else if p = 2 then Real.log (rHi / r0)
  else r0 ^ (2 - p)

/-- Unfolding lemma for `slabRadWeightHi`. -/
theorem slabRadWeightHi_def (p r0 rHi : ℝ) :
    slabRadWeightHi p r0 rHi =
      if p < 2 then rHi ^ (2 - p)
      else if p = 2 then Real.log (rHi / r0)
      else r0 ^ (2 - p) := by rfl

/-- Standard 2D radial weight on `B(0, 2)` (`rHi = 4`). -/
def slabRadWeight (p r0 : ℝ) : ℝ :=
  if p < 2 then 1 else if p = 2 then Real.log (4 / r0) else r0 ^ (2 - p)

/-- Unfolding lemma for `slabRadWeight`. -/
theorem slabRadWeight_def (p r0 : ℝ) :
    slabRadWeight p r0 =
      if p < 2 then 1 else if p = 2 then Real.log (4 / r0) else r0 ^ (2 - p) := by rfl

private lemma slab_max_rpow_le_hi {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > 0, ∀ {r0 rHi : ℝ}, 0 < r0 → r0 ≤ rHi → 1 ≤ rHi / r0 →
      (p = 2 → 4 ≤ rHi / r0) →
      ∫⁻ r in Ioo (0 : ℝ) rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p)) ≤
        ENNReal.ofReal (C * slabRadWeightHi p r0 rHi) := by
  have hsub (r0 rHi : ℝ) : Ioo (0 : ℝ) rHi ⊆ (Ioo 0 r0 ∪ Ioo r0 rHi) ∪ {r0} := fun r hr ↦ by
    rcases lt_trichotomy r r0 with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hr.1, hlt⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨hgt, hr.2⟩)
  have hI1 {r0 : ℝ} (hr0 : 0 < r0) :
      ∫⁻ r in Ioo 0 r0, ENNReal.ofReal (r * (max r0 r) ^ (-p)) ≤ ENNReal.ofReal (r0 ^ (2 - p)) := by
    have hpt : ∀ r ∈ Ioo 0 r0, r * (max r0 r) ^ (-p) ≤ r0 ^ (1 - p) := fun r hr ↦ by
      rw [max_eq_left hr.2.le]
      calc r * r0 ^ (-p) ≤ r0 * r0 ^ (-p) := by gcongr; exact hr.2.le
        _ = r0 ^ (1 : ℝ) * r0 ^ (-p) := by rw [Real.rpow_one]
        _ = r0 ^ (1 - p) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]
    calc ∫⁻ r in Ioo 0 r0, ENNReal.ofReal (r * (max r0 r) ^ (-p))
        ≤ ENNReal.ofReal (r0 ^ (1 - p)) * volume (Ioo 0 r0) :=
          (setLIntegral_mono' measurableSet_Ioo fun r hr ↦
            ENNReal.ofReal_le_ofReal (hpt r hr)).trans_eq (setLIntegral_const _ _)
      _ = ENNReal.ofReal (r0 ^ (2 - p)) := by
          rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [show (2 - p : ℝ) = (1 - p) + 1 by ring, Real.rpow_add hr0, Real.rpow_one]
  have hI2_eq {r0 rHi : ℝ} (hr0 : 0 < r0) :
      ∫⁻ r in Ioo r0 rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p)) =
        ∫⁻ r in Ioo r0 rHi, ENNReal.ofReal (r ^ (1 - p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [max_eq_right hr.1.le]; congr 1
    calc r * r ^ (-p) = r ^ (1 : ℝ) * r ^ (-p) := by rw [Real.rpow_one]
      _ = r ^ (1 - p) := by rw [← Real.rpow_add (hr0.trans hr.1), sub_eq_add_neg]
  have hsplit {r0 rHi : ℝ} (hr0 : 0 < r0) (I1 I2 : ℝ)
      (h1 : ∫⁻ r in Ioo 0 r0, ENNReal.ofReal (r * (max r0 r) ^ (-p)) ≤ ENNReal.ofReal I1)
      (h2 : ∫⁻ r in Ioo r0 rHi, ENNReal.ofReal (r ^ (1 - p)) ≤ ENNReal.ofReal I2)
      (hI1_nn : 0 ≤ I1) (hI2_nn : 0 ≤ I2) :
      ∫⁻ r in Ioo (0 : ℝ) rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p)) ≤
        ENNReal.ofReal (I1 + I2) := by
    have hU : (∫⁻ r in Ioo 0 r0 ∪ Ioo r0 rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p))) ≤
        ENNReal.ofReal I1 + ENNReal.ofReal I2 :=
      (lintegral_union_le _ _ _).trans (by rw [hI2_eq hr0]; exact add_le_add h1 h2)
    calc ∫⁻ r in Ioo (0 : ℝ) rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p))
        ≤ (∫⁻ r in Ioo 0 r0 ∪ Ioo r0 rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p))) +
            ∫⁻ r in {r0}, ENNReal.ofReal (r * (max r0 r) ^ (-p)) :=
          (lintegral_mono_set (hsub r0 rHi)).trans (lintegral_union_le _ _ _)
      _ ≤ (ENNReal.ofReal I1 + ENNReal.ofReal I2) + 0 := by
          rw [setLIntegral_measure_zero _ _ (measure_singleton r0)]
          exact add_le_add_left hU 0
      _ = ENNReal.ofReal (I1 + I2) := by rw [add_zero, ENNReal.ofReal_add hI1_nn hI2_nn]
  by_cases h2 : p < 2
  · refine ⟨1 + (2 - p)⁻¹, by positivity, fun {r0 rHi} hr0 hr0_hi hrat _ ↦ ?_⟩
    have hrHi_pos : 0 < rHi := hr0.trans_le hr0_hi
    have h4 : 0 ≤ rHi ^ (1 - p + 1) / (1 - p + 1) := by
      have : 0 < 1 - p + 1 := by linarith
      exact div_nonneg (Real.rpow_nonneg hrHi_pos.le _) this.le
    refine (hsplit hr0 _ _ (hI1 hr0)
      (lintegral_Ioo_rpow_of_neg_one_lt (by linarith) hr0.le hr0_hi)
      (Real.rpow_nonneg hr0.le _) h4).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [slabRadWeightHi, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    have hr0_le : r0 ^ (2 - p) ≤ rHi ^ (2 - p) :=
      Real.rpow_le_rpow hr0.le hr0_hi (by linarith)
    rw [show (1 - p + 1 : ℝ) = 2 - p by ring, div_eq_mul_inv]
    calc r0 ^ (2 - p) + rHi ^ (2 - p) * (2 - p)⁻¹
        ≤ rHi ^ (2 - p) + rHi ^ (2 - p) * (2 - p)⁻¹ := by gcongr
      _ = (1 + (2 - p)⁻¹) * rHi ^ (2 - p) := by ring
  · by_cases heq2 : p = 2
    · subst heq2
      refine ⟨(Real.log 4)⁻¹ + 1, by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity,
        fun {r0 rHi} hr0 hr0_hi hrat h4rat ↦ ?_⟩
      have h2' : ∫⁻ r in Ioo r0 rHi, ENNReal.ofReal (r ^ (1 - (2 : ℝ))) ≤
          ENNReal.ofReal (Real.log (rHi / r0)) := by
        simpa [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one] using
          (lintegral_Ioo_inv_eq hr0 hr0_hi).le
      refine (hsplit hr0 _ _ (hI1 hr0) h2' (by positivity)
        (Real.log_nonneg hrat)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [slabRadWeightHi, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have h1_le : 1 ≤ (Real.log 4)⁻¹ * Real.log (rHi / r0) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hl4, one_mul]
        exact Real.log_le_log (by norm_num) (h4rat rfl)
      have hr0_0 : r0 ^ (2 - (2 : ℝ)) = 1 := by norm_num
      rw [hr0_0]; linarith
    · have hgt : 2 < p := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm heq2)
      refine ⟨1 + (p - 2)⁻¹, by positivity, fun {r0 rHi} hr0 hr0_hi _ _ ↦ ?_⟩
      have h2' : ∫⁻ r in Ioo r0 rHi, ENNReal.ofReal (r ^ (1 - p)) ≤
          ENNReal.ofReal (r0 ^ (2 - p) * (p - 2)⁻¹) := by
        refine (lintegral_Ioo_rpow_of_lt_neg_one (by linarith) hr0).trans_eq
          (congrArg ENNReal.ofReal ?_)
        rw [show 1 - p + 1 = 2 - p by ring, show -(2 - p) = p - 2 by ring, div_eq_mul_inv]
      refine (hsplit hr0 _ _ (hI1 hr0) h2' (by positivity) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [slabRadWeightHi, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h heq2]
      linarith [Real.rpow_pos_of_pos hr0 (2 - p)]

/-- Cylindrical slab bound with upper radial cutoff `rHi` on subsets of `Ω₁ ∩ B(0, 2)`. -/
theorem slab_max_bound_hi {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {t β r0 rHi A : ℝ}, 0 < t → β < -Real.sqrt 2 →
      t * deltaBeta β < 1 / 2 → 0 < r0 → r0 ≤ rHi → 1 ≤ rHi / r0 → (p = 2 → 4 ≤ rHi / r0) →
      0 ≤ A →
      ∀ {E : Set (EuclideanSpace ℝ (Fin 3))}, MeasurableSet E → E ⊆ Omega1 k t β ∩ ball 0 2 →
      (∀ x ∈ E, ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ < rHi) →
      ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ x ∈ E, f x ≤ A * (max r0
        ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-p)) →
      ∫⁻ x in E, ENNReal.ofReal (f x) ≤
        ENNReal.ofReal (C * A * (k : ℝ)⁻¹ * slabRadWeightHi p r0 rHi) := by
  obtain ⟨C0, hC0, hrad⟩ := slab_max_rpow_le_hi hp
  have hsv2 : 0 < sphereVol 2 := sphereVol_pos (by omega)
  refine ⟨32 * sphereVol 2 * C0, by positivity,
    fun k _ hk t β r0 rHi A ht hβ htδ hr0 hr0_hi hrat h4rat hA E hEm hE hx_hi f hf ↦ ?_⟩
  set R := Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)
  let g : ℝ → ℝ≥0∞ := (Ico (0 : ℝ) rHi).indicator fun r ↦ ENNReal.ofReal ((max r0 r) ^ (-p))
  have hg : Measurable g :=
    (((measurable_const.max measurable_id).pow_const _).ennreal_ofReal).indicator measurableSet_Ico
  have hH : ∀ x, E.indicator (fun x ↦ ENNReal.ofReal (f x)) x ≤
      ENNReal.ofReal A * ((Icc (-(16 / (k : ℝ))) (16 / (k : ℝ))).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (x 1) * g ‖(splitCoord1 x).2 - center2 R‖) := fun x ↦ by
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]
      have hx1 : x 1 ∈ Icc (-(16 / (k : ℝ))) (16 / (k : ℝ)) :=
        abs_le.mp (abs_coord1_le_of_mem_Omega1_ball hk ht hβ htδ (hE hxE))
      have h2d : ‖(splitCoord1 x).2 - center2 R‖ ∈ Ico (0 : ℝ) rHi := ⟨norm_nonneg _, hx_hi x hxE⟩
      rw [indicator_of_mem hx1, one_mul]; dsimp only [g]; rw [indicator_of_mem h2d,
        ← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (hf x hxE)
    · rw [indicator_of_notMem hxE]; exact zero_le
  have hrew : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r ≤
      ENNReal.ofReal (C0 * slabRadWeightHi p r0 rHi) := by
    have heq : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r =
        ∫⁻ r in Ioo (0 : ℝ) rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p)) := by
      calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r
          = ∫⁻ r in Ioi (0 : ℝ),
              (Ioo (0 : ℝ) rHi).indicator (fun r ↦ ENNReal.ofReal (r * (max r0 r) ^ (-p))) r := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
            by_cases hr_lt : r < rHi
            · have hco : r ∈ Ico (0 : ℝ) rHi := ⟨hr.le, hr_lt⟩
              have hoo : r ∈ Ioo (0 : ℝ) rHi := ⟨hr, hr_lt⟩
              dsimp only [g]; rw [indicator_of_mem hco, indicator_of_mem hoo,
                ← ENNReal.ofReal_mul hr.le]
            · dsimp only [g]
              rw [indicator_of_notMem (fun h : r ∈ Ico (0 : ℝ) rHi ↦ hr_lt h.2),
                indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) rHi ↦ hr_lt h.2), mul_zero]
        _ = ∫⁻ r in Ioo (0 : ℝ) rHi, ENNReal.ofReal (r * (max r0 r) ^ (-p)) := by
            rw [setLIntegral_indicator measurableSet_Ioo,
              Set.inter_eq_left.mpr fun _ (hr : _ ∈ Ioo _ _) ↦ hr.1]
    exact heq.trans_le (hrad hr0 hr0_hi hrat h4rat)
  rw [← lintegral_indicator hEm]
  refine (lintegral_mono hH).trans ?_
  have hm_prod : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      (Icc (-(16 / (k : ℝ))) (16 / (k : ℝ))).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x 1) *
        g ‖(splitCoord1 x).2 - center2 R‖ :=
    ((measurable_const.indicator measurableSet_Icc).comp
      (PiLp.continuous_apply _ _ 1).measurable).mul
      (hg.comp ((continuous_id.sub continuous_const).norm.measurable.comp
        splitCoord1.measurable.snd))
  rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal A * ((Icc (-(16 / (k : ℝ))) (16 / (k : ℝ))).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (x 1) * g ‖(splitCoord1 x).2 - center2 R‖)) =
      fun x ↦ ENNReal.ofReal A *
        ((Icc (-(16 / (k : ℝ))) (16 / (k : ℝ))).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x 1) *
          g ‖(splitCoord1 x).2 - center2 R‖) from rfl,
    lintegral_const_mul (μ := volume) (ENNReal.ofReal A) hm_prod]
  have hslab_w_nn : 0 ≤ C0 * slabRadWeightHi p r0 rHi := by
    dsimp only [slabRadWeightHi]; split_ifs
    · exact mul_nonneg hC0.le (Real.rpow_nonneg (hr0.trans_le hr0_hi).le _)
    · exact mul_nonneg hC0.le (Real.log_nonneg hrat)
    · exact mul_nonneg hC0.le (Real.rpow_nonneg hr0.le _)
  have hslab_in := (lintegral_slab_le (16 / (k : ℝ)) (center2 R) hg fun _ ↦ le_rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrew zero_le) zero_le)
  refine (mul_le_mul_of_nonneg_left hslab_in zero_le).trans_eq ?_
  have hk0 : (0 : ℝ) < k := by positivity
  rw [← ENNReal.ofReal_mul hsv2.le,
    ← ENNReal.ofReal_mul (show 0 ≤ 2 * (16 / (k : ℝ)) by positivity), ← ENNReal.ofReal_mul hA]
  congr 1; ring

/-- Cylindrical slab bound on subsets of `Ω₁ ∩ B(0, 2)` (`rHi = 4`). -/
theorem slab_max_bound {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {t β r0 A : ℝ}, 0 < t → β < -Real.sqrt 2 →
      t * deltaBeta β < 1 / 2 → 0 < r0 → r0 ≤ 1 → 0 ≤ A →
      ∀ {E : Set (EuclideanSpace ℝ (Fin 3))}, MeasurableSet E → E ⊆ Omega1 k t β ∩ ball 0 2 →
      ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ x ∈ E, f x ≤ A * (max r0
        ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-p)) →
      ∫⁻ x in E, ENNReal.ofReal (f x) ≤
        ENNReal.ofReal (C * A * (k : ℝ)⁻¹ * slabRadWeight p r0) := by
  obtain ⟨C, hC, hbound⟩ := slab_max_bound_hi hp
  let M : ℝ := if p < 2 then 4 ^ (2 - p) else 1
  have hM : 0 < M := by dsimp only [M]; split_ifs <;> positivity
  refine ⟨C * M, mul_pos hC hM, fun k _ hk t β r0 A ht hβ htδ hr0 hr0_hi hA E hEm hE f hf ↦ ?_⟩
  have hlt4 : ∀ x ∈ E,
      ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ < 4 :=
    fun x hxE ↦ by
      have hle := max_half_le_norm_sub_xi0 (le_refl 0) (k := k) (t := t) (β := β) (x := x)
        (norm_nonneg _)
      have hx2 : ‖x‖ < 2 := by simpa [mem_ball, dist_zero_right] using (hE hxE).2
      have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 := by
        have : 0 ≤ t * deltaBeta β := mul_nonneg ht.le (deltaBeta_pos hβ).le
        nlinarith
      have hxi0 := norm_xi_le_one (k := k) htd2 (0 : Fin k)
      have htr : ‖x - xi k t β 0‖ ≤ ‖x‖ + ‖xi k t β 0‖ := norm_sub_le x (xi k t β 0)
      linarith [le_max_right (0 / 2 : ℝ)
        ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖]
  have h1 : 1 ≤ (4 : ℝ) / r0 := (one_le_div hr0).mpr (by linarith)
  have h4 : p = 2 → 4 ≤ (4 : ℝ) / r0 := fun _ ↦ (le_div_iff₀ hr0).mpr (by linarith)
  refine (hbound k hk ht hβ htδ hr0 (hr0_hi.trans (by norm_num)) h1 h4 hA hEm hE hlt4 hf).trans_eq
    (congrArg ENNReal.ofReal ?_)
  dsimp only [slabRadWeightHi, slabRadWeight, M]
  by_cases h2 : p < 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2]; ring

/-- Premoselli–Vétois cylindrical slab estimate in the case `γ = 0`. -/
theorem pv_slab_gamma_zero {ν : ℝ} (hν : 0 ≤ ν) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ {β : ℝ}, β < -Real.sqrt 2 →
      ∀ {t : ℝ}, t ∈ Set.Icc a b → t * deltaBeta β < 1 / 2 →
      ∫⁻ x in (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹),
          ENNReal.ofReal (pvIntegrand k t β ν 0 x) ≤
        ENNReal.ofReal (C * (deltaBeta β ^ (ν / 2) * f1 k ν 0)) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨Cs, hCs, hslab⟩ := slab_max_bound hν
  let C1 : ℝ := if ν < 2 then 1 else if ν = 2 then 1 + Real.log 16 / Real.log 2 else 4 ^ (ν - 2)
  have hC1 : 0 < C1 := by
    dsimp only [C1]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); split_ifs <;> positivity
  let K : ℝ := Cs * constUBall (6 - ν) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν * C1
  have hcb_pos : 0 < constUBall (6 - ν) := constUBall_pos _
  refine ⟨K, by dsimp only [K]; positivity, fun k _ hk β hβ t ht htδ ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hk0 : (0 : ℝ) < k := by positivity
  let A : ℝ :=
    constUBall (6 - ν) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν * deltaBeta β ^ (ν / 2)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hcb_pos.le (by positivity))
    (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
  let S := (Omega1 k t β ∩ ball 0 2) \ ball (xi k t β 0) ((2 * k : ℝ)⁻¹)
  have hpt : ∀ x ∈ S, pvIntegrand k t β ν 0 x ≤
      A * (max ((4 * k : ℝ)⁻¹)
        ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν) :=
    fun x hx ↦ by
      have hnot : (2 * k : ℝ)⁻¹ ≤ ‖x - xi k t β 0‖ := by
        simpa [mem_ball, dist_eq_norm, not_lt] using hx.2
      have hne : x ≠ xi k t β 0 :=
        sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnot))
      have h0 : Utj k t β 0 x ^ ν ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
          deltaBeta β ^ (ν / 2) *
          (max ((4 * k : ℝ)⁻¹)
            ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖) ^ (-ν) := by
        have h1 := Utj_rpow_le_of_ne hν ht0 ht.2 hβ 0 hne
        have hmax := max_half_le_norm_sub_xi0 (by positivity) (k := k) (t := t) (β := β) hnot
        rw [show (2 * k : ℝ)⁻¹ / 2 = (4 * k : ℝ)⁻¹ by field_simp [hk0.ne']; ring] at hmax
        have hmax_pos : 0 < max ((4 * k : ℝ)⁻¹)
            ‖(splitCoord1 x).2 - center2 (Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2))‖ :=
          lt_of_lt_of_le (by positivity) (le_max_left _ _)
        have h2 := Real.rpow_le_rpow_of_nonpos hmax_pos hmax (neg_nonpos.mpr hν)
        have hcoeff : 0 ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν * deltaBeta β ^ (ν / 2) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hcoeff)
      have hU := U_rpow_le_on_ball_two (by simpa [mem_ball, dist_zero_right] using hx.1.2) (6 - ν)
      rw [pvIntegrand_def, sub_zero, Real.rpow_zero, mul_one]
      exact (mul_le_mul hU h0 (Real.rpow_nonneg (Utj_nonneg ht0.le hβ 0 x) _)
        (constUBall_pos _).le).trans_eq (by dsimp only [A]; ring)
  have hr0_hi : (4 * k : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 4 * k))
  refine (hslab k hk ht0 hβ htδ (by positivity) hr0_hi hA
    (((measurableSet_Omega1 k t β).inter measurableSet_ball).diff measurableSet_ball)
    Set.sdiff_subset (fun x hx ↦ hpt x hx)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hrad_bd : (k : ℝ)⁻¹ * slabRadWeight ν ((4 * k : ℝ)⁻¹) ≤ C1 * f1 k ν 0 := by
    rw [slabRadWeight_def, f1_def]; dsimp only [C1]
    by_cases h2 : ν < 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      simp only [one_mul, mul_one, zero_sub, Real.rpow_neg_one, le_refl]
    · by_cases heq2 : ν = 2
      · subst heq2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        simp only [zero_sub, Real.rpow_neg_one, zero_add, Real.rpow_one]
        rw [div_inv_eq_mul, mul_comm 4]
        have hlog : Real.log (4 * k * 4) ≤ (1 + Real.log 16 / Real.log 2) * Real.log k := by
          rw [show (4 * k * 4 : ℝ) = 16 * k by ring, Real.log_mul (by norm_num) hk0.ne']
          have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 : Real.log 16 ≤ (Real.log 16 / Real.log 2) * Real.log k := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
            exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
              (Real.log_nonneg (by norm_num))
          linarith
        exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hk0.le)).trans_eq (by ring)
      · have hgt2 : 2 < ν := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm heq2)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h heq2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h heq2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h heq2]
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          show -(2 - ν) = ν - 2 by ring, Real.mul_rpow (by norm_num) hk0.le,
          ← Real.rpow_neg_one (k : ℝ), add_zero, Real.rpow_zero, mul_one]
        calc (k : ℝ) ^ (-1 : ℝ) * ((4 : ℝ) ^ (ν - 2) * (k : ℝ) ^ (ν - 2))
            = (4 : ℝ) ^ (ν - 2) * ((k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (ν - 2)) := by ring
          _ = (4 : ℝ) ^ (ν - 2) * (k : ℝ) ^ (ν - 3) := by
              rw [← Real.rpow_add hk0, show (-1 : ℝ) + (ν - 2) = ν - 3 by ring]
          _ ≤ _ := le_rfl
  have hcoeff_nn : 0 ≤ Cs * constUBall (6 - ν) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
      deltaBeta β ^ (ν / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCs.le hcb_pos.le) (by positivity))
      (Real.rpow_nonneg (deltaBeta_pos hβ).le _)
  calc Cs * A * (k : ℝ)⁻¹ * slabRadWeight ν ((4 * k : ℝ)⁻¹)
      = Cs * constUBall (6 - ν) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
          deltaBeta β ^ (ν / 2) * ((k : ℝ)⁻¹ * slabRadWeight ν ((4 * k : ℝ)⁻¹)) := by
        dsimp only [A]; ring
    _ ≤ Cs * constUBall (6 - ν) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt b) ^ ν *
          deltaBeta β ^ (ν / 2) * (C1 * f1 k ν 0) := mul_le_mul_of_nonneg_left hrad_bd hcoeff_nn
    _ = _ := by dsimp only [K]; ring

end Papers.arxiv_2411_07951
