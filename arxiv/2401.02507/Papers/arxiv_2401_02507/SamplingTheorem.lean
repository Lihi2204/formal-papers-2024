module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.SamplingSliceBound

/-!
# Sampling Theorem for Weighted Mixed-Norm Bergman Spaces (`thm:sampling`)

Formalization of the Sampling Theorem (`\label{thm:sampling}`, `eq:sampling1` and `eq:sampling2`)
from Subsection 4.3.2 of Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba,
*Boundedness of the Bergman projection on some weighted mixed norm Lebesgue spaces of the
upper-half space* (`arXiv:2401.02507v1`, `main.tex`, ll. 725–765).

## Main declarations

* `tsum_whitneyLattice_le_eMixedUhNorm`, `real_tsum_whitneyLattice_le`:
  upper sampling inequality (`thm:sampling`, `eq:sampling1`) in `ℝ≥0∞` and `ℝ`.
* `exists_delta_eMixedUhNorm_le_tsum_whitneyLattice`,
  `exists_delta_norm_mixedBergman_le_tsum_whitneyLattice`:
  lower sampling inequality for sufficiently small $\delta$ (`thm:sampling`, `eq:sampling2`) in
  `ℝ≥0∞` and `ℝ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`, ll. 725–765):
* `\label{thm:sampling}` (`eq:sampling1`, `ll. 725–729`, `737–749`):
  `tsum_whitneyLattice_le_eMixedUhNorm`, `real_tsum_whitneyLattice_le`.
* `\label{thm:sampling}` (`eq:sampling2`, `ll. 730–733`, `750–764`):
  `exists_delta_eMixedUhNorm_le_tsum_whitneyLattice`,
  `exists_delta_norm_mixedBergman_le_tsum_whitneyLattice`.

## Formalization Notes

Theorem `thm:sampling` (`ll. 726–733`) inherits the repaired $\delta$-lattice exponent condition
`gammaMin δ < γ` and `γ < gammaMax δ` from Subsection 4.3.1.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### Sampling Theorem: Upper and Lower Bounds (`thm:sampling`) -/

section SamplingTheorem

/-- **Theorem 4.6(a)** (`\label{thm:sampling}`, `eq:sampling1`, `ll. 725–729`, `737–749`):
for $\alpha > -1$, $1 < p, q < \infty$, $0 < \delta < 1$, $\gamma_{\min}(\delta) < \gamma <
\gamma_{\max}(\delta)$, $\Phi \in \mathscr{L} \cup \mathscr{U}$,
$\omega = \mathcal{T}_\Phi^{\vec\varepsilon}$, $k \in \mathbb{R}$, and every
$F \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
$$\sum_{j \in \mathbb{Z}} \left(\sum_{l \in \mathbb{Z}} |F(z_{l,j})|^p\right)^{q/p}
  \omega^k(2^{\gamma j}) 2^{\gamma j (\alpha + 1 + q/p)}
  \le C_\delta \|F\|_{A^{p,q}_{\omega^k,\alpha}}^q.$$ -/
theorem tsum_whitneyLattice_le_eMixedUhNorm {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (_hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℂ → ℂ},
      MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F →
      (∑' j : ℤ,
        (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
          ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
            (whitneyY γ j) ^ (α + 1 + q / p))) ≤
        ENNReal.ofReal C * (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) ^ q := by
  have hp₀ : 0 < p := zero_lt_one.trans hp; have hq₀ : 0 < q := zero_lt_one.trans hq
  have hqp : 0 < q / p := div_pos hq₀ hp₀
  have hd₂₁ : δ ^ 2 < 1 := by nlinarith
  let lam : ℝ := 1 - δ ^ 2 / 20
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  obtain ⟨C_a, hC_a, hball_est⟩ := norm_rpow_le_bergmanBall_integral hp.le
  obtain ⟨C_s, hC_s, hslice_est⟩ := slice_eLpNorm_rpow_le_Ioo hδ₀ hδ₁ hp.le hq.le
  obtain ⟨C_w, hC_w, hweight_comp⟩ := weightOmega_rpow_comparable_of_ratio hΦ ε k α
  let C₁ : ℝ := C_a * (δ ^ 2 / 80) ^ (-2 : ℝ) * (400 / 361 : ℝ)
  let C₂ : ℝ := (C₁ * (δ ^ 2 / 10)) ^ (q / p)
  let C : ℝ := 7 * C₂ * C_s * (C_w * 2)
  refine ⟨C, by positivity, fun {F} hf ↦ ?_⟩
  have hsum_l := tsum_whitneyLattice_slice_le (γ := γ) hΦ hα hp hq hδ₀ hδ₁ ε k hf hC_a hball_est
  have hterm_j : ∀ j : ℤ,
      (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
        ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
          (whitneyY γ j) ^ (α + 1 + q / p)) ≤
      ENNReal.ofReal (C₂ * C_s * (C_w * 2)) *
        ∫⁻ v in Set.Ioi (0 : ℝ),
          ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
            (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
              (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q) := by
    intro j
    have hyj_pos : 0 < whitneyY γ j := whitneyY_pos γ j
    have h1 := ENNReal.rpow_le_rpow (hsum_l j) hqp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₀.ne'] at h1
    have h2 : (C₁ * (δ ^ 2 / 10) * (whitneyY γ j)⁻¹) ^ (q / p) *
        ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p)) =
        C₂ * ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1)) := by
      rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hyj_pos.le),
        ← Real.rpow_neg_one, ← Real.rpow_mul hyj_pos.le]; dsimp [C₂]
      calc (C₁ * (δ ^ 2 / 10)) ^ (q / p) * (whitneyY γ j) ^ (-1 * (q / p)) *
            ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p))
          = (C₁ * (δ ^ 2 / 10)) ^ (q / p) * ((weightOmega Φ ε (whitneyY γ j)) ^ k *
              ((whitneyY γ j) ^ (-1 * (q / p)) * (whitneyY γ j) ^ (α + 1 + q / p))) := by ring
        _ = (C₁ * (δ ^ 2 / 10)) ^ (q / p) *
              ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1)) := by
            rw [← Real.rpow_add hyj_pos]; congr 3; ring
    have h3 : (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
        ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
          (whitneyY γ j) ^ (α + 1 + q / p)) ≤
        ENNReal.ofReal (C₂ * ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1))) *
          (eLpNorm (fun u : ℝ ↦ F (uhpCoord (lam * whitneyY γ j, u)))
            (ENNReal.ofReal p) volume) ^ q := by
      refine (mul_le_mul_of_nonneg_right h1 bot_le).trans_eq ?_
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), h2]
    have hslice := hslice_est F hf.1 (mul_pos hlam_pos hyj_pos)
    have himage_eq : Set.Ioo ((1 - δ ^ 2 / 4) * (lam * whitneyY γ j))
        ((1 + δ ^ 2 / 4) * (lam * whitneyY γ j)) = (lam * ·) '' whitneyIntervalJ δ γ j := by
      rw [whitneyIntervalJ_eq_Ioo (by linarith) j]
      ext v; simp only [Set.mem_Ioo, Set.mem_image]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨lam⁻¹ * v, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hlam_pos.ne' v⟩,
        fun ⟨w, ⟨hw1, hw2⟩, hwv⟩ ↦ ⟨by subst hwv; nlinarith, by subst hwv; nlinarith⟩⟩
      · rw [lt_inv_mul_iff₀ hlam_pos]; linarith
      · rw [inv_mul_lt_iff₀ hlam_pos]; linarith
    rw [himage_eq] at hslice
    have himage_sub : (lam * ·) '' whitneyIntervalJ δ γ j ⊆ Set.Ioi (0 : ℝ) := by
      rintro v ⟨w, hw, rfl⟩; exact mul_pos hlam_pos hw.1
    have himage_open : IsOpen ((lam * ·) '' whitneyIntervalJ δ γ j) :=
      (Homeomorph.mulLeft₀ lam hlam_pos.ne').isOpenMap _ (isOpen_whitneyIntervalJ δ γ j)
    have hwj_nn : 0 ≤ (weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1) :=
      mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε _).le _)
        (Real.rpow_nonneg hyj_pos.le _)
    calc (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
          ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
            (whitneyY γ j) ^ (α + 1 + q / p))
        ≤ ENNReal.ofReal (C₂ * ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1))) *
            (ENNReal.ofReal C_s *
              ∫⁻ v in (lam * ·) '' whitneyIntervalJ δ γ j,
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q *
                  ENNReal.ofReal v⁻¹) :=
          h3.trans (mul_le_mul_of_nonneg_left hslice bot_le)
      _ = ENNReal.ofReal (C₂ * C_s) *
            ∫⁻ v in (lam * ·) '' whitneyIntervalJ δ γ j,
              ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                (whitneyY γ j) ^ (α + 1) * v⁻¹) *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q := by
          rw [← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hwj_nn),
            ← lintegral_const_mul' _
              (fun v : ℝ ↦
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q *
                ENNReal.ofReal v⁻¹) ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _
              (fun v : ℝ ↦ ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                (whitneyY γ j) ^ (α + 1) * v⁻¹) *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q)
              ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun himage_open.measurableSet fun v hv ↦ ?_
          have hv_pos : 0 < v := himage_sub hv
          rw [ENNReal.ofReal_mul (p := C₂ * ((weightOmega Φ ε (whitneyY γ j)) ^ k *
              (whitneyY γ j) ^ (α + 1))) (mul_nonneg (by positivity) hwj_nn),
            ENNReal.ofReal_mul (p := C₂) (by positivity),
            ENNReal.ofReal_mul (p := C₂) (by positivity),
            ENNReal.ofReal_mul (p := (weightOmega Φ ε (whitneyY γ j)) ^ k *
              (whitneyY γ j) ^ (α + 1)) hwj_nn]
          ring
      _ ≤ ENNReal.ofReal (C₂ * C_s) *
            ∫⁻ v in Set.Ioi (0 : ℝ),
              ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
                (ENNReal.ofReal ((C_w * 2) * ((weightOmega Φ ε v) ^ k * v ^ α)) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [← lintegral_indicator himage_open.measurableSet,
            ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_mono fun v ↦ ?_
          by_cases hvm : v ∈ (lam * ·) '' whitneyIntervalJ δ γ j
          · rw [Set.indicator_of_mem hvm, Set.indicator_of_mem (himage_sub hvm),
              Set.indicator_of_mem hvm, one_mul]
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
            have hv_pos : 0 < v := himage_sub hvm
            have hwv_nn : 0 ≤ (weightOmega Φ ε v) ^ k * v ^ α :=
              mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε _).le _)
                (Real.rpow_nonneg hv_pos.le _)
            rw [← himage_eq, Set.mem_Ioo] at hvm
            dsimp [lam] at hvm
            have hv_lo : (1 / 2 : ℝ) * whitneyY γ j ≤ v := by nlinarith [hvm.1]
            have hv_hi : v ≤ 2 * whitneyY γ j := by nlinarith [hvm.2]
            have hlo_ratio : (1 / 2 : ℝ) ≤ (whitneyY γ j)⁻¹ * v := by
              rw [← div_eq_inv_mul, le_div_iff₀ hyj_pos]; exact hv_lo
            have hhi_ratio : (whitneyY γ j)⁻¹ * v ≤ 2 := by
              rw [← div_eq_inv_mul, div_le_iff₀ hyj_pos]; exact hv_hi
            have hwy : whitneyY γ j * v⁻¹ ≤ 2 := by
              rw [← div_eq_mul_inv, div_le_iff₀ hv_pos]; linarith
            rw [Real.rpow_add hyj_pos, Real.rpow_one]
            calc (weightOmega Φ ε (whitneyY γ j)) ^ k *
                  ((whitneyY γ j) ^ α * whitneyY γ j) * v⁻¹
                = ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ α) *
                    (whitneyY γ j * v⁻¹) := by ring
              _ ≤ (C_w * ((weightOmega Φ ε v) ^ k * v ^ α)) * 2 :=
                  mul_le_mul (hweight_comp hyj_pos hv_pos hlo_ratio hhi_ratio)
                    hwy (mul_nonneg hyj_pos.le (inv_nonneg.mpr hv_pos.le))
                    (mul_nonneg hC_w.le hwv_nn)
              _ = (C_w * 2) * ((weightOmega Φ ε v) ^ k * v ^ α) := by ring
          · rw [Set.indicator_of_notMem hvm]; simp [Set.indicator_apply, hvm]
      _ = ENNReal.ofReal (C₂ * C_s * (C_w * 2)) *
            ∫⁻ v in Set.Ioi (0 : ℝ),
              ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
                (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q) := by
          rw [← lintegral_const_mul' _
              (fun v : ℝ ↦ ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
                (ENNReal.ofReal ((C_w * 2) * ((weightOmega Φ ε v) ^ k * v ^ α)) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q))
              ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _
              (fun v : ℝ ↦ ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
                (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q))
              ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
          have hv_pos : 0 < v := Set.mem_Ioi.mp hv
          have hwv_nn : 0 ≤ (weightOmega Φ ε v) ^ k * v ^ α :=
            mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε _).le _)
              (Real.rpow_nonneg hv_pos.le _)
          rw [ENNReal.ofReal_mul (p := C_w * 2) (by positivity),
            ENNReal.ofReal_mul (p := C₂ * C_s) (by positivity)]
          ring
  have hae_slice : AEMeasurable
      (fun v : ℝ ↦ (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q)
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_slice_eLpNorm_of_continuousOn (g := fun v u ↦ F (uhpCoord (v, u))) hp₀
      (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])
      (hf.1.continuousOn.comp continuous_uhpCoord.continuousOn
        fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv)).pow_const q
  have hae_wt : AEMeasurable
      (fun y : ℝ ↦ ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α))
      (volume.restrict (Set.Ioi 0)) :=
    (((continuousOn_weightOmega hΦ.isGrowthFunction ε).rpow_const (fun _ _ ↦ Or.inl
      (weightOmega_pos Φ ε _).ne')).mul (continuousOn_id.rpow_const fun _ hy ↦
        Or.inl (Set.mem_Ioi.mp hy).ne')).aestronglyMeasurable
      measurableSet_Ioi |>.aemeasurable.ennreal_ofReal
  have hmeas_v : ∀ j : ℤ, AEMeasurable
      (fun v : ℝ ↦ ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
        (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
          (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q))
      (volume.restrict (Set.Ioi 0)) := fun j ↦
    AEMeasurable.mul (measurable_const.indicator
      ((Homeomorph.mulLeft₀ lam hlam_pos.ne').isOpenMap _
        (isOpen_whitneyIntervalJ δ γ j)).measurableSet).aemeasurable
      (AEMeasurable.mul hae_wt hae_slice)
  calc (∑' j : ℤ,
        (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
          ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
            (whitneyY γ j) ^ (α + 1 + q / p)))
      ≤ ∑' j : ℤ, ENNReal.ofReal (C₂ * C_s * (C_w * 2)) *
          ∫⁻ v in Set.Ioi (0 : ℝ),
            ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
              (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q) :=
        tsum_le_tsum hterm_j
    _ = ENNReal.ofReal (C₂ * C_s * (C_w * 2)) *
          ∫⁻ v in Set.Ioi (0 : ℝ), ∑' j : ℤ,
            ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v *
              (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q) := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum hmeas_v]
    _ ≤ ENNReal.ofReal (C₂ * C_s * (C_w * 2)) *
          ∫⁻ v in Set.Ioi (0 : ℝ), 7 *
            (ENNReal.ofReal ((weightOmega Φ ε v) ^ k * v ^ α) *
              (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ q) := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) bot_le
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [ENNReal.tsum_mul_right]; refine mul_le_mul_of_nonneg_right ?_ bot_le
        obtain ⟨hfin, hcard⟩ :=
          finite_and_ncard_scaled_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min hlam_pos hv
        let S_v : Set ℤ := {j : ℤ | v ∈ (lam * ·) '' whitneyIntervalJ δ γ j}
        have heq : (fun j : ℤ ↦ ((lam * ·) '' whitneyIntervalJ δ γ j).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) v) = S_v.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext j; by_cases h : v ∈ (lam * ·) '' whitneyIntervalJ δ γ j <;>
            [rw [Set.indicator_of_mem h, Set.indicator_of_mem (show j ∈ S_v from h)];
             rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show j ∉ S_v from h)]]
        calc (∑' j : ℤ, ((lam * ·) '' whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) v)
            = ∑' j : ℤ, S_v.indicator (fun _ ↦ (1 : ℝ≥0∞)) j := congr_arg tsum heq
          _ = ∑ j ∈ hfin.toFinset, S_v.indicator (fun _ ↦ (1 : ℝ≥0∞)) j := tsum_eq_sum fun j hj ↦
              Set.indicator_of_notMem (fun h ↦ hj (hfin.mem_toFinset.mpr h)) _
          _ = (hfin.toFinset.card : ℝ≥0∞) := by
              rw [Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hj) _,
                Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = (S_v.ncard : ℝ≥0∞) := by rw [← Set.ncard_eq_toFinset_card S_v hfin]
          _ ≤ 7 := by exact_mod_cast hcard
    _ = ENNReal.ofReal C * (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) ^ q := by
        rw [lintegral_const_mul' (7 : ℝ≥0∞) _ ENNReal.ofNat_ne_top,
          ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
          show C₂ * C_s * (C_w * 2) * 7 = C by dsimp [C]; ring,
          eMixedUhNorm_rpow_eq_lintegral hp₀ hq₀ hf.1, uhpVerticalMeasure_def,
          lintegral_withDensity_eq_lintegral_mul₀ hae_wt hae_slice]
        rfl

private lemma ofReal_whitneyLattice_term_eq {Φ : ℝ → ℝ} (ε : Bool × Bool) (k α p q δ γ : ℝ)
    (hp₀ : 0 < p) (hq₀ : 0 < q) (F : ℂ → ℂ)
    (hsum_l : ∀ j : ℤ, Summable (fun l : ℤ ↦ ‖F (whitneyLattice δ γ l j)‖ ^ p)) (j : ℤ) :
    ENNReal.ofReal ((∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
      ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p))) =
    (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
      ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
        (whitneyY γ j) ^ (α + 1 + q / p)) := by
  rw [ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (div_nonneg hq₀.le hp₀.le),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_l j)]

/-- Real-valued form of **Theorem 4.6(a)** (`\label{thm:sampling}`, `eq:sampling1`):
both the inner $l$-series and outer $j$-series are summable in $\mathbb{R}$, and
$$\sum_{j \in \mathbb{Z}} \left(\sum_{l \in \mathbb{Z}} |F(z_{l,j})|^p\right)^{q/p}
  \omega^k(2^{\gamma j}) 2^{\gamma j (\alpha + 1 + q/p)}
  \le C \|F\|_{A^{p,q}_{\omega^k,\alpha}}^q.$$ -/
theorem real_tsum_whitneyLattice_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℂ → ℂ},
      MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F →
      (∀ j : ℤ, Summable (fun l : ℤ ↦ ‖F (whitneyLattice δ γ l j)‖ ^ p)) ∧
      Summable (fun j : ℤ ↦
        (∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
          ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p))) ∧
      (∑' j : ℤ,
        (∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
          ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p))) ≤
        C * (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F).toReal ^ q := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hqp : 0 < q / p := div_pos hq₀ hp₀
  obtain ⟨C, hC, hle_all⟩ :=
    tsum_whitneyLattice_le_eMixedUhNorm hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
  refine ⟨C, hC, fun {F} hf ↦ ?_⟩
  have hle := hle_all hf
  let N : ℝ≥0∞ := eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F
  have hN_fin : N ≠ ⊤ := hf.2.eProdLpNorm_ne_top
  have htop : (∑' j : ℤ,
      (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
        ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
          (whitneyY γ j) ^ (α + 1 + q / p))) < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq₀.le hN_fin))
  have hsum_l : ∀ j : ℤ, Summable (fun l : ℤ ↦ ‖F (whitneyLattice δ γ l j)‖ ^ p) := by
    intro j
    have hj_lt := (le_tsum _ j).trans_lt htop
    have hw_pos : 0 < (weightOmega Φ ε (whitneyY γ j)) ^ k *
        (whitneyY γ j) ^ (α + 1 + q / p) :=
      mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε _) _)
        (Real.rpow_pos_of_pos (whitneyY_pos γ j) _)
    have hp_lt : (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hw_pos).ne'] at hj_lt; exact lt_irrefl ⊤ hj_lt
    have hl_lt : (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_rpow_of_pos hqp] at hp_lt; exact lt_irrefl ⊤ hp_lt
    exact ENNReal.summable_toReal hl_lt.ne |>.congr fun l ↦ ENNReal.toReal_ofReal (by positivity)
  have hterm_eq := ofReal_whitneyLattice_term_eq (Φ := Φ) ε k α p q δ γ hp₀ hq₀ F hsum_l
  have hterm_nn : ∀ j : ℤ, 0 ≤
      (∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
        ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p)) :=
    fun j ↦ mul_nonneg
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
      (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε _).le _)
        (Real.rpow_nonneg (whitneyY_pos γ j).le _))
  have hsum_j : Summable (fun j : ℤ ↦
      (∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
        ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p))) := by
    have hfin_j : (∑' j : ℤ, ENNReal.ofReal
        ((∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
          ((weightOmega Φ ε (whitneyY γ j)) ^ k *
            (whitneyY γ j) ^ (α + 1 + q / p)))) ≠ ⊤ := by
      simp_rw [hterm_eq]; exact htop.ne
    exact ENNReal.summable_toReal hfin_j |>.congr fun j ↦ ENNReal.toReal_ofReal (hterm_nn j)
  refine ⟨hsum_l, hsum_j, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_j, ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq₀.le, ENNReal.ofReal_toReal hN_fin]
  simpa only [hterm_eq] using hle

private lemma slice_eLpNorm_rpow_le_atomicCarleson_add_lattice
    {p q δ γ C_b : ℝ} (hp : 1 < p) (hq : 1 < q) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hC_b : 0 < C_b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (hsub_ball_est : ∀ (G : ℂ → ℂ), DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet →
      ∀ (r : ℝ), 0 < r → r ≤ δ ^ 2 →
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∀ ζ ∈ UpperHalfPlane.upperHalfPlaneSet,
        bergmanDist z ζ < r →
        ENNReal.ofReal (‖G z - G ζ‖ ^ p) ≤
          ENNReal.ofReal (C_b * r ^ p) *
            ∫⁻ vu : ℝ × ℝ,
              (bergmanBall (1 / 8) z).indicator
                (fun w ↦ ENNReal.ofReal (‖G w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
              ∂(volume.prod volume))
    (j : ℤ) {y : ℝ} (hy : y ∈ whitneyIntervalJ δ γ j) :
    (eLpNorm (fun x : ℝ ↦ F (uhpCoord (y, x))) (ENNReal.ofReal p) volume) ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
        (ENNReal.ofReal (C_b ^ (q / p) * δ ^ (2 * q)) *
          (∫⁻ vu : ℝ × ℝ,
            ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
              ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
            ∂((volume.restrict (Set.Ioi 0)).prod volume)) ^ (q / p) +
        ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
          (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hqp : 0 < q / p := div_pos hq₀ hp₀
  have hy_pos : 0 < y := hy.1
  have hsm_prod := aestronglyMeasurable_uhpCoord_prod hF
  have hsm_y := aestronglyMeasurable_uhpCoord_slice hF hy_pos
  have hdiff_pt : ∀ (l : ℤ) (x : ℝ), x ∈ whitneyIntervalI δ γ l j →
      ENNReal.ofReal (‖F (uhpCoord (y, x)) - F (whitneyLattice δ γ l j)‖ ^ p) ≤
        ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
          ∫⁻ vu : ℝ × ℝ,
            ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) *
              ({x' : ℝ | ‖uhpCoord (y, x') - uhpCoord vu‖ < y / (2 * Real.sqrt 2)}).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) x *
              ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
            ∂((volume.restrict (Set.Ioi 0)).prod volume) := by
    intro l x hx
    have hbox_mem : uhpCoord (y, x) ∈ bergmanBall (δ ^ 2) (whitneyLattice δ γ l j) :=
      whitneyBox_subset_bergmanBall hδ₀ hδ₁ l j ⟨by simpa [uhpCoord_re] using hx,
        by simpa [uhpCoord_im] using hy⟩
    refine (hsub_ball_est F hF (δ ^ 2) (sq_pos_of_pos hδ₀) le_rfl _
      (uhpCoord_mem_upperHalfPlaneSet hy_pos) _
      (whitneyLattice_mem_upperHalfPlaneSet δ γ l j) hbox_mem.2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    let S_ball : Set (ℝ × ℝ) := {vu : ℝ × ℝ | uhpCoord vu ∈ bergmanBall (1 / 8) (uhpCoord (y, x))}
    have hSball_sub : S_ball ⊆ Set.Ioi 0 ×ˢ Set.univ :=
      fun _ hvu ↦ ⟨by simpa [uhpCoord_im] using hvu.1, Set.mem_univ _⟩
    have hind_eq : (fun vu : ℝ × ℝ ↦ (bergmanBall (1 / 8) (uhpCoord (y, x))).indicator
        (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)) =
        S_ball.indicator (fun vu ↦ ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p * vu.1 ^ (-2 : ℝ))) := by
      ext vu; by_cases hvu : vu ∈ S_ball
      · have hvu' : uhpCoord vu ∈ bergmanBall (1 / 8) (uhpCoord (y, x)) := hvu
        rw [Set.indicator_of_mem hvu', Set.indicator_of_mem hvu]; simp [uhpCoord_im]
      · have hvu' : uhpCoord vu ∉ bergmanBall (1 / 8) (uhpCoord (y, x)) := hvu
        rw [Set.indicator_of_notMem hvu', Set.indicator_of_notMem hvu]
    rw [hind_eq, lintegral_indicator_prod_Ioi hSball_sub]
    refine lintegral_mono fun vu ↦ ?_
    by_cases hvu : vu ∈ S_ball
    · have hnorm := norm_sub_lt_of_mem_bergmanBall_eighth hy_pos hvu
      rw [Set.indicator_of_mem hvu, Set.indicator_of_mem hnorm, mul_one,
        ENNReal.ofReal_mul (by positivity)]
    · simp [hvu]
  have hpt_x : ∀ x : ℝ,
      ENNReal.ofReal (‖F (uhpCoord (y, x))‖ ^ p) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
          ((∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
            (fun x' ↦
              ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)) x) +
          ∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
            (fun _ ↦ ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) x) := by
    intro x
    obtain ⟨l₀, hl₀⟩ := Set.mem_iUnion.mp
      (by rw [iUnion_whitneyIntervalI hδ₀ γ j]; exact Set.mem_univ x :
        x ∈ ⋃ l : ℤ, whitneyIntervalI δ γ l j)
    have htri : ‖F (uhpCoord (y, x))‖ ^ p ≤
        (2 : ℝ) ^ (p - 1) * (‖F (uhpCoord (y, x)) - F (whitneyLattice δ γ l₀ j)‖ ^ p +
          ‖F (whitneyLattice δ γ l₀ j)‖ ^ p) := by
      have hnorm_le : ‖F (uhpCoord (y, x))‖ ≤
          ‖F (uhpCoord (y, x)) - F (whitneyLattice δ γ l₀ j)‖ +
            ‖F (whitneyLattice δ γ l₀ j)‖ := by
        simpa using norm_add_le (F (uhpCoord (y, x)) - F (whitneyLattice δ γ l₀ j))
          (F (whitneyLattice δ γ l₀ j))
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp₀.le).trans
        (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp.le)
    calc ENNReal.ofReal (‖F (uhpCoord (y, x))‖ ^ p)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1) *
            (‖F (uhpCoord (y, x)) - F (whitneyLattice δ γ l₀ j)‖ ^ p +
              ‖F (whitneyLattice δ γ l₀ j)‖ ^ p)) := ENNReal.ofReal_le_ofReal htri
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            ((∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
              (fun x' ↦
                ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)) x) +
            ∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
              (fun _ ↦ ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) x) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) bot_le
          · exact (Set.indicator_of_mem hl₀ _).symm.trans_le
              (le_tsum (fun l ↦ (whitneyIntervalI δ γ l j).indicator
                (fun x' ↦ ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p))
                x) l₀)
          · exact (Set.indicator_of_mem hl₀ _).symm.trans_le
              (le_tsum (fun l ↦ (whitneyIntervalI δ γ l j).indicator
                (fun _ ↦ ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) x) l₀)
  have hmeas_diff : ∀ l : ℤ, AEMeasurable
      ((whitneyIntervalI δ γ l j).indicator
        (fun x' ↦ ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)))
      volume := fun l ↦
    ((hsm_y.sub aestronglyMeasurable_const).norm.aemeasurable.pow_const p).ennreal_ofReal.indicator
      (measurableSet_whitneyIntervalI δ γ l j)
  have hint_diff : (∫⁻ x : ℝ, ∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
      (fun x' ↦ ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)) x) ≤
      ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
        ∫⁻ vu : ℝ × ℝ,
          ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
            ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
          ∂((volume.restrict (Set.Ioi 0)).prod volume) := by
    rw [lintegral_tsum hmeas_diff]
    let μ_vu : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
    have : SigmaFinite μ_vu := inferInstance
    let ind_l : ℤ → ℝ → (ℝ × ℝ) → ℝ≥0∞ := fun l x vu ↦
      (whitneyIntervalI δ γ l j ∩
        {x' : ℝ | ‖uhpCoord (y, x') - uhpCoord vu‖ < y / (2 * Real.sqrt 2)}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) x
    have hmeas_ind : ∀ l : ℤ, Measurable (fun p : ℝ × (ℝ × ℝ) ↦ ind_l l p.1 p.2) := by
      intro l
      have hcont : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ ‖uhpCoord (y, p.1) - uhpCoord p.2‖) :=
        ((continuous_uhpCoord.comp (continuous_const.prodMk continuous_fst)).sub
          (continuous_uhpCoord.comp continuous_snd)).norm
      exact measurable_const.indicator
        (((measurableSet_whitneyIntervalI δ γ l j).preimage measurable_fst).inter
          (isOpen_lt hcont continuous_const).measurableSet)
    let W : (ℝ × ℝ) → ℝ≥0∞ := fun vu ↦
      ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
    have hW_aem : AEMeasurable W μ_vu :=
      AEMeasurable.mul ((hsm_prod.norm.aemeasurable.pow_const p).ennreal_ofReal)
        ((measurable_fst.pow_const (-2 : ℝ)).ennreal_ofReal.aemeasurable)
    have hterm_l : ∀ l : ℤ,
        (∫⁻ x : ℝ, (whitneyIntervalI δ γ l j).indicator
          (fun x' ↦ ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)) x) ≤
        ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
          ∫⁻ x : ℝ, ∫⁻ vu : ℝ × ℝ, W vu * ind_l l x vu ∂μ_vu := by
      intro l
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ whitneyIntervalI δ γ l j
      · rw [Set.indicator_of_mem hx]; refine (hdiff_pt l x hx).trans_eq ?_
        congr 1; refine lintegral_congr fun vu ↦ ?_
        dsimp [W, ind_l]
        by_cases hball : ‖uhpCoord (y, x) - uhpCoord vu‖ < y / (2 * Real.sqrt 2)
        · simp [hx, hball, mul_comm]
        · simp [hball]
      · simp [hx, ind_l]
    calc (∑' l : ℤ, ∫⁻ x : ℝ, (whitneyIntervalI δ γ l j).indicator
          (fun x' ↦ ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)) x)
        ≤ ∑' l : ℤ, ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
            ∫⁻ x : ℝ, ∫⁻ vu : ℝ × ℝ, W vu * ind_l l x vu ∂μ_vu := tsum_le_tsum hterm_l
      _ = ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
            ∫⁻ x : ℝ, ∑' l : ℤ, ∫⁻ vu : ℝ × ℝ, W vu * ind_l l x vu ∂μ_vu := by
          have hae_prod : ∀ l : ℤ,
              AEMeasurable (fun p : ℝ × (ℝ × ℝ) ↦ W p.2 * ind_l l p.1 p.2) (volume.prod μ_vu) :=
            fun l ↦ AEMeasurable.mul (hW_aem.comp_snd) (hmeas_ind l).aemeasurable
          rw [ENNReal.tsum_mul_left,
            lintegral_tsum fun l ↦ AEMeasurable.lintegral_prod_right' (hae_prod l)]
      _ = ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
            ∫⁻ x : ℝ, ∫⁻ vu : ℝ × ℝ, W vu * (∑' l : ℤ, ind_l l x vu) ∂μ_vu := by
          congr 1; refine lintegral_congr fun x ↦ ?_
          have hae_vu : ∀ l : ℤ, AEMeasurable (fun vu : ℝ × ℝ ↦ W vu * ind_l l x vu) μ_vu :=
            fun l ↦ AEMeasurable.mul hW_aem
              ((hmeas_ind l).comp (measurable_const.prodMk measurable_id)).aemeasurable
          rw [← lintegral_tsum hae_vu]
          exact lintegral_congr fun vu ↦ ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
            ∫⁻ vu : ℝ × ℝ, (∫⁻ x : ℝ, W vu * (∑' l : ℤ, ind_l l x vu)) ∂μ_vu := by
          congr 1
          have hae_swap : AEMeasurable
              (Function.uncurry fun (x : ℝ) (vu : ℝ × ℝ) ↦ W vu * (∑' l : ℤ, ind_l l x vu))
              (volume.prod μ_vu) :=
            AEMeasurable.mul (hW_aem.comp_snd)
              (AEMeasurable.tsum fun l ↦ (hmeas_ind l).aemeasurable)
          exact lintegral_lintegral_swap hae_swap
      _ = ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
            ∫⁻ vu : ℝ × ℝ,
              ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
                ENNReal.ofReal (vu.1 ^ (-2 : ℝ)) ∂μ_vu := by
          congr 1; refine lintegral_congr fun vu ↦ ?_
          have hae_ind_vu : AEMeasurable (fun x : ℝ ↦ ∑' l : ℤ, ind_l l x vu) volume :=
            AEMeasurable.tsum fun l ↦
              ((hmeas_ind l).comp (measurable_id.prodMk measurable_const)).aemeasurable
          rw [lintegral_const_mul'' (W vu) hae_ind_vu]
          have hcar : (∫⁻ x : ℝ, ∑' l : ℤ, ind_l l x vu) = atomicCarlesonInner δ γ y vu.2 vu.1 j :=
            rfl
          rw [hcar]; dsimp [W]; ring
  have hint_lat : (∫⁻ x : ℝ, ∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
      (fun _ ↦ ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) x) =
      ENNReal.ofReal ((δ ^ 2 / 2) * whitneyY γ j) *
        ∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p) := by
    rw [lintegral_tsum fun _ ↦ (measurable_const.indicator
        (measurableSet_whitneyIntervalI δ γ _ j)).aemeasurable]
    have hvol_I : ∀ l : ℤ,
        (∫⁻ x : ℝ, (whitneyIntervalI δ γ l j).indicator
          (fun _ ↦ ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) x) =
        ENNReal.ofReal ((δ ^ 2 / 2) * whitneyY γ j) *
          ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p) := by
      intro l
      rw [lintegral_indicator (measurableSet_whitneyIntervalI δ γ l j), setLIntegral_const,
        whitneyIntervalI_eq_Ioo, Real.volume_Ioo]
      have hlen : whitneyX δ γ l j + (δ ^ 2 / 4) * whitneyY γ j -
          (whitneyX δ γ l j - (δ ^ 2 / 4) * whitneyY γ j) = (δ ^ 2 / 2) * whitneyY γ j := by ring
      rw [hlen, mul_comm]
    simp_rw [hvol_I, ENNReal.tsum_mul_left]
  have hpow_q : (eLpNorm (fun x : ℝ ↦ F (uhpCoord (y, x))) (ENNReal.ofReal p) volume) ^ q =
      (∫⁻ x : ℝ, ENNReal.ofReal (‖F (uhpCoord (y, x))‖ ^ p)) ^ (q / p) := by
    rw [lintegral_slice_ofReal_rpow_eq hp₀ hsm_y, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₀.ne']
  rw [hpow_q]
  have hint_bound : (∫⁻ x : ℝ, ENNReal.ofReal (‖F (uhpCoord (y, x))‖ ^ p)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
        (ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
          (∫⁻ vu : ℝ × ℝ,
            ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
              ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
            ∂((volume.restrict (Set.Ioi 0)).prod volume)) +
        ENNReal.ofReal ((δ ^ 2 / 2) * whitneyY γ j) *
          ∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) := by
    calc (∫⁻ x : ℝ, ENNReal.ofReal (‖F (uhpCoord (y, x))‖ ^ p))
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            ((∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
              (fun x' ↦
                ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)) x) +
            ∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
              (fun _ ↦ ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) x) := lintegral_mono hpt_x
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            ((∫⁻ x : ℝ, ∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
              (fun x' ↦
                ENNReal.ofReal (‖F (uhpCoord (y, x')) - F (whitneyLattice δ γ l j)‖ ^ p)) x) +
            ∫⁻ x : ℝ, ∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator
              (fun _ ↦ ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) x) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (AEMeasurable.tsum hmeas_diff)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hint_diff hint_lat.le) bot_le
  calc (∫⁻ x : ℝ, ENNReal.ofReal (‖F (uhpCoord (y, x))‖ ^ p)) ^ (q / p)
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
          (ENNReal.ofReal (C_b * (δ ^ 2) ^ p) *
            (∫⁻ vu : ℝ × ℝ,
              ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
                ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
              ∂((volume.restrict (Set.Ioi 0)).prod volume)) +
          ENNReal.ofReal ((δ ^ 2 / 2) * whitneyY γ j) *
            ∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p))) ^ (q / p) :=
        ENNReal.rpow_le_rpow hint_bound hqp.le
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
          (ENNReal.ofReal (C_b ^ (q / p) * δ ^ (2 * q)) *
            (∫⁻ vu : ℝ × ℝ,
              ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
                ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
              ∂((volume.restrict (Set.Ioi 0)).prod volume)) ^ (q / p) +
          ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
            (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le]
        refine (mul_le_mul_of_nonneg_left (ennreal_add_rpow_le hqp) bot_le).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_comm (((2 : ℝ) ^ (p - 1)) ^ (q / p)) _]
        congr 1
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le, ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hqp.le,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (whitneyY_pos γ j).le) hqp.le]
        congr 1; congr 1
        rw [Real.mul_rpow hC_b.le (by positivity), ← Real.rpow_natCast δ 2,
          ← Real.rpow_mul hδ₀.le, ← Real.rpow_mul hδ₀.le]
        congr 2; push_cast; field_simp [hp₀.ne']

/-- **Theorem 4.6(b)** (`\label{thm:sampling}`, `eq:sampling2`, `ll. 729–733`, `750–765`):
for $\alpha > -1$, $1 < p, q < \infty$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $\omega =
\mathcal{T}_\Phi^{\vec\varepsilon}$, and $k \in \mathbb{R}$, there exists $\delta_0 \in (0, 1)$
(independent of $F$) such that for every $0 < \delta < \delta_0$, $\gamma_{\min}(\delta) < \gamma <
\gamma_{\max}(\delta)$, and every $F \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
$$\|F\|_{A^{p,q}_{\omega^k,\alpha}}^q \le C'_\delta \sum_{j \in \mathbb{Z}}
  \left(\sum_{l \in \mathbb{Z}} |F(z_{l,j})|^p\right)^{q/p}
  \omega^k(2^{\gamma j}) 2^{\gamma j (\alpha + 1 + q/p)}.$$ -/
theorem exists_delta_eMixedUhNorm_le_tsum_whitneyLattice {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ {δ γ : ℝ}, 0 < δ → δ < δ₀ → gammaMin δ < γ → γ < gammaMax δ →
      ∃ C' : ℝ, 0 < C' ∧
        ∀ {F : ℂ → ℂ}, MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F →
          (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) ^ q ≤
            ENNReal.ofReal C' *
              ∑' j : ℤ,
                (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
                  ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                    (whitneyY γ j) ^ (α + 1 + q / p)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₀ : 0 < q := zero_lt_one.trans hq
  obtain ⟨C_b, hC_b, δ_b, hδ_b0, _, hsub_ball_est⟩ :=
    norm_sub_rpow_le_bergmanBall_integral_of_radius hp.le (le_rfl : (1 / 8 : ℝ) ≤ 1 / 8)
  obtain ⟨C_carl, hC_carl, hcarl_le⟩ := uniform_atomicCarlesonIntegral_le hΦ hα hp.le hq.le ε k
  obtain ⟨C_w, hC_w, hweight_comp⟩ := weightOmega_rpow_comparable_of_ratio hΦ ε k α
  let C_sub : ℝ := (2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p) * C_b ^ (q / p)
  have hC_sub : 0 < C_sub := by positivity
  let δ_sm : ℝ := (1 / (2 * C_sub * C_carl)) ^ (1 / (2 * q))
  let δ₀ : ℝ := min (min (Real.sqrt δ_b) δ_sm) 1 / 2
  refine ⟨δ₀, by positivity, ?_, fun {δ γ} hδ₀ hδ_lt hγ_min hγ_max ↦ ?_⟩
  · have := min_le_right (min (Real.sqrt δ_b) δ_sm) 1; dsimp [δ₀]; linarith
  have hδ₁ : δ < 1 := by
    have := min_le_right (min (Real.sqrt δ_b) δ_sm) 1; dsimp [δ₀] at hδ_lt; linarith
  have hd₂₁ : δ ^ 2 < 1 := by nlinarith
  have hγ_pos : 0 < γ := (gammaMin_pos hδ₀ hδ₁).trans hγ_min
  have hδ_sq_lt_b : δ ^ 2 < δ_b := by
    have hlt_sqrt : δ < Real.sqrt δ_b := by
      have hle : min (min (Real.sqrt δ_b) δ_sm) 1 ≤ Real.sqrt δ_b :=
        (min_le_left _ _).trans (min_le_left _ _)
      dsimp [δ₀] at hδ_lt; linarith [Real.sqrt_pos.mpr hδ_b0]
    calc δ ^ 2 < (Real.sqrt δ_b) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos hδ₀, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hlt_sqrt)
      _ = δ_b := Real.sq_sqrt hδ_b0.le
  have hδ_small_cond : C_sub * C_carl * δ ^ (2 * q) ≤ 1 / 2 := by
    have hlt_sm : δ ≤ δ_sm := by
      have hle : min (min (Real.sqrt δ_b) δ_sm) 1 ≤ δ_sm :=
        (min_le_left _ _).trans (min_le_right _ _)
      dsimp [δ₀] at hδ_lt; linarith
    have hpow := Real.rpow_le_rpow hδ₀.le hlt_sm (by positivity : (0 : ℝ) ≤ 2 * q)
    dsimp [δ_sm] at hpow
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at hpow
    calc C_sub * C_carl * δ ^ (2 * q)
        ≤ C_sub * C_carl * (1 / (2 * C_sub * C_carl)) := by gcongr
      _ = 1 / 2 := by field_simp [hC_sub.ne', hC_carl.ne']
  let C_lat : ℝ := 2 * ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p) *
    (δ ^ 2 / 2) ^ (q / p) * (δ ^ 2 / 2) * C_w)
  refine ⟨C_lat, by positivity, fun {F} hf ↦ ?_⟩
  let N : ℝ≥0∞ := eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F
  have hN_fin : N ≠ ⊤ := hf.2.eProdLpNorm_ne_top
  have hNq_fin : N ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq₀.le hN_fin
  have hsub_est' : ∀ (G : ℂ → ℂ), DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet →
      ∀ (r : ℝ), 0 < r → r ≤ δ ^ 2 →
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∀ ζ ∈ UpperHalfPlane.upperHalfPlaneSet,
        bergmanDist z ζ < r →
        ENNReal.ofReal (‖G z - G ζ‖ ^ p) ≤
          ENNReal.ofReal (C_b * r ^ p) *
            ∫⁻ vu : ℝ × ℝ,
              (bergmanBall (1 / 8) z).indicator
                (fun w ↦ ENNReal.ofReal (‖G w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
              ∂(volume.prod volume) := fun G hG r hr₀ hr_le z hz ζ hζ hdist ↦
    hsub_ball_est G hG r hr₀ (lt_of_le_of_lt hr_le hδ_sq_lt_b) z hz ζ hζ hdist
  have hinner_j :=
    slice_eLpNorm_rpow_le_atomicCarleson_add_lattice (γ := γ) hp hq hδ₀ hδ₁ hC_b hf.1 hsub_est'
  have hae_Ioi : ∀ᵐ y ∂uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α, 0 < y := by
    rw [ae_iff]; exact uhpVerticalMeasure_compl_Ioi _ _
  have hpt_y : ∀ᵐ y ∂uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α,
      (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y, u))) (ENNReal.ofReal p) volume) ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p) *
          (C_b ^ (q / p) * δ ^ (2 * q))) *
        (∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun y' ↦
          (∫⁻ vu : ℝ × ℝ,
            ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y' vu.2 vu.1 j *
              ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
            ∂((volume.restrict (Set.Ioi 0)).prod volume)) ^ (q / p)) y) +
      ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
        ∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦
          ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
            (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y := by
    filter_upwards [hae_Ioi] with y hy
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp
      (by rw [iUnion_whitneyIntervalJ hδ₀ hδ₁ hγ_pos hγ_max]; exact hy :
        y ∈ ⋃ j : ℤ, whitneyIntervalJ δ γ j)
    refine (hinner_j j₀ hj₀).trans ?_
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left
        ((Set.indicator_of_mem hj₀ _).symm.trans_le
          (le_tsum (fun j ↦ (whitneyIntervalJ δ γ j).indicator (fun y' ↦
            (∫⁻ vu : ℝ × ℝ,
              ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y' vu.2 vu.1 j *
                ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
              ∂((volume.restrict (Set.Ioi 0)).prod volume)) ^ (q / p)) y) j₀)) bot_le
    · exact mul_le_mul_of_nonneg_left
        ((Set.indicator_of_mem hj₀ _).symm.trans_le
          (le_tsum (fun j ↦ (whitneyIntervalJ δ γ j).indicator (fun _ ↦
            ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
              (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y)
            j₀)) bot_le
  have hmeas_lat_y : Measurable (fun y : ℝ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
        ∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦
          ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
            (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y) :=
    Measurable.const_mul (Measurable.tsum fun j ↦
      measurable_const.indicator (measurableSet_whitneyIntervalJ δ γ j)) _
  have hint_lat_y : (∫⁻ y : ℝ,
      ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
        ∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦
          ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
            (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y
      ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α)) ≤
      ENNReal.ofReal (C_lat / 2) *
        ∑' j : ℤ,
          (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
            ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
              (whitneyY γ j) ^ (α + 1 + q / p)) := by
    rw [lintegral_const_mul _ (Measurable.tsum fun j ↦
      measurable_const.indicator (measurableSet_whitneyIntervalJ δ γ j)),
      lintegral_tsum fun j ↦ (measurable_const.indicator
        (measurableSet_whitneyIntervalJ δ γ j)).aemeasurable, ← ENNReal.tsum_mul_left]
    have hterm_j_le : ∀ j : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
          (∫⁻ y : ℝ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦
            ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
              (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y
            ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α)) ≤
        ENNReal.ofReal (C_lat / 2) *
          ((∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
            ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
              (whitneyY γ j) ^ (α + 1 + q / p))) := by
      intro j
      have hyj_pos : 0 < whitneyY γ j := whitneyY_pos γ j
      have hsub_j : whitneyIntervalJ δ γ j ⊆ Set.Ioi (0 : ℝ) := whitneyIntervalJ_subset_Ioi δ γ j
      rw [lintegral_indicator (measurableSet_whitneyIntervalJ δ γ j), setLIntegral_const,
        uhpVerticalMeasure_def, withDensity_apply _ (measurableSet_whitneyIntervalJ δ γ j),
        Measure.restrict_restrict_of_subset hsub_j]
      have hdens_le : (∫⁻ y in whitneyIntervalJ δ γ j,
          ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α)) ≤
          ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) *
            (C_w * ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ α))) := by
        refine (setLIntegral_mono' (measurableSet_whitneyIntervalJ δ γ j)
          (g := fun _ ↦ ENNReal.ofReal (C_w * ((weightOmega Φ ε (whitneyY γ j)) ^ k *
            (whitneyY γ j) ^ α))) fun y hy ↦ ?_).trans_eq ?_
        · refine ENNReal.ofReal_le_ofReal ?_
          have hy_pos : 0 < y := hsub_j hy
          rw [whitneyIntervalJ_eq_Ioo (by linarith) j, Set.mem_Ioo] at hy
          have hlo : (1 / 2 : ℝ) ≤ y⁻¹ * whitneyY γ j := by
            rw [← div_eq_inv_mul, le_div_iff₀ hy_pos]; nlinarith [hy.2]
          have hhi : y⁻¹ * whitneyY γ j ≤ 2 := by
            rw [← div_eq_inv_mul, div_le_iff₀ hy_pos]; nlinarith [hy.1]
          exact hweight_comp hy_pos hyj_pos hlo hhi
        · rw [setLIntegral_const, whitneyIntervalJ_eq_Ioo (by linarith) j, Real.volume_Ioo]
          have hlen : (1 + δ ^ 2 / 4) * whitneyY γ j - (1 - δ ^ 2 / 4) * whitneyY γ j =
              (δ ^ 2 / 2) * whitneyY γ j := by ring
          rw [hlen, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
            (ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
              (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
              ∫⁻ y in whitneyIntervalJ δ γ j,
                ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
              (ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
                (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
                ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) *
                  (C_w * ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ α)))) := by
            gcongr
        _ = (ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
              ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
              ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) *
                (C_w * ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ α)))) *
              (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) := by ring
        _ = (ENNReal.ofReal (C_lat / 2) *
              ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                (whitneyY γ j) ^ (α + 1 + q / p))) *
              (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) := by
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [Real.mul_rpow (by positivity) hyj_pos.le]
            have hy_exp : (whitneyY γ j) ^ (α + 1 + q / p) =
                (whitneyY γ j) ^ (q / p) * ((whitneyY γ j) ^ α * whitneyY γ j) := by
              rw [Real.rpow_add hyj_pos, Real.rpow_add hyj_pos, Real.rpow_one]; ring
            rw [hy_exp]; dsimp [C_lat]; ring
        _ = ENNReal.ofReal (C_lat / 2) *
              ((∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
                ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                  (whitneyY γ j) ^ (α + 1 + q / p))) := by ring
    calc ∑' j : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
            (∫⁻ y : ℝ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦
              ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
                (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y
              ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α))
        ≤ ∑' j : ℤ,
            ENNReal.ofReal (C_lat / 2) *
              ((∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
                ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                  (whitneyY γ j) ^ (α + 1 + q / p))) := tsum_le_tsum hterm_j_le
      _ = ENNReal.ofReal (C_lat / 2) *
            ∑' j : ℤ,
              (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
                ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                  (whitneyY γ j) ^ (α + 1 + q / p)) := by rw [ENNReal.tsum_mul_left]
  have houter_bound : N ^ q ≤
      ENNReal.ofReal (C_sub * C_carl * δ ^ (2 * q)) * N ^ q +
        ENNReal.ofReal (C_lat / 2) *
          ∑' j : ℤ,
            (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
              ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                (whitneyY γ j) ^ (α + 1 + q / p)) := by
    nth_rw 1 [show N ^ q = (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) ^ q from rfl,
      eMixedUhNorm_rpow_eq_lintegral hp₀ hq₀ hf.1]
    calc (∫⁻ y : ℝ, (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y, u))) (ENNReal.ofReal p) volume) ^ q
          ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α))
        ≤ ∫⁻ y : ℝ,
            ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p) *
                (C_b ^ (q / p) * δ ^ (2 * q))) *
              (∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun y' ↦
                (∫⁻ vu : ℝ × ℝ,
                  ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y' vu.2 vu.1 j *
                    ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
                  ∂((volume.restrict (Set.Ioi 0)).prod volume)) ^ (q / p)) y) +
            ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
              ∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦
                ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
                  (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y
            ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) := lintegral_mono_ae hpt_y
      _ = ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p) *
              (C_b ^ (q / p) * δ ^ (2 * q))) *
            atomicCarlesonIntegral Φ ε k α δ γ p q F +
          ∫⁻ y : ℝ,
            ENNReal.ofReal ((2 : ℝ) ^ (q / p) * ((2 : ℝ) ^ (p - 1)) ^ (q / p)) *
              ∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦
                ENNReal.ofReal (((δ ^ 2 / 2) * whitneyY γ j) ^ (q / p)) *
                  (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p)) y
            ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) := by
          rw [lintegral_add_right' _ hmeas_lat_y.aemeasurable,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
      _ ≤ ENNReal.ofReal (C_sub * C_carl * δ ^ (2 * q)) * N ^ q +
            ENNReal.ofReal (C_lat / 2) *
              ∑' j : ℤ,
                (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
                  ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                    (whitneyY γ j) ^ (α + 1 + q / p)) := by
          refine add_le_add ?_ hint_lat_y
          refine (mul_le_mul_of_nonneg_left (hcarl_le hδ₀ hδ₁ hγ_min hf) bot_le).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; congr 1; dsimp [C_sub]; ring
  have hhalf_le : ENNReal.ofReal (1 / 2) * N ^ q ≤
      ENNReal.ofReal (C_lat / 2) *
        ∑' j : ℤ,
          (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
            ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
              (whitneyY γ j) ^ (α + 1 + q / p)) := by
    have h1 : N ^ q ≤ ENNReal.ofReal (1 / 2) * N ^ q +
        ENNReal.ofReal (C_lat / 2) *
          ∑' j : ℤ,
            (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
              ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                (whitneyY γ j) ^ (α + 1 + q / p)) :=
      houter_bound.trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hδ_small_cond) bot_le) _)
    have hsub : N ^ q - ENNReal.ofReal (1 / 2) * N ^ q ≤
        ENNReal.ofReal (C_lat / 2) *
          ∑' j : ℤ,
            (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
              ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                (whitneyY γ j) ^ (α + 1 + q / p)) :=
      tsub_le_iff_right.mpr (by rw [add_comm]; exact h1)
    have hsum : ENNReal.ofReal (1 / 2) * N ^ q + ENNReal.ofReal (1 / 2) * N ^ q = N ^ q := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hsplit : N ^ q - ENNReal.ofReal (1 / 2) * N ^ q = ENNReal.ofReal (1 / 2) * N ^ q := by
      nth_rw 1 [← hsum]
      exact ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNq_fin.ne)
    rwa [hsplit] at hsub
  calc N ^ q = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * N ^ q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (C_lat / 2) * ∑' j : ℤ,
          (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
            ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
              (whitneyY γ j) ^ (α + 1 + q / p))) := mul_le_mul_of_nonneg_left hhalf_le bot_le
    _ = ENNReal.ofReal C_lat * ∑' j : ℤ,
          (∑' l : ℤ, ENNReal.ofReal (‖F (whitneyLattice δ γ l j)‖ ^ p)) ^ (q / p) *
            ENNReal.ofReal ((weightOmega Φ ε (whitneyY γ j)) ^ k *
              (whitneyY γ j) ^ (α + 1 + q / p)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          show (2 : ℝ) * (C_lat / 2) = C_lat by ring]

/-- Real-valued form of **Theorem 4.6(b)** (`\label{thm:sampling}`, `eq:sampling2`):
for $\alpha > -1$, $1 < p, q < \infty$, $\Phi \in \mathscr{L} \cup \mathscr{U}$,
$\omega = \mathcal{T}_\Phi^{\vec\varepsilon}$, and $k \in \mathbb{R}$, there exists
$\delta_0 \in (0, 1)$ such that for all $0 < \delta < \delta_0$ and
$\gamma_{\min}(\delta) < \gamma < \gamma_{\max}(\delta)$,
$$\|F\|_{A^{p,q}_{\omega^k,\alpha}}^q \le C'_\delta \sum_{j \in \mathbb{Z}}
  \left(\sum_{l \in \mathbb{Z}} |F(z_{l,j})|^p\right)^{q/p}
  \omega^k(2^{\gamma j}) 2^{\gamma j (\alpha + 1 + q/p)}.$$ -/
theorem exists_delta_norm_mixedBergman_le_tsum_whitneyLattice {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ) {α p q : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (ε : Bool × Bool) (k : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ {δ γ : ℝ}, 0 < δ → δ < δ₀ → gammaMin δ < γ → γ < gammaMax δ →
      ∃ C' : ℝ, 0 < C' ∧
        ∀ {F : ℂ → ℂ}, MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F →
          (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F).toReal ^ q ≤
            C' * ∑' j : ℤ,
              (∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
                ((weightOmega Φ ε (whitneyY γ j)) ^ k *
                  (whitneyY γ j) ^ (α + 1 + q / p)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₀ : 0 < q := zero_lt_one.trans hq
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, hmain⟩ :=
    exists_delta_eMixedUhNorm_le_tsum_whitneyLattice hΦ hα hp hq ε k
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, fun {δ γ} hδ₀ hδ_lt hγ_min hγ_max ↦ ?_⟩
  have hδ₁ : δ < 1 := hδ_lt.trans hδ₀_lt1
  obtain ⟨C', hC', hle⟩ := hmain hδ₀ hδ_lt hγ_min hγ_max
  refine ⟨C', hC', fun {F} hf ↦ ?_⟩
  obtain ⟨_, _, hreal⟩ :=
    real_tsum_whitneyLattice_le hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
  obtain ⟨hsum_l, hsum_j, _⟩ := hreal hf
  have hterm_eq := ofReal_whitneyLattice_term_eq (Φ := Φ) ε k α p q δ γ hp₀ hq₀ F hsum_l
  have hterm_nn : ∀ j : ℤ, 0 ≤
      (∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
        ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p)) :=
    fun j ↦ mul_nonneg
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
      (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε _).le _)
        (Real.rpow_nonneg (whitneyY_pos γ j).le _))
  have hrhs_nn : 0 ≤ C' * ∑' j : ℤ,
      (∑' l : ℤ, ‖F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
        ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p)) :=
    mul_nonneg hC'.le (tsum_nonneg hterm_nn)
  have hne : eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F ≠ ⊤ := hf.2.eProdLpNorm_ne_top
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq₀.le,
    ENNReal.ofReal_toReal hne,
    ENNReal.ofReal_mul hC'.le,
    ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_j]
  simpa only [hterm_eq] using hle hf

end SamplingTheorem

end
end Papers.arxiv_2401_02507
