module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Eleutério, R. Vilela Mendes,
   "Brownian and fractional polymers with self-repulsion", arXiv:2408.11503 (v1),
   https://arxiv.org/abs/2408.11503v1, DOI: https://doi.org/10.1063/5.0234625. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11503.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Gibbs Factor Comparisons, Fourier Transform, and Excluded Ball Volumes (`arXiv:2408.11503v1`)

Formalizes the regularized Edwards delta kernel (Eq. `(1.5)`), the rectangular Edwards-to-step
limit (`Poly_repul_F.tex:369-388`), the unitary Fourier transform of the Gaussian Gibbs
perturbation (Eq. `(3.3)`), and the excluded spherical volume fractions `γ(ε)` and `γ(β)`
(`Poly_repul_F.tex:430-445`).

All results are proved strictly under standard Lean axioms.

## Main declarations

- `edwardsGaussianApprox`, `integral_edwardsGaussianApprox_eq_one` — Gaussian-regularized delta
  kernel (Eq. `(1.5)`) and unit integral normalization.
- `edwardsRectGibbsFactor`, `tendsto_one_sub_exp_neg_div_nhdsWithin_zero`,
  `integral_abs_edwardsRectGibbsFactor_sub_stepGibbsFactor`,
  `tendsto_integral_abs_edwardsRectGibbsFactor_sub_stepGibbsFactor` — rectangular Edwards factor,
  coupling limit `1 - e^{-g/ε} → 1`, and pointwise / `L^1` convergence to `stepGibbsFactor`.
- `integral_cexp_neg_I_inner_gaussianGibbsPerturbation` — unitary Fourier transform of the
  Gaussian Gibbs perturbation `-exp(-β^2 ‖x‖^2)` (Eq. `(3.3)`).
- `gibbsBallVolumeRatio`, `gibbsBallVolumeRatio_stepGibbsFactor`,
  `gibbsBallVolumeRatio_gaussianGibbsFactor_ge`,
  `tendsto_gibbsBallVolumeRatio_gaussianGibbsFactor` — excluded ball volume fractions
  `γ(ε) = 1 - (ε/R)^n` and `γ(β) ≃ 1 - Γ(n/2 + 1) / (R β)^n`.

## Source correspondence

- `Poly_repul_F.tex`: Section 2 Eq. `(1.5)` and Section 4
  Eqs. `(3.1a)`–`(3.3)` and volume comparison `γ`.
-/

namespace Papers.arxiv_2408_11503

open scoped InnerProductSpace Real
open MeasureTheory

public section

/-! ### Section 2 & 4: Regularized Edwards Kernel and Step vs. Edwards Limit -/

/-- Gaussian-regularized delta kernel `δ_ε(x) = (2 π ε)^{-n/2} exp(-‖x‖^2 / (2 ε))`
(Eq. `(1.5)`). -/
noncomputable def edwardsGaussianApprox (n : ℕ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * ε) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * ε))

theorem edwardsGaussianApprox_def (n : ℕ) (ε : ℝ) :
    edwardsGaussianApprox n ε = fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi * ε) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * ε)) := by
  rfl

@[simp]
theorem edwardsGaussianApprox_apply (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    edwardsGaussianApprox n ε x =
      (2 * Real.pi * ε) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * ε)) := by
  rfl

lemma edwardsGaussianApprox_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ edwardsGaussianApprox n ε x := by
  rw [edwardsGaussianApprox_apply]
  have hbase : 0 ≤ 2 * Real.pi * ε := by positivity
  exact mul_nonneg (Real.rpow_nonneg hbase _) (Real.exp_nonneg _)

lemma integrable_rexp_neg_mul_sq_norm {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  have hc : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 +
        (0 : ℂ) * ↑⟪(0 : EuclideanSpace ℝ ι), x⟫_ℝ)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using hb) 0 0
  refine hc.re.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [zero_mul, add_zero, RCLike.re_to_complex]
  have harg : -(b : ℂ) * (‖x‖ : ℂ) ^ 2 = (((-b * ‖x‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

lemma integrable_edwardsGaussianApprox (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (edwardsGaussianApprox n ε) := by
  have hb : (0 : ℝ) < 1 / (2 * ε) := by positivity
  have hbase : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(1 / (2 * ε)) * ‖x‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm hb
  refine (hbase.const_mul ((2 * Real.pi * ε) ^ (-(n : ℝ) / 2))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [edwardsGaussianApprox_apply]
  ring_nf

/-- The Gaussian-approximated delta kernel integrates to `1` for every `ε > 0`
(`Poly_repul_F.tex`, Eq. `(1.5)`). -/
theorem integral_edwardsGaussianApprox_eq_one (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin n), edwardsGaussianApprox n ε x = 1 := by
  have hint_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ edwardsGaussianApprox n ε x) =
      fun x ↦ (2 * Real.pi * ε) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (2 * ε)) * ‖x‖ ^ 2) := by
    ext x
    rw [edwardsGaussianApprox_apply]
    ring_nf
  rw [hint_eq, MeasureTheory.integral_const_mul]
  have hb : (0 : ℝ) < 1 / (2 * ε) := by positivity
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
  have hpi : Real.pi / (1 / (2 * ε)) = 2 * Real.pi * ε := by field_simp
  rw [hpi, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * ε)]
  have hexp : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- Rectangular Edwards Gibbs factor with coupling `g` and cutoff `ε`
(`Poly_repul_F.tex:369-388`). -/
noncomputable def edwardsRectGibbsFactor (g ε : ℝ) {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ε ^ 2 < ‖x‖ ^ 2 then 1 else Real.exp (-g / ε)

theorem edwardsRectGibbsFactor_def (g ε : ℝ) {n : ℕ} :
    edwardsRectGibbsFactor (n := n) g ε = fun x : EuclideanSpace ℝ (Fin n) ↦
      if ε ^ 2 < ‖x‖ ^ 2 then 1 else Real.exp (-g / ε) := by
  rfl

@[simp]
theorem edwardsRectGibbsFactor_apply (g ε : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    edwardsRectGibbsFactor g ε x = if ε ^ 2 < ‖x‖ ^ 2 then 1 else Real.exp (-g / ε) := by
  rfl

lemma edwardsRectGibbsFactor_nonneg (g ε : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ edwardsRectGibbsFactor g ε x := by
  rw [edwardsRectGibbsFactor_apply]
  split_ifs
  · norm_num
  · exact Real.exp_nonneg _

lemma edwardsRectGibbsFactor_le_one {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 < ε) {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    edwardsRectGibbsFactor g ε x ≤ 1 := by
  rw [edwardsRectGibbsFactor_apply]
  split_ifs
  · exact le_rfl
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) hε.le

/-- Algebraic proportionality between the Edwards and step Gibbs perturbations:
`1 - edwardsRectGibbsFactor g ε x = (1 - exp(-g/ε)) * (1 - stepGibbsFactor ε x)`
(`Poly_repul_F.tex:373-385`). -/
theorem one_sub_edwardsRectGibbsFactor (g ε : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    1 - edwardsRectGibbsFactor g ε x =
      (1 - Real.exp (-g / ε)) * (1 - stepGibbsFactor ε x) := by
  rw [edwardsRectGibbsFactor_apply, stepGibbsFactor_def]
  split_ifs <;> ring

lemma edwardsRectGibbsFactor_sub_stepGibbsFactor (g ε : ℝ) {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    edwardsRectGibbsFactor g ε x - stepGibbsFactor ε x =
      if ε ^ 2 < ‖x‖ ^ 2 then 0 else Real.exp (-g / ε) := by
  rw [edwardsRectGibbsFactor_apply, stepGibbsFactor_def]
  split_ifs <;> ring

/-- As `ε → 0⁺`, `1 - exp(-g / ε) → 1` for every `g > 0`, so the coupling `g` becomes irrelevant
in the rectangular Edwards limit (`Poly_repul_F.tex:376-377, 386-388`). -/
theorem tendsto_one_sub_exp_neg_div_nhdsWithin_zero {g : ℝ} (hg : 0 < g) :
    Filter.Tendsto (fun ε : ℝ ↦ 1 - Real.exp (-g / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hinv : Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hneg : Filter.Tendsto (fun ε : ℝ ↦ g * ε⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    hinv.const_mul_atTop hg
  have hmul : Filter.Tendsto (fun ε : ℝ ↦ -g / ε)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    have hcomp : Filter.Tendsto (fun ε : ℝ ↦ -(g * ε⁻¹))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hneg
    refine hcomp.congr (fun ε ↦ ?_)
    ring
  have hexp : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (-g / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

/-- For any `0 ≤ ε < ‖x‖`, the rectangular Edwards factor coincides identically with
`stepGibbsFactor ε x`. -/
theorem edwardsRectGibbsFactor_eq_stepGibbsFactor_of_lt_norm {g ε : ℝ} {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hx : ε < ‖x‖) :
    edwardsRectGibbsFactor g ε x = stepGibbsFactor ε x := by
  have hsq : ε ^ 2 < ‖x‖ ^ 2 := by nlinarith
  rw [edwardsRectGibbsFactor_apply, stepGibbsFactor_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hsq h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hsq h)]

/-- Pointwise convergence of `edwardsRectGibbsFactor g ε x` to `1` away from the origin as
`ε → 0⁺`. -/
theorem tendsto_edwardsRectGibbsFactor_nhdsWithin_zero_of_ne_zero (g : ℝ) {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Filter.Tendsto (fun ε : ℝ ↦ edwardsRectGibbsFactor g ε x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      edwardsRectGibbsFactor g ε x = 1 := by
    filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hnorm)] with ε hε0 hεx
    have hε0' : 0 < ε := Set.mem_Ioi.mp hε0
    have hεx' : ε < ‖x‖ := Set.mem_Iio.mp hεx
    have hsq : ε ^ 2 < ‖x‖ ^ 2 := by nlinarith
    rw [edwardsRectGibbsFactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hsq h)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with ε hε
  exact hε.symm

/-- Pointwise convergence of `edwardsRectGibbsFactor g ε 0` to `0` at the origin when `g > 0` as
`ε → 0⁺`. -/
theorem tendsto_edwardsRectGibbsFactor_zero_nhdsWithin_zero {g : ℝ} (hg : 0 < g) {n : ℕ} :
    Filter.Tendsto (fun ε : ℝ ↦ edwardsRectGibbsFactor g ε (0 : EuclideanSpace ℝ (Fin n)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (-g / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsub := tendsto_one_sub_exp_neg_div_nhdsWithin_zero hg
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  refine hexp.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h] with ε _
  rw [edwardsRectGibbsFactor_apply, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (sq_nonneg ε))]

/-- Exact `L^1` difference between `edwardsRectGibbsFactor g ε` and `stepGibbsFactor ε` on a
ball `B(0, R)` for `0 < ε ≤ R` (`0 < n`). -/
theorem integral_abs_edwardsRectGibbsFactor_sub_stepGibbsFactor (g : ℝ) {n : ℕ} (hn : 0 < n)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      |edwardsRectGibbsFactor g ε x - stepGibbsFactor ε x| =
      Real.exp (-g / ε) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)).toReal := by
  have hint_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      |edwardsRectGibbsFactor g ε x - stepGibbsFactor ε x|) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε).indicator
        (fun _ ↦ Real.exp (-g / ε)) := by
    ext x
    rw [edwardsRectGibbsFactor_sub_stepGibbsFactor]
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε
    · rw [Set.indicator_of_mem hx]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hsq : ¬ (ε ^ 2 < ‖x‖ ^ 2) := not_lt.mpr (by nlinarith [norm_nonneg x])
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsq), abs_of_pos (Real.exp_pos _)]
    · rw [Set.indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hsq : ε ^ 2 < ‖x‖ ^ 2 := by nlinarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsq h), abs_zero]
  rw [hint_eq, MeasureTheory.setIntegral_indicator measurableSet_closedBall,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le),
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx.trans_le hεR)⟩
  have hsub2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε :=
    Set.inter_subset_left
  have hvol_eq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) := by
    rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball]
  have hle1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    measure_mono hsub1
  have hle2 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) :=
    (measure_mono hsub2).trans_eq hvol_eq
  have heq_set : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) := by
    rw [Set.inter_comm]
    exact le_antisymm hle2 hle1
  rw [measureReal_def, heq_set]

/-- `L^1(B(0, R))` convergence of `edwardsRectGibbsFactor g ε` to `stepGibbsFactor ε` as
`ε → 0⁺` for `0 < g` and `0 < R` (`0 < n`). -/
theorem tendsto_integral_abs_edwardsRectGibbsFactor_sub_stepGibbsFactor {g : ℝ} (hg : 0 < g)
    {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        |edwardsRectGibbsFactor g ε x - stepGibbsFactor ε x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hexp : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (-g / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_sub_exp_neg_div_nhdsWithin_zero hg)
  have hvol : Filter.Tendsto
      (fun ε : ℝ ↦ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hpow : Filter.Tendsto
        (fun ε : ℝ ↦ ε ^ n *
          (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ n)) :=
        (continuous_pow n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [zero_pow hn.ne'] at h0
      simpa using h0.mul_const (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))
    refine hpow.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h] with ε hε
    rw [EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Set.mem_Ioi.mp hε).le, Fintype.card_fin]
    have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hprod : Filter.Tendsto
      (fun ε : ℝ ↦ Real.exp (-g / ε) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε)).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hexp.mul hvol
  refine hprod.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h,
    Ioo_mem_nhdsGT hR] with ε hε0 hεR
  exact (integral_abs_edwardsRectGibbsFactor_sub_stepGibbsFactor g hn hε0 hεR.2.le).symm

/-! ### Section 4: Gaussian Gibbs Factor Fourier Transform (Eq. (3.3)) -/

/-- Unitary Fourier transform of the Gaussian Gibbs factor perturbation
`gaussianGibbsFactor β x - 1` (`Poly_repul_F.tex:420-425`, Eq. `(3.3)`). -/
theorem integral_cexp_neg_I_inner_gaussianGibbsPerturbation {n : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) :
    (2 * Real.pi : ℂ) ^ (-(n : ℂ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * ↑⟪q, x⟫_ℝ) *
          ((gaussianGibbsFactor β x - 1 : ℝ) : ℂ) =
      -((2 * (β : ℂ) ^ 2) ^ (-(n : ℂ) / 2) *
        Complex.exp (-(‖q‖ : ℂ) ^ 2 / (4 * (β : ℂ) ^ 2))) := by
  have hint_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-Complex.I * ↑⟪q, x⟫_ℝ) * ((gaussianGibbsFactor β x - 1 : ℝ) : ℂ)) =
      fun x ↦ -Complex.exp (-(β : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 + (-Complex.I) * ↑⟪q, x⟫_ℝ) := by
    ext x
    rw [gaussianGibbsFactor_def]
    have hsub : (1 - Real.exp (-β ^ 2 * ‖x‖ ^ 2) : ℝ) - 1 = -Real.exp (-β ^ 2 * ‖x‖ ^ 2) := by
      ring
    rw [hsub, Complex.ofReal_neg, mul_neg, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hint_eq, MeasureTheory.integral_neg]
  have hb_re : (0 : ℝ) < ((β : ℂ) ^ 2).re := by
    have hre : ((β : ℂ) ^ 2).re = β ^ 2 := by
      have : ((β : ℂ) ^ 2) = (((β ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    exact sq_pos_of_ne_zero hβ
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb_re (-Complex.I) q,
    Fintype.card_fin]
  have hI : (-Complex.I) ^ 2 * (‖q‖ : ℂ) ^ 2 / (4 * (β : ℂ) ^ 2) =
      -(‖q‖ : ℂ) ^ 2 / (4 * (β : ℂ) ^ 2) := by
    rw [neg_sq, Complex.I_sq]
    ring
  rw [hI]
  have hpref : (2 * Real.pi : ℂ) ^ (-(n : ℂ) / 2) *
      (Real.pi / (β : ℂ) ^ 2) ^ ((n : ℂ) / 2) =
      (2 * (β : ℂ) ^ 2) ^ (-(n : ℂ) / 2) := by
    have h1 : (2 * Real.pi : ℂ) ^ (-(n : ℂ) / 2) =
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have h2 : (Real.pi / (β : ℂ) ^ 2) ^ ((n : ℂ) / 2) =
        (((Real.pi / β ^ 2) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      have hcast : (Real.pi / (β : ℂ) ^ 2) = ((Real.pi / β ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have h3 : (2 * (β : ℂ) ^ 2) ^ (-(n : ℂ) / 2) =
        (((2 * β ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
      have hcast : (2 * (β : ℂ) ^ 2) = ((2 * β ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    rw [h1, h2, h3, ← Complex.ofReal_mul]
    congr 1
    have hβ2 : (0 : ℝ) < β ^ 2 := sq_pos_of_ne_zero hβ
    have hexp_neg : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
    rw [hexp_neg, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc
    (2 * Real.pi : ℂ) ^ (-(n : ℂ) / 2) *
        -((Real.pi / (β : ℂ) ^ 2) ^ ((n : ℂ) / 2) *
          Complex.exp (-(‖q‖ : ℂ) ^ 2 / (4 * (β : ℂ) ^ 2)))
      = -((2 * Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (Real.pi / (β : ℂ) ^ 2) ^ ((n : ℂ) / 2) *
          Complex.exp (-(‖q‖ : ℂ) ^ 2 / (4 * (β : ℂ) ^ 2))) := by ring
    _ = -((2 * (β : ℂ) ^ 2) ^ (-(n : ℂ) / 2) *
          Complex.exp (-(‖q‖ : ℂ) ^ 2 / (4 * (β : ℂ) ^ 2))) := by rw [hpref]

/-! ### Section 4: Excluded Ball Volume Fraction `γ` -/

/-- Fraction `γ` of the Euclidean ball `B(0, R)` retained by a Gibbs factor `w`
(`Poly_repul_F.tex:430-433`). -/
noncomputable def gibbsBallVolumeRatio {n : ℕ} (R : ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, w x) /
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal

theorem gibbsBallVolumeRatio_def {n : ℕ} (R : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    gibbsBallVolumeRatio R w =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, w x) /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  rfl

private lemma volume_ball_pos {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, Fintype.card_fin]
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity)]
  positivity

/-- Exact excluded ball volume fraction `γ(ε) = 1 - (ε / R)^n` for `stepGibbsFactor`
(`Poly_repul_F.tex:435-437`). -/
theorem gibbsBallVolumeRatio_stepGibbsFactor {n : ℕ} (hn : 0 < n) {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    gibbsBallVolumeRatio R (stepGibbsFactor (n := n) ε) = 1 - (ε / R) ^ n := by
  rw [gibbsBallVolumeRatio_def]
  have hR : 0 < R := hε.trans_le hεR
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsub_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ stepGibbsFactor ε x) =
      fun x ↦ (1 : ℝ) -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    rw [stepGibbsFactor_def]
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε
    · rw [Set.indicator_of_mem hx, sub_self]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hsq : ¬ (ε ^ 2 < ‖x‖ ^ 2) := not_lt.mpr (by nlinarith [norm_nonneg x])
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsq)]
    · rw [Set.indicator_of_notMem hx, sub_zero]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hsq : ε ^ 2 < ‖x‖ ^ 2 := by nlinarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsq h)]
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) (Metric.ball 0 R) :=
    integrableOn_const hfin.ne
  have hint2 : IntegrableOn
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun _ ↦ (1 : ℝ)))
      (Metric.ball 0 R) :=
    hint1.indicator measurableSet_closedBall
  rw [hsub_eq, MeasureTheory.integral_sub hint1 hint2,
    MeasureTheory.setIntegral_indicator measurableSet_closedBall,
    MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx.trans_le hεR),
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.le)⟩
  have hsub2 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε :=
    Set.inter_subset_right
  have hvol_eq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) := by
    rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball]
  have hmeas_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) :=
    le_antisymm ((measure_mono hsub2).trans_eq hvol_eq) (measure_mono hsub1)
  simp only [measureReal_def, hmeas_eq]
  have hV_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal :=
    volume_ball_pos hn hR
  rw [sub_div, div_self hV_pos.ne', EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le,
    ENNReal.toReal_ofReal hR.le, Fintype.card_fin]
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hconst_pos : 0 < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
  rw [ENNReal.toReal_ofReal hconst_pos.le, mul_div_mul_right _ _ hconst_pos.ne', div_pow]

private lemma one_sub_gibbsBallVolumeRatio_gaussianGibbsFactor {n : ℕ} (hn : 0 < n)
    (β : ℝ) {R : ℝ} (hR : 0 < R) :
    1 - gibbsBallVolumeRatio R (gaussianGibbsFactor (n := n) β) =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (-β ^ 2 * ‖x‖ ^ 2)) /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  rw [gibbsBallVolumeRatio_def]
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) (Metric.ball 0 R) :=
    integrableOn_const hfin.ne
  have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-β ^ 2 * ‖x‖ ^ 2))
      (Metric.ball 0 R) :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-β ^ 2 * ‖x‖ ^ 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ gaussianGibbsFactor β x) =
      fun x ↦ 1 - Real.exp (-β ^ 2 * ‖x‖ ^ 2) := by
    ext x; rw [gaussianGibbsFactor_def]
  rw [hfun, MeasureTheory.integral_sub hint1 hint2, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one]
  simp only [measureReal_def]
  have hV_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal :=
    volume_ball_pos hn hR
  rw [sub_div, div_self hV_pos.ne']
  ring

private lemma integral_rexp_neg_sq_mul_norm_sq {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-β ^ 2 * ‖x‖ ^ 2) =
      Real.sqrt Real.pi ^ n / β ^ n := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (sq_pos_of_pos hβ), finrank_euclideanSpace_fin]
  rw [Real.div_rpow Real.pi_nonneg (sq_nonneg β)]
  have hnum : Real.pi ^ ((n : ℝ) / 2) = Real.sqrt Real.pi ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  have hden : (β ^ 2) ^ ((n : ℝ) / 2) = β ^ n := by
    rw [← Real.rpow_natCast β 2, ← Real.rpow_mul hβ.le, ← Real.rpow_natCast β n]
    congr 1
    ring
  rw [hnum, hden]

/-- Exact lower bound on the Gaussian excluded ball volume fraction:
`1 - Γ(n/2 + 1) / (R β)^n ≤ γ_R(β)` for all `0 < β`, `0 < R`, `0 < n`
(`Poly_repul_F.tex:440-442`). -/
theorem gibbsBallVolumeRatio_gaussianGibbsFactor_ge {n : ℕ} (hn : 0 < n) {β R : ℝ}
    (hβ : 0 < β) (hR : 0 < R) :
    1 - Real.Gamma ((n : ℝ) / 2 + 1) / (R * β) ^ n ≤
      gibbsBallVolumeRatio R (gaussianGibbsFactor (n := n) β) := by
  rw [← sub_le_sub_iff_left (1 : ℝ)]
  have h1 : 1 - (1 - Real.Gamma ((n : ℝ) / 2 + 1) / (R * β) ^ n) =
      Real.Gamma ((n : ℝ) / 2 + 1) / (R * β) ^ n := by ring
  rw [h1, one_sub_gibbsBallVolumeRatio_gaussianGibbsFactor hn β hR]
  have hV_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal :=
    volume_ball_pos hn hR
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-β ^ 2 * ‖x‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm (sq_pos_of_pos hβ)
  have hle : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (-β ^ 2 * ‖x‖ ^ 2) ≤
      ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-β ^ 2 * ‖x‖ ^ 2) :=
    MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦
      Real.exp_nonneg _)
  have hdiv := div_le_div_of_nonneg_right hle hV_pos.le
  refine hdiv.trans_eq ?_
  rw [integral_rexp_neg_sq_mul_norm_sq hβ]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, Fintype.card_fin]
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity), mul_pow]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- Asymptotic equivalence `γ_R(β) ≃ 1 - Γ(n/2 + 1) / (R β)^n` as `R → ∞`
(`Poly_repul_F.tex:441-442`). -/
theorem tendsto_gibbsBallVolumeRatio_gaussianGibbsFactor {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hβ : 0 < β) :
    Filter.Tendsto
      (fun R : ℝ ↦
        (R * β) ^ n * (1 - gibbsBallVolumeRatio R (gaussianGibbsFactor (n := n) β)))
      Filter.atTop (nhds (Real.Gamma ((n : ℝ) / 2 + 1))) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-β ^ 2 * ‖x‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm (sq_pos_of_pos hβ)
  have htend_int : Filter.Tendsto
      (fun R : ℝ ↦
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (-β ^ 2 * ‖x‖ ^ 2))
      Filter.atTop
      (nhds (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-β ^ 2 * ‖x‖ ^ 2))) := by
    have hrewrite : (fun R : ℝ ↦
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (-β ^ 2 * ‖x‖ ^ 2)) =
        fun R : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
            (fun y ↦ Real.exp (-β ^ 2 * ‖y‖ ^ 2)) x := by
      ext R
      rw [MeasureTheory.integral_indicator measurableSet_ball]
    rw [hrewrite]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ Real.exp (-β ^ 2 * ‖x‖ ^ 2)) ?_ ?_ hint ?_
    · refine Filter.Eventually.of_forall fun R ↦ ?_
      exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_ball
    · refine Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _)]
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact Real.exp_nonneg _
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop ‖x‖] with R hR
      rw [Set.indicator_of_mem (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hR))]
  have hscale : Filter.Tendsto
      (fun R : ℝ ↦ (Real.Gamma ((n : ℝ) / 2 + 1) * β ^ n / Real.sqrt Real.pi ^ n) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Real.exp (-β ^ 2 * ‖x‖ ^ 2))
      Filter.atTop (nhds (Real.Gamma ((n : ℝ) / 2 + 1))) := by
    have hlim : (Real.Gamma ((n : ℝ) / 2 + 1) * β ^ n / Real.sqrt Real.pi ^ n) *
        (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-β ^ 2 * ‖x‖ ^ 2)) =
        Real.Gamma ((n : ℝ) / 2 + 1) := by
      rw [integral_rexp_neg_sq_mul_norm_sq hβ]
      have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp
    have hconst := htend_int.const_mul
      (Real.Gamma ((n : ℝ) / 2 + 1) * β ^ n / Real.sqrt Real.pi ^ n)
    simpa only [hlim] using hconst
  refine hscale.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  rw [one_sub_gibbsBallVolumeRatio_gaussianGibbsFactor hn β hR]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, Fintype.card_fin]
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity), mul_pow]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

end

end Papers.arxiv_2408_11503
