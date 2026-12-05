module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_02507.BergmanSpaces

import PaperLib.Analysis.Interpolation.MixedLp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Papers.arxiv_2401_02507.HilbertOperator
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Cauchy Disk-Average Estimates, Minkowski's Integral Inequality, and Erratum Counterexample

Supporting estimates and erratum counterexample for Section 4.2 (`\label{thm:derivcharact}`,
`ll. 555–587`) of Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the
Bergman projection on some weighted mixed norm Lebesgue spaces of the upper-half space*
(`arXiv:2401.02507v1`, `main.tex`).

## Main declarations

* `not_memMixedBergman_const_one`, `exists_counterexample_derivcharact_constant`:
  counterexample $f(z) = 1$ showing that $x + iy \mapsto y f'(x + iy) \in L^{p,q}_{\omega^k,\alpha}$
  does not imply $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ without a decay/normalization
  hypothesis at infinity.
* `norm_le_disk_average_box`, `norm_im_mul_deriv_le_integral_box`:
  interior Cauchy and disk-average derivative bounds on $\mathbb{C}_+$ (`l. 567`).
* `eLpNorm_integral_le_integral_eLpNorm`:
  Minkowski's integral inequality in $L^p(\mathbb{R})$ for nonnegative jointly measurable kernels.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 4.2 (`ll. 555–587`): `\label{thm:derivcharact}` (counterexample and Cauchy estimates).

## Formalization Notes

In `main.tex` (`arXiv:2401.02507v1`, Theorem `thm:derivcharact`,
`ll. 557–563`), the equivalence between $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and
$x + iy \mapsto y f'(x + iy) \in L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ is stated for an
arbitrary holomorphic function $f$ on $\mathbb{C}_+$ without a decay or normalization condition
at infinity. Taking the constant function $f(z) = 1$ (`exists_counterexample_derivcharact_constant`)
gives $y f'(x + iy) = 0 \in L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ while
$1 \notin A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ because $\|1\|_{L^p(\mathbb{R})} = \infty$ for
all $1 < p < \infty$.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Constant-Function Erratum Counterexample (`thm:derivcharact`) -/

section Counterexample

private lemma uhpVerticalMeasure_pos {Φ : ℝ → ℝ} (hΦ : IsGrowthFunction Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    0 < uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α (Set.Ioc 1 2) := by
  rw [uhpVerticalMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun _ hy ↦ zero_lt_one.trans (Set.mem_Ioc.mp hy).1]
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
  change ∫⁻ y in Set.Ioc 1 2, lineWeightDensity Φ ε k α y = 0 at h0
  have haemeas : AEMeasurable (lineWeightDensity Φ ε k α) (volume.restrict (Set.Ioc 1 2)) :=
    (aemeasurable_lineWeightDensity hΦ ε k α).mono_measure
      (Measure.restrict_mono (fun _ hy ↦ zero_lt_one.trans (Set.mem_Ioc.mp hy).1) le_rfl)
  rw [lintegral_eq_zero_iff' haemeas] at h0
  have hae0 : ∀ᵐ y ∂volume, y ∈ Set.Ioc (1 : ℝ) 2 → lineWeightDensity Φ ε k α y = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp h0
  have hnull : volume (Set.Ioc (1 : ℝ) 2) = 0 := by
    rw [show Set.Ioc (1 : ℝ) 2 = {y : ℝ | ¬ y ∉ Set.Ioc (1 : ℝ) 2} from by ext; simp, ← ae_iff]
    filter_upwards [hae0] with y hy hy_mem
    exact lineWeightDensity_ne_zero Φ ε k α (zero_lt_one.trans hy_mem.1) (hy hy_mem)
  rw [Real.volume_Ioc] at hnull; norm_num at hnull

/-- The constant function $f(z) = 1$ never lies in $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
for $1 < p, q < \infty$. -/
theorem not_memMixedBergman_const_one {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    (ε : Bool × Bool) (k α : ℝ) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ¬ MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro hf
  have hfin := (MeasureTheory.memProdLp_iff.mp hf.2).2
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne'
  have hμ0 : uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α ≠ 0 := by
    intro h0; have hpos := uhpVerticalMeasure_pos hΦ.isGrowthFunction ε k α
    rw [h0] at hpos; simp at hpos
  have hslice : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) (ENNReal.ofReal p) volume = ∞ := by
    rw [eLpNorm_const (1 : ℂ) hp0 (NeZero.ne volume), eNorm_one, one_mul, Real.volume_univ,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 ENNReal.ofReal_ne_top))]
  rw [MeasureTheory.eProdLpNorm_def] at hfin; simp_rw [hslice] at hfin
  rw [eLpNorm_const (∞ : ℝ≥0∞) hq0 hμ0, eNorm_eq_self, ENNReal.top_mul] at hfin
  · exact lt_irrefl ∞ hfin
  · intro huniv
    have hpos := uhpVerticalMeasure_pos hΦ.isGrowthFunction ε k α
    have hpos_exp : 0 < 1 / (ENNReal.ofReal q).toReal :=
      one_div_pos.mpr (ENNReal.toReal_pos hq0 ENNReal.ofReal_ne_top)
    have h0 := ((ENNReal.rpow_eq_zero_iff.mp huniv).resolve_right
      fun ⟨_, hneg⟩ ↦ not_lt_of_gt hpos_exp hneg).1
    rw [Measure.measure_univ_eq_zero.mp h0] at hpos; simp at hpos

/-- Source erratum counterexample (`thm:derivcharact`, `ll. 557–563`): for every
$1 < p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon}$,
and $k \in \mathbb{R}$, the constant function $f(z) = 1$ is holomorphic on $\mathbb{C}_+$ and
satisfies $y f'(x + iy) = 0 \in L^{p,q}_{\omega^k,\alpha}$, yet
$f \notin A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
theorem exists_counterexample_derivcharact_constant {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    (ε : Bool × Bool) (k α : ℝ) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
      MeasureTheory.MemProdLp
        (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv f (uhpCoord yx)))
        (ENNReal.ofReal q) (ENNReal.ofReal p)
        (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) volume ∧
      ¬ MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f := by
  refine ⟨fun _ : ℂ ↦ (1 : ℂ), differentiableOn_const (1 : ℂ), ?_,
    not_memMixedBergman_const_one hΦ ε k α hp hq⟩
  rw [show (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv (fun _ : ℂ ↦ (1 : ℂ)) (uhpCoord yx))) = 0
    from by ext; simp]
  exact MeasureTheory.MemProdLp.zero

end Counterexample

/-! ### 2. Cauchy Disk-Average Estimates and Minkowski's Integral Inequality -/

section DiskAverageAndMinkowski

theorem continuous_uhpCoord : Continuous uhpCoord :=
  (Complex.continuous_ofReal.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)

theorem continuous_uhpCoord_slice (y : ℝ) : Continuous (fun x : ℝ ↦ uhpCoord (y, x)) :=
  continuous_uhpCoord.comp (continuous_const.prodMk continuous_id)

theorem continuous_uhpCoord_vert (x : ℝ) : Continuous (fun y : ℝ ↦ uhpCoord (y, x)) :=
  continuous_uhpCoord.comp (continuous_id.prodMk continuous_const)

theorem aestronglyMeasurable_uhpCoord_slice {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {y : ℝ} (hy : 0 < y) :
    AEStronglyMeasurable (fun x : ℝ ↦ f (uhpCoord (y, x))) volume :=
  (hf.continuousOn.comp_continuous (continuous_uhpCoord_slice y)
    fun x ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (y, x)) hy).aestronglyMeasurable

theorem aestronglyMeasurable_im_mul_deriv_slice {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {y : ℝ} (hy : 0 < y) :
    AEStronglyMeasurable (fun x : ℝ ↦ ((y : ℂ) * deriv f (uhpCoord (y, x)))) volume :=
  (continuous_const.mul ((hf.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn
    |>.comp_continuous (continuous_uhpCoord_slice y)
    fun x ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (y, x)) hy)).aestronglyMeasurable

theorem uhpCoord_im_re (z : ℂ) : uhpCoord (z.im, z.re) = z := by
  rw [uhpCoord_def, Complex.re_add_im]

theorem setLIntegral_ofReal_nonneg {S : Set ℝ} (hS : MeasurableSet S)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g S) (hg0 : ∀ x ∈ S, 0 ≤ g x) :
    (∫⁻ x in S, ENNReal.ofReal (g x)) = ENNReal.ofReal (∫ x in S, g x) :=
  (ofReal_integral_eq_lintegral_ofReal hg_int
    ((ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall hg0))).symm

theorem setLIntegral_enorm_le_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {p : ℝ} (hp : 1 ≤ p) {g : ℝ → E} (hg : AEStronglyMeasurable g μ) :
    (∫⁻ x in S, ‖g x‖ₑ ∂μ) ≤ eLpNorm g (ENNReal.ofReal p) μ * (μ S) ^ (1 - 1 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hg, div_one, sub_self,
      ENNReal.rpow_zero, mul_one]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let q' : ℝ≥0∞ := q.conjExponent
  have hqq' := ENNReal.HolderConjugate.conjExponent (ENNReal.one_lt_ofReal.mpr hp1).le
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hq_conj : q.toReal.HolderConjugate q'.toReal := hqq'.toReal (by rwa [hq_real])
  have hexp : 1 / q'.toReal = 1 - 1 / p := by
    have hsum := hq_conj.inv_add_inv_eq_one
    rw [hq_real] at hsum; simp only [one_div] at *; linarith
  have hLp : (∫⁻ x in S, ‖g x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) ≤ eLpNorm g q μ := by
    rw [eLpNorm_eq_eLpNorm' hqq'.ne_zero ENNReal.ofReal_ne_top, eLpNorm'_eq_lintegral_eNorm]
    · exact ENNReal.rpow_le_rpow
        (lintegral_mono' (μ := μ.restrict S) (ν := μ) Measure.restrict_le_self le_rfl)
        (by positivity)
    · exact hg
  have hLq : (∫⁻ _ in S, ‖(1 : ℝ)‖ₑ ^ q'.toReal ∂μ) ^ (1 / q'.toReal) = (μ S) ^ (1 - 1 / p) := by
    simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul,
      hexp]
  rw [setLIntegral_congr_fun (μ := μ) hS (g := fun x ↦ ‖g x‖ₑ * ‖(1 : ℝ)‖ₑ) fun _ _ ↦ by simp]
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hq_conj hg.restrict.eNorm
    (aemeasurable_const (b := ‖(1 : ℝ)‖ₑ))).trans (mul_le_mul' hLp hLq.le)

private lemma lintegral_enorm_rpow_eq {μ : Measure ℝ} {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g μ) (hg0 : ∀ x, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x) ^ p ∂μ) = (eLpNorm g (ENNReal.ofReal p) μ) ^ p := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  · exact lintegral_congr (μ := μ) fun x ↦ congr_arg (· ^ p) (Real.eNorm_of_nonneg (hg0 x)).symm
  · exact hg

theorem measurable_eLpNorm_real_right {F : ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (hF0 : ∀ v x, 0 ≤ F v x) {p : ℝ} (hp : 0 < p) :
    Measurable (fun v : ℝ ↦ eLpNorm (fun x : ℝ ↦ F v x) (ENNReal.ofReal p) volume) := by
  have heq : (fun v : ℝ ↦ eLpNorm (fun x : ℝ ↦ F v x) (ENNReal.ofReal p) volume) =
      fun v : ℝ ↦ (∫⁻ x : ℝ, ENNReal.ofReal (F v x) ^ p) ^ (1 / p) := by
    ext v
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
    · exact congr_arg (· ^ (1 / p)) (lintegral_congr fun x ↦ by rw [Real.eNorm_of_nonneg (hF0 v x)])
    · exact hF.of_uncurry_left.aestronglyMeasurable
  rw [heq]
  exact (((ENNReal.measurable_ofReal.comp hF).pow_const p).lintegral_prod_right).pow_const _

theorem aemeasurable_slice_eLpNorm_of_continuousOn {g : ℝ → ℝ → ℂ} {p : ℝ} (hp0 : 0 < p)
    {μ : Measure ℝ} (hμ0 : μ (Set.Ioi (0 : ℝ))ᶜ = 0)
    (hg : ContinuousOn (Function.uncurry g) {yx : ℝ × ℝ | 0 < yx.1}) :
    AEMeasurable (fun y : ℝ ↦ eLpNorm (g y) (ENNReal.ofReal p) volume) μ := by
  let U : Set (ℝ × ℝ) := {yx | 0 < yx.1}
  let F : ℝ → ℝ → ℝ := fun y x ↦ if 0 < y then ‖g y x‖ else 0
  have hcont : ContinuousOn (Function.uncurry F) U :=
    hg.norm.congr fun yx hyx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hyx h
  have hF_meas : Measurable (Function.uncurry F) := by
    rw [show Function.uncurry F = U.piecewise (Function.uncurry F) 0 from by
      ext ⟨y, x⟩; by_cases hy : (0 : ℝ) < y <;> simp [Function.uncurry, F, U, hy]]
    exact hcont.measurable_piecewise continuous_zero.continuousOn
      (isOpen_lt continuous_const continuous_fst).measurableSet
  refine (measurable_eLpNorm_real_right hF_meas (fun y x ↦ by
    dsimp [F]; split_ifs <;> positivity) hp0).aemeasurable.congr ?_
  filter_upwards [ae_iff.mpr hμ0] with y hy_mem
  have hy : 0 < y := hy_mem
  have haes : AEStronglyMeasurable (g y) volume :=
    (hg.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ hy).aestronglyMeasurable
  rw [show (fun x : ℝ ↦ F y x) = fun x : ℝ ↦ ‖g y x‖ from
    funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h, eLpNorm_norm (hf := haes)]

theorem integrableOn_norm_uhpCoord_box {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {a b c d : ℝ} (ha : 0 < a) :
    IntegrableOn (fun yx : ℝ × ℝ ↦ ‖f (uhpCoord yx)‖)
      (Set.Ioo a b ×ˢ Set.Ioo c d) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact ((hf.continuousOn.comp continuous_uhpCoord.continuousOn fun _ hyx ↦
    uhpCoord_mem_upperHalfPlaneSet (by linarith [hyx.1.1])).norm.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

theorem eLpNorm_comp_measurableEquiv {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (e : ℝ ≃ᵐ ℝ) (g : ℝ → ε) (p : ℝ≥0∞) (μ : Measure ℝ) :
    eLpNorm (g ∘ e) p μ = eLpNorm g p (Measure.map e μ) := by
  by_cases hg : AEStronglyMeasurable g (Measure.map e μ)
  · exact (eLpNorm_map_measure hg e.measurable.aemeasurable).symm
  · by_cases hge : AEStronglyMeasurable (g ∘ e) μ
    · have hmap : Measure.map e.symm (Measure.map e μ) = μ := by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      have h2 : (g ∘ e) ∘ e.symm = g := by ext x; simp
      have h3 := eLpNorm_map_measure (p := p) (hmap.symm ▸ hge) e.symm.measurable.aemeasurable
      rwa [hmap, h2] at h3
    · rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hge]

private def uhpMeasurableEquiv : ℝ × ℝ ≃ᵐ ℂ :=
  (MeasurableEquiv.prodComm).trans Complex.measurableEquivRealProd.symm

private lemma uhpMeasurableEquiv_apply (yx : ℝ × ℝ) : uhpMeasurableEquiv yx = uhpCoord yx := by
  rcases yx with ⟨y', x'⟩
  apply Complex.ext <;>
    (simp [uhpMeasurableEquiv, uhpCoord_def, Complex.measurableEquivRealProd_symm_apply]; rfl)

private lemma measurePreserving_uhpMeasurableEquiv :
    MeasurePreserving uhpMeasurableEquiv (volume.prod volume) volume :=
  (Measure.measurePreserving_swap).trans Complex.volume_preserving_equiv_real_prod.symm

private lemma circleMap_eq_add_polarCoord_symm (c : ℂ) (ρ θ : ℝ) :
    circleMap c ρ θ = c + Complex.polarCoord.symm (ρ, θ) := by
  simp only [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]

private lemma periodic_norm_circleMap (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap c ρ θ)‖) (2 * Real.pi) := fun θ ↦ by
  have hcm : circleMap c ρ (θ + 2 * Real.pi) = circleMap c ρ θ := by
    simp only [circleMap, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  dsimp only; rw [hcm]

/-- Disk-average bound for a holomorphic function $f$ on $\mathbb{C}_+$: for $y > 0$,
$x \in \mathbb{R}$, and $0 < r < y / 2$,
$$|f(x + iy)| \le \frac{2}{\pi r^2} \int_{y - r}^{y + r} \int_{x - r}^{x + r}
  |f(u + iv)|\, du\, dv.$$ -/
theorem norm_le_disk_average_box {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    {y x r : ℝ} (hr0 : 0 < r) (hry : r < y / 2) :
    ‖f (uhpCoord (y, x))‖ ≤
      (2 / (Real.pi * r ^ 2)) *
        ∫ v in Set.Ioo (y - r) (y + r), ∫ u in Set.Ioo (x - r) (x + r),
          ‖f (uhpCoord (v, u))‖ := by
  classical
  let c : ℂ := uhpCoord (y, x)
  have hsub_uhp : Metric.closedBall c r ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    intro ζ hζ; rw [Metric.mem_closedBall, Complex.dist_eq] at hζ
    have him : |ζ.im - y| ≤ r := by
      simpa [c, Complex.sub_im] using (Complex.abs_im_le_norm (ζ - c)).trans hζ
    rw [abs_le] at him; change 0 < ζ.im; linarith
  have hcircle : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ρ * ‖f c‖ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * ‖f (circleMap c ρ θ)‖ := by
    intro ρ hρ
    have hcl : closure (Metric.ball c |ρ|) ⊆ UpperHalfPlane.upperHalfPlaneSet := by
      rw [closure_ball c (abs_ne_zero.mpr hρ.1.ne'), abs_of_pos hρ.1]
      exact (Metric.closedBall_subset_closedBall hρ.2.le).trans hsub_uhp
    have hnorm :
        ‖f c‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap c ρ θ)‖ := by
      rw [← ((hf.mono hcl).diffContOnCl).circleAverage, circleAverage_def, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm (by positivity)) (by positivity)
    have hp := (periodic_norm_circleMap f c ρ).intervalIntegral_add_eq (-Real.pi) 0
    simp only [zero_add] at hp
    rw [← hp, show -Real.pi + 2 * Real.pi = Real.pi by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo] at hnorm
    refine (mul_le_mul_of_nonneg_left hnorm hρ.1.le).trans_eq ?_
    simp only [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ mul_left_comm ρ (2 * Real.pi)⁻¹ _
  have hcont_f : ContinuousOn (fun w : ℂ ↦ ‖f (c + w)‖) (Metric.closedBall 0 r) :=
    (hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦ hsub_uhp (by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      dsimp only [Pi.add_apply, id_eq]
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw)).norm
  have hcont_polar : ContinuousOn
      (fun q : ℝ × ℝ ↦ q.1 * ‖f (c + Complex.polarCoord.symm q)‖)
      (Set.Icc 0 r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine continuous_fst.continuousOn.mul (hcont_f.comp
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).continuousOn
      fun q hq ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_nonneg hq.1.1]
    exact hq.1.2
  have hint_polar_prod : IntegrableOn
      (fun q : ℝ × ℝ ↦ q.1 * ‖f (c + Complex.polarCoord.symm q)‖)
      (Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hcont_polar.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hradial : ∫ ρ in Set.Ioo 0 r, ρ * ‖f c‖ ≤
      (2 * Real.pi)⁻¹ * ∫ w in Metric.ball (0 : ℂ) r, ‖f (c + w)‖ := by
    have hint_rhs : IntegrableOn
        (fun ρ : ℝ ↦ (2 * Real.pi)⁻¹ *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * ‖f (circleMap c ρ θ)‖) (Set.Ioo 0 r) := by
      have hp' : IntegrableOn
          (fun q : ℝ × ℝ ↦ q.1 * ‖f (circleMap c q.1 q.2)‖)
          (Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
        hint_polar_prod.congr_fun
          (fun ⟨ρ, θ⟩ _ ↦ by dsimp only; rw [circleMap_eq_add_polarCoord_symm])
          (measurableSet_Ioo.prod measurableSet_Ioo)
      rw [IntegrableOn, ← Measure.prod_restrict] at hp'
      exact hp'.integral_prod_left.const_mul (2 * Real.pi)⁻¹
    calc ∫ ρ in Set.Ioo 0 r, ρ * ‖f c‖
        ≤ ∫ ρ in Set.Ioo 0 r, (2 * Real.pi)⁻¹ *
            ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ * ‖f (circleMap c ρ θ)‖ :=
          setIntegral_mono_on
            ((continuous_id.mul continuous_const).integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self)
            hint_rhs measurableSet_Ioo hcircle
      _ = (2 * Real.pi)⁻¹ * ∫ q in Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi,
            q.1 * ‖f (c + Complex.polarCoord.symm q)‖ := by
          rw [integral_const_mul, Measure.volume_eq_prod,
            MeasureTheory.setIntegral_prod
              (fun q : ℝ × ℝ ↦ q.1 * ‖f (c + Complex.polarCoord.symm q)‖) hint_polar_prod]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦
            setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          dsimp only; rw [circleMap_eq_add_polarCoord_symm]
      _ = (2 * Real.pi)⁻¹ * ∫ w in Metric.ball (0 : ℂ) r, ‖f (c + w)‖ := by
          congr 1
          rw [← MeasureTheory.integral_indicator measurableSet_ball,
            ← Complex.integral_comp_polarCoord_symm,
            ← MeasureTheory.integral_indicator polarCoord.open_target.measurableSet,
            ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
          symm; congr 1 with q
          by_cases hq : q ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi
          · have hqb : Complex.polarCoord.symm q ∈ Metric.ball (0 : ℂ) r := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq.1.1]
              exact hq.1.2
            rw [Set.indicator_of_mem hq,
              Set.indicator_of_mem (⟨Set.Ioo_subset_Ioi_self hq.1, hq.2⟩ : q ∈ polarCoord.target),
              smul_eq_mul, Set.indicator_of_mem hqb]
          · rw [Set.indicator_of_notMem hq]
            by_cases hqt : q ∈ polarCoord.target
            · have hqb : Complex.polarCoord.symm q ∉ Metric.ball (0 : ℂ) r := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
                  abs_of_pos hqt.1, not_lt]
                by_contra hlt; exact hq ⟨⟨hqt.1, not_le.mp hlt⟩, hqt.2⟩
              rw [Set.indicator_of_mem hqt, smul_eq_mul, Set.indicator_of_notMem hqb, mul_zero]
            · rw [Set.indicator_of_notMem hqt]
  have hint_box_prod := integrableOn_norm_uhpCoord_box hf (by linarith : 0 < y - r)
    (b := y + r) (c := x - r) (d := x + r)
  have hball_box : ∫ w in Metric.ball (0 : ℂ) r, ‖f (c + w)‖ ≤
      ∫ v in Set.Ioo (y - r) (y + r), ∫ u in Set.Ioo (x - r) (x + r), ‖f (uhpCoord (v, u))‖ := by
    have hshift : ∫ w in Metric.ball (0 : ℂ) r, ‖f (c + w)‖ = ∫ ζ in Metric.ball c r, ‖f ζ‖ := by
      rw [← MeasureTheory.integral_indicator measurableSet_ball,
        ← MeasureTheory.integral_indicator measurableSet_ball,
        ← MeasureTheory.integral_add_left_eq_self
          (fun ζ : ℂ ↦ (Metric.ball c r).indicator (fun ζ ↦ ‖f ζ‖) ζ) c]
      congr 1 with w
      have hmem_iff : w ∈ Metric.ball (0 : ℂ) r ↔ c + w ∈ Metric.ball c r := by
        rw [Metric.mem_ball, dist_zero_right, Metric.mem_ball, dist_self_add_left]
      by_cases hw : w ∈ Metric.ball (0 : ℂ) r
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem_iff.mp hw)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem_iff.mpr hw)]
    have hbox_sub : uhpMeasurableEquiv ⁻¹' Metric.ball c r ⊆
        Set.Ioo (y - r) (y + r) ×ˢ Set.Ioo (x - r) (x + r) := by
      intro yx hyx
      rw [Set.mem_preimage, uhpMeasurableEquiv_apply, Metric.mem_ball, Complex.dist_eq] at hyx
      have him : |yx.1 - y| < r := by
        simpa [c, Complex.sub_im] using (Complex.abs_im_le_norm (uhpCoord yx - c)).trans_lt hyx
      have hre : |yx.2 - x| < r := by
        simpa [c, Complex.sub_re] using (Complex.abs_re_le_norm (uhpCoord yx - c)).trans_lt hyx
      rw [abs_lt] at him hre; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [hshift, ← measurePreserving_uhpMeasurableEquiv.setIntegral_preimage_emb
      uhpMeasurableEquiv.measurableEmbedding, ← MeasureTheory.setIntegral_prod _ hint_box_prod,
      ← Measure.volume_eq_prod]
    simp_rw [uhpMeasurableEquiv_apply]
    exact setIntegral_mono_set (by rwa [Measure.volume_eq_prod])
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hbox_sub)
  have hlhs_eq : ∫ ρ in Set.Ioo 0 r, ρ * ‖f c‖ = (r ^ 2 / 2) * ‖f c‖ := by
    have hrpow := integral_rpow_Ioo (by norm_num : (-1 : ℝ) < 1) hr0
    simp only [Real.rpow_one] at hrpow; rw [integral_mul_const, hrpow]; norm_num
  rw [hlhs_eq] at hradial
  have hcomb := hradial.trans (mul_le_mul_of_nonneg_left hball_box (by positivity))
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hint_nonneg : 0 ≤ ∫ v in Set.Ioo (y - r) (y + r),
      ∫ u in Set.Ioo (x - r) (x + r), ‖f (uhpCoord (v, u))‖ :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _
  calc ‖f c‖ = (2 / r ^ 2) * ((r ^ 2 / 2) * ‖f c‖) := by field_simp [hr2.ne']
    _ ≤ (2 / r ^ 2) * ((2 * Real.pi)⁻¹ *
          ∫ v in Set.Ioo (y - r) (y + r), ∫ u in Set.Ioo (x - r) (x + r),
            ‖f (uhpCoord (v, u))‖) := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ ≤ (2 / (Real.pi * r ^ 2)) *
          ∫ v in Set.Ioo (y - r) (y + r), ∫ u in Set.Ioo (x - r) (x + r),
            ‖f (uhpCoord (v, u))‖ := by
        rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hint_nonneg
        rw [show (2 / r ^ 2) * (2 * Real.pi)⁻¹ = 1 / (Real.pi * r ^ 2) by
          field_simp [hr2.ne', Real.pi_ne_zero]]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Interior derivative bound (`l. 567`): for $f$ holomorphic on $\mathbb{C}_+$, $y > 0$, and
$x \in \mathbb{R}$,
$$y |f'(x + iy)| \le \frac{256}{\pi y^2} \int_{y/2}^{2y} \int_{x-y}^{x+y}
  |f(u + iv)|\, du\, dv.$$ -/
theorem norm_im_mul_deriv_le_integral_box {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    {y x : ℝ} (hy : 0 < y) :
    y * ‖deriv f (uhpCoord (y, x))‖ ≤
      ((256 / Real.pi) / y ^ 2) *
        ∫ v in Set.Ioo (y / 2) (2 * y), ∫ u in Set.Ioo (x - y) (x + y),
          ‖f (uhpCoord (v, u))‖ := by
  let c : ℂ := uhpCoord (y, x)
  let R : ℝ := y / 8
  have hR : 0 < R := by dsimp [R]; positivity
  have hsub_uhp : closure (Metric.ball c R) ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    rw [closure_ball c hR.ne']; intro ζ hζ
    rw [Metric.mem_closedBall, Complex.dist_eq] at hζ
    have him : |ζ.im - y| ≤ R := by
      simpa [c, Complex.sub_im] using (Complex.abs_im_le_norm (ζ - c)).trans hζ
    rw [abs_le] at him; change 0 < ζ.im; dsimp [R] at him; linarith
  have hint_big_prod := integrableOn_norm_uhpCoord_box hf (by positivity : 0 < y / 2)
    (b := 2 * y) (c := x - y) (d := x + y)
  let I_big : ℝ := ∫ v in Set.Ioo (y / 2) (2 * y), ∫ u in Set.Ioo (x - y) (x + y),
    ‖f (uhpCoord (v, u))‖
  have hsphere : ∀ w ∈ Metric.sphere c R, ‖f w‖ ≤ (32 / (Real.pi * y ^ 2)) * I_big := by
    intro w hw; rw [Metric.mem_sphere, Complex.dist_eq] at hw
    have him : |w.im - y| ≤ R := by
      simpa [c, hw, Complex.sub_im] using (Complex.abs_im_le_norm (w - c)).trans_eq hw
    have hre : |w.re - x| ≤ R := by
      simpa [c, hw, Complex.sub_re] using (Complex.abs_re_le_norm (w - c)).trans_eq hw
    rw [abs_le] at him hre; dsimp [R] at him hre
    have hbox := norm_le_disk_average_box hf (x := w.re) (y := w.im) (r := y / 4)
      (by positivity) (by linarith)
    rw [uhpCoord_im_re] at hbox
    have hsub_box :
        Set.Ioo (w.im - y / 4) (w.im + y / 4) ×ˢ Set.Ioo (w.re - y / 4) (w.re + y / 4) ⊆
          Set.Ioo (y / 2) (2 * y) ×ˢ Set.Ioo (x - y) (x + y) := by
      rintro ⟨v, u⟩ ⟨hv, hu⟩
      exact ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have hint_le :
        (∫ v in Set.Ioo (w.im - y / 4) (w.im + y / 4),
          ∫ u in Set.Ioo (w.re - y / 4) (w.re + y / 4), ‖f (uhpCoord (v, u))‖) ≤ I_big := by
      rw [← MeasureTheory.setIntegral_prod _ (hint_big_prod.mono_set hsub_box),
        ← Measure.volume_eq_prod]
      dsimp [I_big]
      rw [← MeasureTheory.setIntegral_prod _ hint_big_prod, ← Measure.volume_eq_prod]
      exact setIntegral_mono_set (by rwa [Measure.volume_eq_prod])
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hsub_box)
    have hc_eq : 2 / (Real.pi * (y / 4) ^ 2) = 32 / (Real.pi * y ^ 2) := by
      field_simp [hy.ne', Real.pi_ne_zero]; ring
    exact hbox.trans (hc_eq ▸ mul_le_mul_of_nonneg_left hint_le (by positivity))
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    ((hf.mono hsub_uhp).diffContOnCl) hsphere
  refine (mul_le_mul_of_nonneg_left hderiv hy.le).trans_eq ?_
  change y * ((32 / (Real.pi * y ^ 2)) * I_big / R) = ((256 / Real.pi) / y ^ 2) * I_big
  dsimp [R]; field_simp [hy.ne', Real.pi_ne_zero]; ring

/-- Minkowski's integral inequality in $L^p(\mathbb{R})$ ($1 \le p < \infty$) for a nonnegative
jointly measurable kernel $G(v, x)$ integrated over a measurable set $S \subseteq \mathbb{R}$. -/
theorem eLpNorm_integral_le_integral_eLpNorm {p : ℝ} (hp : 1 ≤ p)
    {S : Set ℝ} (hSm : MeasurableSet S) {G : ℝ → ℝ → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hG0 : ∀ v x, 0 ≤ G v x)
    (hint_norm : IntegrableOn (fun v : ℝ ↦
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) (ENNReal.ofReal p) volume)) S)
    (hmem_v : ∀ᵐ v ∂volume.restrict S, MemLp (fun x : ℝ ↦ G v x) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x : ℝ ↦ ∫ v in S, G v x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (∫ v in S,
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) (ENNReal.ofReal p) volume)) := by
  classical
  rcases eq_or_lt_of_le hp with rfl | hp
  · have hmeas_swap :
        Measurable (Function.uncurry fun x v : ℝ ↦ S.indicator (fun v ↦ G v x) v) := by
      have heq : (Function.uncurry fun x v : ℝ ↦ S.indicator (fun v ↦ G v x) v) =
          (Set.univ ×ˢ S).indicator (fun xv : ℝ × ℝ ↦ G xv.2 xv.1) := by
        ext ⟨x, v⟩; by_cases hv : v ∈ S <;> simp [hv]
      rw [heq]; exact (hGm.comp measurable_swap).indicator (MeasurableSet.univ.prod hSm)
    have hswap : (∫⁻ x, ∫⁻ v in S, ENNReal.ofReal (G v x)) =
        ∫⁻ v in S, ∫⁻ x, ENNReal.ofReal (G v x) := by
      have h1 : ∀ x : ℝ, (∫⁻ v in S, ENNReal.ofReal (G v x)) =
          ∫⁻ v, ENNReal.ofReal (S.indicator (fun v ↦ G v x) v) := fun x ↦ by
        rw [← lintegral_indicator hSm]; refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ∈ S <;> simp [hv]
      have h2 : ∀ v : ℝ, ∫⁻ x, ENNReal.ofReal (S.indicator (fun v ↦ G v x) v) =
          S.indicator (fun v ↦ ∫⁻ x, ENNReal.ofReal (G v x)) v := fun v ↦ by
        by_cases hv : v ∈ S <;> simp [hv]
      simp_rw [h1]
      rw [lintegral_lintegral_swap hmeas_swap.ennreal_ofReal.aemeasurable,
        ← lintegral_indicator hSm]
      exact lintegral_congr h2
    have hmeas_lhs1 : AEStronglyMeasurable (fun x : ℝ ↦ ∫ v in S, G v x) volume :=
      (hmeas_swap.stronglyMeasurable.integral_prod_right'
        (ν := volume)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Function.uncurry_apply_pair, integral_indicator hSm])
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hmeas_lhs1]
    calc (∫⁻ x, ‖∫ v in S, G v x‖ₑ)
        ≤ ∫⁻ x, ∫⁻ v in S, ENNReal.ofReal (G v x) := lintegral_mono fun x ↦
          (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict S) _).trans_eq
            (setLIntegral_congr_fun hSm fun v _ ↦ Real.eNorm_of_nonneg (hG0 v x))
      _ = ∫⁻ v in S, ∫⁻ x, ENNReal.ofReal (G v x) := hswap
      _ = ∫⁻ v in S, ENNReal.ofReal (ENNReal.toReal
            (eLpNorm (fun x : ℝ ↦ G v x) (ENNReal.ofReal 1) volume)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hmem_v] with v hv
          rw [ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne, ENNReal.ofReal_one,
            eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable]
          exact lintegral_congr fun x ↦ (Real.eNorm_of_nonneg (hG0 v x)).symm
      _ = ENNReal.ofReal (∫ v in S,
            ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) 1 volume)) := by
          simpa only [ENNReal.ofReal_one] using
            setLIntegral_ofReal_nonneg hSm hint_norm fun _ _ ↦ ENNReal.toReal_nonneg
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let q' : ℝ≥0∞ := q.conjExponent
  have hp0 : 0 < p := by linarith
  have hqq' := ENNReal.HolderConjugate.conjExponent (ENNReal.one_lt_ofReal.mpr hp).le
  have hq0 : q ≠ 0 := hqq'.ne_zero
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  let box : ℕ → Set (ℝ × ℝ) := fun N ↦
    (S ∩ Set.Icc (-(N : ℝ)) (N : ℝ)) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ)
  let GN : ℕ → ℝ → ℝ → ℝ := fun N v x ↦
    (box N).indicator (fun vx : ℝ × ℝ ↦ min (G vx.1 vx.2) (N : ℝ)) (v, x)
  have hGN0 : ∀ N v x, 0 ≤ GN N v x := fun N v x ↦
    Set.indicator_nonneg (fun vx _ ↦ le_min (hG0 vx.1 vx.2) (Nat.cast_nonneg N)) _
  have hGN_le : ∀ N v x, GN N v x ≤ G v x := fun N v x ↦ by
    by_cases hx : (v, x) ∈ box N <;> simp [GN, hx, hG0 v x]
  have hGN_le_N : ∀ N v x, GN N v x ≤ (N : ℝ) := fun N v x ↦ by
    by_cases hx : (v, x) ∈ box N <;> simp [GN, hx]
  have hGN_meas : ∀ N : ℕ, Measurable (Function.uncurry (GN N)) := fun N ↦
    (hGm.min measurable_const).indicator ((hSm.inter measurableSet_Icc).prod measurableSet_Icc)
  let hN : ℕ → ℝ → ℝ := fun N x ↦ ∫ v, GN N v x
  have hhN_meas : ∀ N : ℕ, StronglyMeasurable (hN N) := fun N ↦
    ((hGN_meas N).comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hhN_bound : ∀ (N : ℕ) (x : ℝ),
      ‖hN N x‖ ≤ (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator (fun _ ↦ (2 * (N : ℝ)) * (N : ℝ)) x := by
    intro N x; by_cases hx : x ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (integral_nonneg fun v ↦ hGN0 N v x)]
      have hsupp : hN N x = ∫ v in Set.Icc (-(N : ℝ)) (N : ℝ), GN N v x := by
        dsimp only [hN]; rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        by_cases hv : v ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
        · simp [hv]
        · have hnot : (v, x) ∉ box N := fun h ↦ hv h.1.2; simp [GN, hv, hnot]
      change hN N x ≤ _; rw [hsupp]
      refine (setIntegral_mono_on (Integrable.mono' (g := fun _ : ℝ ↦ (N : ℝ))
        (integrableOn_const (by simp)) (hGN_meas N).of_uncurry_right.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (hGN0 N v x)]; exact hGN_le_N N v x))
        (integrableOn_const (by simp)) measurableSet_Icc fun v _ ↦ hGN_le_N N v x).trans_eq ?_
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    · rw [Set.indicator_of_notMem hx]
      have hfn : (fun v ↦ GN N v x) = 0 := by
        ext v; have hnot : (v, x) ∉ box N := fun h ↦ hx h.2; simp [GN, hnot]
      simp [hN, hfn]
  have hhN_memLp : ∀ N : ℕ, MemLp (hN N) q volume := fun N ↦ by
    have : Fact (volume (Set.Icc (-(N : ℝ)) (N : ℝ)) < ∞) :=
      ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hdom : MemLp ((Set.Icc (-(N : ℝ)) (N : ℝ)).indicator
        (fun _ : ℝ ↦ ((2 * (N : ℝ)) * (N : ℝ) : ℝ))) q volume := by
      rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_Icc (α := ℝ)).nullMeasurableSet]
      exact (memLp_const _).eLpNorm_lt_top
    exact hdom.mono' (hhN_meas N).aestronglyMeasurable (Filter.Eventually.of_forall (hhN_bound N))
  let C : ℝ := ∫ v in S, ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) q volume)
  have hhN_le : ∀ N : ℕ, eLpNorm (hN N) q volume ≤ ENNReal.ofReal C := by
    intro N; have : q.HolderConjugate q' := hqq'
    refine (hhN_memLp N).eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := q') hqtop
      fun g hg ↦ ?_
    let Mg : ℝ := ∑ y ∈ g.range, ‖y‖
    have hint_prod : Integrable (Function.uncurry fun v x ↦ GN N v x * g x)
        (volume.prod volume) := by
      let B2 : Set (ℝ × ℝ) := Set.Icc (-(N : ℝ)) (N : ℝ) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ)
      have hB2_fin : (volume.prod volume) B2 < ∞ := by
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      refine Integrable.mono' (g := B2.indicator fun _ ↦ (N : ℝ) * Mg)
        (IntegrableOn.integrable_indicator (integrableOn_const (C := (N : ℝ) * Mg) hB2_fin.ne)
          (measurableSet_Icc.prod measurableSet_Icc))
        ((hGN_meas N).aestronglyMeasurable.mul (g.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))
        (Filter.Eventually.of_forall fun ⟨v, x⟩ ↦ ?_)
      by_cases hvx : (v, x) ∈ B2
      · rw [Set.indicator_of_mem hvx, Function.uncurry_apply_pair, norm_mul,
          Real.norm_of_nonneg (hGN0 N v x)]
        exact mul_le_mul (hGN_le_N N v x)
          (Finset.single_le_sum (fun y _ ↦ norm_nonneg y) (g.mem_range_self x))
          (norm_nonneg _) (Nat.cast_nonneg N)
      · rw [Set.indicator_of_notMem hvx]
        have hnot : (v, x) ∉ box N := fun h ↦ hvx ⟨h.1.2, h.2⟩; simp [GN, hnot]
    have hswap : ∫ x, hN N x * g x = ∫ v, ∫ x, GN N v x * g x := by
      rw [show (fun x ↦ hN N x * g x) = fun x ↦ ∫ v, GN N v x * g x from
        funext fun _ ↦ (integral_mul_const _ _).symm]
      exact (MeasureTheory.integral_integral_swap hint_prod).symm
    have h2 : (∫⁻ v, ‖∫ x, GN N v x * g x‖ₑ) = ∫⁻ v in S, ‖∫ x, GN N v x * g x‖ₑ := by
      rw [← lintegral_indicator hSm]; refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ S
      · simp [hv]
      · have hfn : (fun x ↦ GN N v x * g x) = 0 := by
          ext x; have hnot : (v, x) ∉ box N := fun h ↦ hv h.1.1; simp [GN, hnot]
        simp [hv, hfn]
    rw [hswap]; refine (eNorm_integral_le_lintegral_eNorm _).trans (h2.trans_le ?_)
    have hmono_int : (∫⁻ v in S, ‖∫ x, GN N v x * g x‖ₑ) ≤
        ∫⁻ v in S, ENNReal.ofReal (ENNReal.toReal (eLpNorm (fun x ↦ G v x) q volume)) *
          eLpNorm g q' volume := by
      refine setLIntegral_mono_ae
        ((ENNReal.measurable_ofReal.comp_aemeasurable
          hint_norm.aestronglyMeasurable.aemeasurable).mul_const _) ?_
      filter_upwards [(ae_restrict_iff' hSm).mp hmem_v] with v hv hvS
      have hmono_p : eLpNorm (GN N v) q volume ≤ eLpNorm (fun x ↦ G v x) q volume :=
        eLpNorm_mono_eNorm_ae (hGN_meas N).of_uncurry_left.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.eNorm_of_nonneg (hGN0 N v x), Real.eNorm_of_nonneg (hG0 v x)]
            exact ENNReal.ofReal_le_ofReal (hGN_le N v x))
      exact TauCeti.enorm_integral_mul_le.trans
        ((mul_le_mul_of_nonneg_right hmono_p bot_le).trans_eq (by
          rw [ENNReal.ofReal_toReal (hv hvS).eLpNorm_lt_top.ne]))
    refine hmono_int.trans_eq ?_
    rw [lintegral_mul_const' _ _ hg.eLpNorm_lt_top.ne,
      ← setLIntegral_ofReal_nonneg hSm hint_norm fun _ _ ↦ ENNReal.toReal_nonneg]
  have hmono_GN : ∀ (x : ℝ), Monotone (fun N : ℕ ↦ fun v : ℝ ↦ ENNReal.ofReal (GN N v x)) := by
    intro x m n hmn v; refine ENNReal.ofReal_le_ofReal ?_
    by_cases hvm : (v, x) ∈ box m
    · have hmn' : (-(n : ℝ)) ≤ -(m : ℝ) ∧ (m : ℝ) ≤ (n : ℝ) :=
        ⟨neg_le_neg (Nat.cast_le.mpr hmn), Nat.cast_le.mpr hmn⟩
      have hvn : (v, x) ∈ box n :=
        ⟨⟨hvm.1.1, Set.Icc_subset_Icc hmn'.1 hmn'.2 hvm.1.2⟩,
          Set.Icc_subset_Icc hmn'.1 hmn'.2 hvm.2⟩
      simp only [GN, Set.indicator_of_mem hvm, Set.indicator_of_mem hvn]
      exact min_le_min le_rfl hmn'.2
    · simp only [GN, Set.indicator_of_notMem hvm, hGN0 n v x]
  have hsup_GN : ∀ (x v : ℝ),
      (⨆ N : ℕ, ENNReal.ofReal (GN N v x)) = S.indicator (fun v ↦ ENNReal.ofReal (G v x)) v := by
    intro x v; apply le_antisymm
    · refine iSup_le fun N ↦ ?_
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv]; exact ENNReal.ofReal_le_ofReal (hGN_le N v x)
      · rw [Set.indicator_of_notMem hv]
        have hnot : (v, x) ∉ box N := fun h ↦ hv h.1.1; simp [GN, hnot]
    · by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv]
        obtain ⟨N, hN_gt⟩ := exists_nat_ge (max (max |v| |x|) (G v x))
        have hmem : (v, x) ∈ box N :=
          ⟨⟨hv, abs_le.mp ((le_max_left _ _).trans ((le_max_left _ _).trans hN_gt))⟩,
            abs_le.mp ((le_max_right _ _).trans ((le_max_left _ _).trans hN_gt))⟩
        refine le_iSup_of_le N ?_
        simp only [GN, Set.indicator_of_mem hmem, min_eq_left ((le_max_right _ _).trans hN_gt),
          le_rfl]
      · rw [Set.indicator_of_notMem hv]; exact bot_le
  have hint_GN_v : ∀ (N : ℕ) (x : ℝ), Integrable (fun v : ℝ ↦ GN N v x) volume := by
    intro N x; let I_N : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ)
    refine Integrable.mono' (g := I_N.indicator fun _ ↦ (N : ℝ))
      (IntegrableOn.integrable_indicator
        (integrableOn_const (by dsimp [I_N]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Icc)
      (hGN_meas N).of_uncurry_right.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ I_N
    · rw [Set.indicator_of_mem hv, Real.norm_of_nonneg (hGN0 N v x)]; exact hGN_le_N N v x
    · rw [Set.indicator_of_notMem hv]
      have hnot : (v, x) ∉ box N := fun h ↦ hv h.1.2; simp [GN, hnot]
  have hsup_hN : ∀ x : ℝ,
      (⨆ N : ℕ, ENNReal.ofReal (hN N x)) = ∫⁻ v in S, ENNReal.ofReal (G v x) := by
    intro x
    have hN_eq : ∀ N : ℕ, ENNReal.ofReal (hN N x) = ∫⁻ v, ENNReal.ofReal (GN N v x) := fun N ↦
      ofReal_integral_eq_lintegral_ofReal (hint_GN_v N x) (Filter.Eventually.of_forall (hGN0 N · x))
    simp_rw [hN_eq]
    rw [← lintegral_iSup (fun N ↦ (hGN_meas N).of_uncurry_right.ennreal_ofReal)
      (fun m n hmn v ↦ hmono_GN x hmn v), ← lintegral_indicator hSm]
    exact lintegral_congr (hsup_GN x)
  have hm_int : AEMeasurable (fun x : ℝ ↦ ∫⁻ v in S, ENNReal.ofReal (G v x)) volume := by
    rw [show (fun x : ℝ ↦ ∫⁻ v in S, ENNReal.ofReal (G v x)) =
      fun x : ℝ ↦ ⨆ N : ℕ, ENNReal.ofReal (hN N x) from funext fun x ↦ (hsup_hN x).symm]
    exact AEMeasurable.iSup fun N ↦ (hhN_meas N).measurable.ennreal_ofReal.aemeasurable
  have hlim_norm :
      eLpNorm (fun x : ℝ ↦ ∫⁻ v in S, ENNReal.ofReal (G v x)) q volume ≤ ENNReal.ofReal C := by
    have hr0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hmono_sup : ∀ (x : ℝ), Monotone (fun N : ℕ ↦ ENNReal.ofReal (hN N x)) := fun x m n hmn ↦
      ENNReal.ofReal_le_ofReal (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun v ↦ hGN0 m v x) (hint_GN_v n x)
        (Filter.Eventually.of_forall fun v ↦
          (ENNReal.ofReal_le_ofReal_iff (hGN0 n v x)).mp (hmono_GN x hmn v)))
    have hiSup_rpow : ∀ x : ℝ, (⨆ N : ℕ, ENNReal.ofReal (hN N x)) ^ q.toReal =
        ⨆ N : ℕ, (ENNReal.ofReal (hN N x)) ^ q.toReal := by
      intro x; refine le_antisymm ?_ (iSup_le fun N ↦
        ENNReal.rpow_le_rpow (le_iSup (fun N ↦ ENNReal.ofReal (hN N x)) N) hr0.le)
      have h1 : (⨆ N : ℕ, ENNReal.ofReal (hN N x)) ≤
          (⨆ N : ℕ, (ENNReal.ofReal (hN N x)) ^ q.toReal) ^ (1 / q.toReal) := iSup_le fun N ↦ by
        rw [show ENNReal.ofReal (hN N x) =
          (ENNReal.ofReal (hN N x) ^ q.toReal) ^ (1 / q.toReal) by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]]
        exact ENNReal.rpow_le_rpow
          (le_iSup (fun N ↦ (ENNReal.ofReal (hN N x)) ^ q.toReal) N) (by positivity)
      exact (ENNReal.rpow_le_rpow h1 hr0.le).trans_eq
        (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one])
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop, eLpNorm'_eq_lintegral_eNorm]
    · simp_rw [show ∀ x : ℝ, ‖∫⁻ v in S, ENNReal.ofReal (G v x)‖ₑ =
        ∫⁻ v in S, ENNReal.ofReal (G v x) from fun _ ↦ rfl, ← hsup_hN, hiSup_rpow]
      rw [lintegral_iSup (fun N ↦ ((hhN_meas N).measurable.ennreal_ofReal).pow_const q.toReal)
        (fun m n hmn x ↦ ENNReal.rpow_le_rpow (hmono_sup x hmn) hr0.le)]
      have hsup_le : (⨆ N : ℕ, ∫⁻ x : ℝ, (ENNReal.ofReal (hN N x)) ^ q.toReal) ≤
          (ENNReal.ofReal C) ^ q.toReal := iSup_le fun N ↦ by
        rw [lintegral_enorm_rpow_eq hr0 (hhN_meas N).aestronglyMeasurable
          (fun x ↦ integral_nonneg fun v ↦ hGN0 N v x), ENNReal.ofReal_toReal hqtop]
        exact ENNReal.rpow_le_rpow (hhN_le N) hr0.le
      exact (ENNReal.rpow_le_rpow hsup_le (by positivity)).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one])
    · exact hm_int.aestronglyMeasurable
  have hae_fin : ∀ᵐ x ∂volume, ∫⁻ v in S, ENNReal.ofReal (G v x) < ∞ := by
    have hint_lt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hqtop
      (hlim_norm.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [ae_lt_top' (hm_int.pow_const q.toReal) hint_lt.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hq0 hqtop)).mp hx
  have hmeas_lhs : AEStronglyMeasurable (fun x : ℝ ↦ ∫ v in S, G v x) volume := by
    have hmeas_swap : Measurable
        (Function.uncurry fun x v : ℝ ↦ S.indicator (fun v ↦ G v x) v) := by
      have heq : (Function.uncurry fun x v : ℝ ↦ S.indicator (fun v ↦ G v x) v) =
          (Set.univ ×ˢ S).indicator (fun xv : ℝ × ℝ ↦ G xv.2 xv.1) := by
        ext ⟨x, v⟩; by_cases hv : v ∈ S <;> simp [hv]
      rw [heq]; exact (hGm.comp measurable_swap).indicator (MeasurableSet.univ.prod hSm)
    rw [show (fun x : ℝ ↦ ∫ v in S, G v x) =
      fun x : ℝ ↦ ∫ v, S.indicator (fun v ↦ G v x) v from
      funext fun _ ↦ (integral_indicator hSm).symm]
    exact hmeas_swap.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hcongr_lp : eLpNorm (fun x : ℝ ↦ ∫ v in S, G v x) q volume =
      eLpNorm (fun x : ℝ ↦ ∫⁻ v in S, ENNReal.ofReal (G v x)) q volume := by
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop, eLpNorm'_eq_lintegral_eNorm,
      eLpNorm_eq_eLpNorm' hq0 hqtop, eLpNorm'_eq_lintegral_eNorm]
    · refine congr_arg (· ^ (1 / q.toReal)) (lintegral_congr_ae (hae_fin.mono fun x hx ↦ ?_))
      dsimp only
      have hint_x : IntegrableOn (fun v : ℝ ↦ G v x) S :=
        ⟨hGm.of_uncurry_right.aestronglyMeasurable, by
          rw [HasFiniteIntegral, setLIntegral_congr_fun hSm fun v _ ↦
            Real.eNorm_of_nonneg (hG0 v x)]; exact hx⟩
      rw [Real.eNorm_of_nonneg (setIntegral_nonneg hSm fun v _ ↦ hG0 v x),
        show ‖∫⁻ v in S, ENNReal.ofReal (G v x)‖ₑ = ∫⁻ v in S, ENNReal.ofReal (G v x) from rfl,
        ← setLIntegral_ofReal_nonneg hSm hint_x fun v _ ↦ hG0 v x]
    · exact hm_int.aestronglyMeasurable
    · exact hmeas_lhs
  exact hcongr_lp.trans_le hlim_norm

theorem rpow_le_of_comparable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 ≤ c)
    (hba : b ≤ c * a) (hab : a ≤ c * b) (s : ℝ) :
    a ^ s ≤ max (c ^ s) (c ^ (-s)) * b ^ s := by
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  rcases le_or_gt 0 s with hs | hs
  · exact ((Real.rpow_le_rpow ha.le hab hs).trans_eq (Real.mul_rpow hcpos.le hb.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb.le s))
  · have hneg : b ^ (-s) ≤ c ^ (-s) * a ^ (-s) :=
      (Real.rpow_le_rpow hb.le hba (by linarith)).trans_eq (Real.mul_rpow hcpos.le ha.le)
    have hpos_a := Real.rpow_pos_of_pos ha s
    have hpos_b := Real.rpow_pos_of_pos hb s
    rw [Real.rpow_neg hb.le, Real.rpow_neg ha.le] at hneg
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneg hpos_a.le) hpos_b.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos_b.ne', one_mul, mul_assoc,
      inv_mul_cancel₀ hpos_a.ne', mul_one, mul_comm (b ^ s) (c ^ (-s))] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos_b.le)

theorem weightOmega_comparable_Ioo {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ε : Bool × Bool) {y v : ℝ}, 0 < y → v ∈ Set.Ioo (y / 2) (3 * y / 2) →
      weightOmega Φ ε v ≤ C * weightOmega Φ ε y ∧
      weightOmega Φ ε y ≤ C * weightOmega Φ ε v := by
  obtain ⟨C₀, _, h2z⟩ := weightOmega_two_zpow_mul_le hΦ
  let C : ℝ := max 1 (4 * C₀)
  refine ⟨C, le_max_left 1 (4 * C₀), fun ε {y v} hy hv ↦ ?_⟩
  have hG := hΦ.isGrowthFunction
  have h_le_of_bounds : ∀ {a b : ℝ}, 0 < a → a / 2 ≤ b → b ≤ 2 * a →
      weightOmega Φ ε b ≤ (4 * C₀) * weightOmega Φ ε a := by
    intro a b ha hab1 hab2
    have hbpos : 0 < b := by linarith
    have h1 : max (Real.log (Φ b)) 0 ≤ max (Real.log (Φ (2 * a))) 0 :=
      max_le_max_right 0 (Real.log_le_log (hΦ.pos hbpos)
        (hG.monotoneOn hbpos.le (mul_nonneg zero_le_two ha.le) hab2))
    have h2 : max (Real.log (Φ b⁻¹)) 0 ≤ max (Real.log (Φ (a / 2)⁻¹)) 0 :=
      max_le_max_right 0 (Real.log_le_log (hΦ.pos (inv_pos.mpr hbpos))
        (hG.monotoneOn (inv_pos.mpr hbpos).le (inv_pos.mpr (half_pos ha)).le
          (inv_anti₀ (half_pos ha) hab1)))
    have hadd : weightOmega Φ ε b ≤ weightOmega Φ ε (a / 2) + weightOmega Φ ε (2 * a) := by
      rcases ε with ⟨_ | _, _ | _⟩ <;>
        simp only [weightOmega_apply, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
        linarith [le_max_right (Real.log (Φ (a / 2))) 0, le_max_right (Real.log (Φ (a / 2)⁻¹)) 0,
          le_max_right (Real.log (Φ (2 * a))) 0, le_max_right (Real.log (Φ (2 * a)⁻¹)) 0]
    have hd1 : weightOmega Φ ε (a / 2) ≤ (2 * C₀) * weightOmega Φ ε a := by
      have h := h2z ε (-1) a ha
      rw [zpow_neg_one, inv_mul_eq_div, Int.cast_neg, Int.cast_one, abs_neg, abs_one] at h
      nlinarith
    have hd2 : weightOmega Φ ε (2 * a) ≤ (2 * C₀) * weightOmega Φ ε a := by
      have h := h2z ε 1 a ha; rw [zpow_one, Int.cast_one, abs_one] at h; nlinarith
    linarith
  have hC4 : 4 * C₀ ≤ C := le_max_right 1 (4 * C₀)
  refine ⟨(h_le_of_bounds hy hv.1.le (by linarith [hv.2])).trans
      (mul_le_mul_of_nonneg_right hC4 (weightOmega_pos Φ ε y).le),
    (h_le_of_bounds (by linarith [hv.1] : 0 < v) (by linarith [hv.2]) (by linarith [hv.1])).trans
      (mul_le_mul_of_nonneg_right hC4 (weightOmega_pos Φ ε v).le)⟩

theorem ae_norm_le_eLpNorm_infty_toReal {g : ℝ → ℂ} (hg_inf : MemLp g ∞ volume) :
    ∀ᵐ x ∂volume, ‖g x‖ ≤ (eLpNorm g ∞ volume).toReal := by
  have h1 := eLpNorm_exponent_top hg_inf.aestronglyMeasurable ▸
    ae_le_eLpNormEssSup (f := g) (μ := volume)
  filter_upwards [h1] with x hx
  exact (ENNReal.toReal_mono hg_inf.eLpNorm_lt_top.ne hx).trans'
    (by rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)])

theorem memLp_conjExponent_and_integrable_of_supp {pe' : ℝ≥0∞}
    (hpe'0 : pe' ≠ 0) {g : ℝ → ℂ} {s : Set ℝ}
    (hs_fin : volume s ≠ ∞) (hg_supp : ∀ x ∉ s, g x = 0) (hg_inf : MemLp g ∞ volume) :
    eLpNorm g pe' volume < ∞ ∧ Integrable g volume := by
  let s' : Set ℝ := toMeasurable volume s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs'_fin : volume s' ≠ ∞ := by rwa [measure_toMeasurable]
  let Mg : ℝ := (eLpNorm g ∞ volume).toReal
  have hMg_ae : ∀ᵐ x ∂volume, ‖g x‖ ≤ Mg := ae_norm_le_eLpNorm_infty_toReal hg_inf
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne pe' ∞ with rfl | hpe'top
    · exact hg_inf.eLpNorm_lt_top
    have hpe'pos : 0 < pe'.toReal := ENNReal.toReal_pos hpe'0 hpe'top
    rw [eLpNorm_eq_eLpNorm' hpe'0 hpe'top, eLpNorm'_eq_lintegral_eNorm]
    · have hle_s : (∫⁻ x, ‖g x‖ₑ ^ pe'.toReal) ≤
          ∫⁻ x, s'.indicator (fun _ ↦ ENNReal.ofReal Mg ^ pe'.toReal) x := by
        refine lintegral_mono_ae (hMg_ae.mono fun x hx ↦ ?_)
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem (subset_toMeasurable volume s hxs)]
          exact ENNReal.rpow_le_rpow ((ofReal_norm (g x)).symm ▸ ENNReal.ofReal_le_ofReal hx)
            hpe'pos.le
        · simp [hg_supp x hxs, ENNReal.zero_rpow_of_pos hpe'pos]
      rw [lintegral_indicator hs'_meas, setLIntegral_const] at hle_s
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (hle_s.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpe'pos.le
          ENNReal.ofReal_ne_top) hs'_fin.lt_top)).ne
    · exact hg_inf.aestronglyMeasurable
  · refine Integrable.mono' (g := s'.indicator fun _ ↦ Mg)
      (IntegrableOn.integrable_indicator (integrableOn_const hs'_fin) hs'_meas)
      hg_inf.aestronglyMeasurable (hMg_ae.mono fun x hx ↦ ?_)
    by_cases hxs : x ∈ s
    · rwa [Set.indicator_of_mem (subset_toMeasurable volume s hxs)]
    · have hMg0 : 0 ≤ Mg := ENNReal.toReal_nonneg (a := eLpNorm g ∞ volume)
      simp only [hg_supp x hxs, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hMg0) _

theorem one_le_hilbertKernel_mul_self {α y v : ℝ} (hα : -1 < α) (hy : 0 < y) (hyv : y < v) :
    1 ≤ (2 ^ (1 + α) * (v ^ α / (y + v) ^ (1 + α))) * v := by
  have hvpos : 0 < v := hy.trans hyv
  have hpow_le : (y + v) ^ (1 + α) ≤ 2 ^ (1 + α) * (v ^ α * v) := by
    calc (y + v) ^ (1 + α) ≤ (2 * v) ^ (1 + α) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ = 2 ^ (1 + α) * v ^ (1 + α) := Real.mul_rpow zero_le_two hvpos.le
      _ = 2 ^ (1 + α) * (v ^ α * v) := by
          rw [show (1 : ℝ) + α = α + 1 by ring, Real.rpow_add_one hvpos.ne']
  have hden : 0 < (y + v) ^ (1 + α) := Real.rpow_pos_of_pos (by linarith) _
  have hdiv := (div_le_div_iff_of_pos_right hden).mpr
    (by linarith [hpow_le] : (y + v) ^ (1 + α) ≤ (2 ^ (1 + α) * v ^ α) * v)
  rw [div_self hden.ne'] at hdiv
  linarith [show (2 ^ (1 + α) * v ^ α) * v / (y + v) ^ (1 + α) =
    (2 ^ (1 + α) * (v ^ α / (y + v) ^ (1 + α))) * v by ring]

end DiskAverageAndMinkowski

end

end Papers.arxiv_2401_02507
