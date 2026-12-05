module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanReproducing

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vertical-Shift Density and Unweighted Density in Weighted Mixed-Norm Bergman Spaces

Formalization of the vertical-shift and unweighted density propositions of Section 4.1
(`ll. 512–541`) of Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the
Bergman projection on some weighted mixed norm Lebesgue spaces of the upper-half space*
(`arXiv:2401.02507v1`, `main.tex`). The Bergman reproducing
formula (`ll. 543–549`) follows in `Papers/arxiv_2401_02507/BergmanDuality.lean`.

## Main declarations

* `tendsto_slice_eLpNorm_sub_zero`, `continuousOn_slice_eLpNorm`,
  `memMixedBergman_verticalShift`, `tendsto_verticalShift_mixedBergman`:
  continuity of the horizontal $L^p$ slice norm on $(0, \infty)$ and convergence of vertical
  shifts $z \mapsto f(z + i\varepsilon)$ in $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$.
* `dampingFactor`, `memMixedBergman_dampingFactor`, `memMixedBergman_dampedShift_unweighted`,
  `memMixedBergman_dampedShift_weighted`, `tendsto_dampedShift_mixedBergman`,
  `dense_unweighted_mixedBergman`:
  density of the unweighted space $A^{p,q}_\alpha(\mathbb{C}_+)$ in
  $A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$ for $k > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 4.1 (`ll. 512–527`): `\label{prop:densityomega}`.
* Section 4.1 (`ll. 529–541`): `\label{prop:densitypqrho}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 0. Shared Slice & Mixed-Norm Helpers -/

section Helpers

private lemma continuous_uhpCoord_slice_local (y : ℝ) :
    Continuous (fun x : ℝ ↦ uhpCoord (y, x)) := by
  simp only [uhpCoord_def]; fun_prop

private lemma aestronglyMeasurable_slice_local {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) {y : ℝ} (hy : 0 < y) :
    AEStronglyMeasurable (fun x : ℝ ↦ f (uhpCoord (y, x))) volume :=
  (hf.continuousOn.comp_continuous (continuous_uhpCoord_slice_local y)
    fun _ ↦ uhpCoord_mem_upperHalfPlaneSet hy).aestronglyMeasurable

private lemma ae_pos_uhpVerticalMeasure (Ω : ℝ → ℝ) (α : ℝ) :
    ∀ᵐ y ∂uhpVerticalMeasure Ω α, 0 < y := by
  rw [ae_iff]
  exact measure_mono_null (fun _ hy ↦ hy) (uhpVerticalMeasure_compl_Ioi Ω α)

private lemma ae_pos_uhpVerticalMeasure_prod (Ω : ℝ → ℝ) (α : ℝ) :
    ∀ᵐ yx ∂(uhpVerticalMeasure Ω α).prod (volume : Measure ℝ), 0 < yx.1 := by
  rw [ae_iff]
  refine measure_mono_null (fun yx (hyx : yx.1 ∈ (Set.Ioi (0 : ℝ))ᶜ) ↦
    Set.mk_mem_prod hyx (Set.mem_univ yx.2)) ?_
  rw [Measure.prod_prod, uhpVerticalMeasure_compl_Ioi, zero_mul]

private lemma eLpNorm_toReal_eq_integral_rpow {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {p : ℝ} (hp0 : 0 < p)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun x : ℝ ↦ ‖g x‖ ^ p) volume) :
    ENNReal.toReal (eLpNorm g (ENNReal.ofReal p) volume) =
      (∫ x : ℝ, ‖g x‖ ^ p) ^ (1 / p) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hpe0 : pe ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpetop : pe ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_real : pe.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hlint : ∫⁻ x : ℝ, ‖g x‖ₑ ^ p ∂volume = ∫⁻ x : ℝ, ENNReal.ofReal (‖g x‖ ^ p) ∂volume :=
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hnn : 0 ≤ ∫ x : ℝ, ‖g x‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 hpetop hg_meas, hp_real, hlint,
    ← ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

private lemma eLpNorm_lt_top_of_rpow_integrable_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {q : ℝ} (hq0 : 0 < q)
    (hg_meas : AEStronglyMeasurable g μ) (hg_int : Integrable (fun y : α ↦ ‖g y‖ ^ q) μ) :
    eLpNorm g (ENNReal.ofReal q) μ < ∞ := by
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  have hqe0 : qe ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqetop : qe ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : qe.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hlint : ∫⁻ y : α, ‖g y‖ₑ ^ q ∂μ = ∫⁻ y : α, ENNReal.ofReal (‖g y‖ ^ q) ∂μ :=
    lintegral_congr fun y ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqe0 hqetop hg_meas, hq_real, hlint]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
  exact ENNReal.ofReal_ne_top

private lemma norm_toMixedBergman_sub {Ω : ℝ → ℝ} {α p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    {f g : ℂ → ℂ} (hf : MemMixedBergman Ω α p q f) (hg : MemMixedBergman Ω α p q g) :
    ‖hf.toMixedBergman - hg.toMixedBergman‖ =
      ENNReal.toReal (eMixedUhNorm Ω α p q (f - g)) := by
  have hfg : MemMixedBergman Ω α p q (f - g) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩
  have hsub : hf.toMixedBergman - hg.toMixedBergman = hfg.toMixedBergman := by
    refine Subtype.ext (MeasureTheory.MixedLp.ext ?_)
    filter_upwards [hf.2.coeFn_toMixedLp (f := fun yx ↦ f (uhpCoord yx)),
      hg.2.coeFn_toMixedLp (f := fun yx ↦ g (uhpCoord yx)),
      hfg.2.coeFn_toMixedLp (f := fun yx ↦ (f - g) (uhpCoord yx)),
      MeasureTheory.MixedLp.coeFn_sub
        (hf.2.toMixedLp (fun yx ↦ f (uhpCoord yx)))
        (hg.2.toMixedLp (fun yx ↦ g (uhpCoord yx)))] with yx hyx1 hyx2 hyx3 hyx4
    exact hyx4.trans (by rw [Pi.sub_apply, hyx1, hyx2]; exact hyx3.symm)
  rw [hsub, norm_toMixedBergman]

end Helpers

/-! ### 1. Vertical-Shift Continuity and Density (`prop:densityomega`) -/

section VerticalShiftDensity

/-- Horizontal $L^p(\mathbb{R})$ convergence of slices $f(\cdot + iy) \to f(\cdot + iy_0)$ as
$y \to y_0$ for $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and $y_0 > 0$. -/
theorem tendsto_slice_eLpNorm_sub_zero {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto
      (fun y : ℝ ↦
        ENNReal.toReal
          (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x)) - f (uhpCoord (y₀, x)))
            (ENNReal.ofReal p) volume))
      (𝓝 y₀) (𝓝 0) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpe0 : pe ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpetop : pe ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_real : pe.toReal = p := ENNReal.toReal_ofReal hp0.le
  let G : ℝ → ℝ := fun x ↦
    (2 / (Real.pi * (y₀ / 8) ^ 2)) *
      ∫ v in Set.Ioo (y₀ / 2) (2 * y₀), ∫ u in Set.Ioo (-y₀ / 8) (y₀ / 8),
        ‖f (uhpCoord (v, x + u))‖
  obtain ⟨hmem_box, _⟩ := memLp_double_box_norm_of_memMixedBergman hΦ hp hq ε k hf
    (a := y₀ / 2) (b := 2 * y₀) (c := -y₀ / 8) (d := y₀ / 8)
    (by linarith) (by linarith) (by linarith)
  have hmem_G : MemLp (fun x : ℝ ↦ 2 * G x) pe volume := by
    have h2G : (fun x : ℝ ↦ 2 * G x) =
        (2 * (2 / (Real.pi * (y₀ / 8) ^ 2))) • fun x : ℝ ↦
          ∫ v in Set.Ioo (y₀ / 2) (2 * y₀), ∫ u in Set.Ioo (-y₀ / 8) (y₀ / 8),
            ‖f (uhpCoord (v, x + u))‖ := by
      ext x; dsimp [G, smul_eq_mul]; ring
    rw [memLp_iff, h2G, eLpNorm_const_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hmem_box.eLpNorm_lt_top
  have hint_dom : Integrable (fun x : ℝ ↦ (2 * G x) ^ p) volume := by
    have h1 := hmem_G.integrable_norm_rpow hpe0 hpetop
    rw [hp_real] at h1
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hGx : 0 ≤ G x := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
    dsimp only; rw [Real.norm_of_nonneg (mul_nonneg zero_le_two hGx)]
  have hslice_le_G : ∀ {y : ℝ}, y ∈ Set.Ioo (y₀ - y₀ / 8) (y₀ + y₀ / 8) → ∀ x : ℝ,
      ‖f (uhpCoord (y, x))‖ ≤ G x := by
    intro y hy x
    have hypos : 0 < y := by linarith [hy.1]
    have hbox := norm_le_disk_average_box hf.1 (y := y) (x := x) (r := y₀ / 8)
      (by positivity) (by linarith [hy.1])
    refine hbox.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hint_full := integrableOn_norm_uhpCoord_box hf.1 (by positivity : 0 < y₀ / 2)
      (b := 2 * y₀) (c := x - y₀ / 8) (d := x + y₀ / 8)
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_full
    have hsub : Set.Ioo (y - y₀ / 8) (y + y₀ / 8) ⊆ Set.Ioo (y₀ / 2) (2 * y₀) :=
      fun v hv ↦ ⟨by linarith [hv.1, hy.1], by linarith [hv.2, hy.2]⟩
    refine (setIntegral_mono_set hint_full.integral_prod_left
      (Filter.Eventually.of_forall fun _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_add_left_eq_self
        (fun u : ℝ ↦ (Set.Ioo (x - y₀ / 8) (x + y₀ / 8)).indicator
          (fun u ↦ ‖f (uhpCoord (v, u))‖) u) x]
    congr 1 with u; by_cases hu : u ∈ Set.Ioo (-y₀ / 8) (y₀ / 8)
    · have hu' : x + u ∈ Set.Ioo (x - y₀ / 8) (x + y₀ / 8) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
    · have hu' : x + u ∉ Set.Ioo (x - y₀ / 8) (x + y₀ / 8) :=
        fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  have hy₀_mem : y₀ ∈ Set.Ioo (y₀ - y₀ / 8) (y₀ + y₀ / 8) := ⟨by linarith, by linarith⟩
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (isOpen_Ioo.mem_nhds hy₀_mem))
  let seq : ℕ → ℝ → ℝ := fun n x ↦
    if n ≥ N then ‖f (uhpCoord (u n, x)) - f (uhpCoord (y₀, x))‖ ^ p else 0
  have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) volume := by
    intro n; dsimp [seq]; split_ifs with hn
    · have hyun : 0 < u n := by linarith [(hN n hn).1]
      exact (((aestronglyMeasurable_slice_local hf.1 hyun).sub
        (aestronglyMeasurable_slice_local hf.1 hy₀)).norm.aemeasurable.pow_const p)
        |>.aestronglyMeasurable
    · exact aestronglyMeasurable_zero
  have hseq_dom : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖seq n x‖ ≤ (2 * G x) ^ p := by
    intro n; refine Filter.Eventually.of_forall fun x ↦ ?_
    have hGx : 0 ≤ G x := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
    dsimp only [seq]; by_cases hn : n ≥ N
    · simp only [hn, ↓reduceIte, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      calc ‖f (uhpCoord (u n, x)) - f (uhpCoord (y₀, x))‖
          ≤ ‖f (uhpCoord (u n, x))‖ + ‖f (uhpCoord (y₀, x))‖ := norm_sub_le _ _
        _ ≤ G x + G x := add_le_add (hslice_le_G (hN n hn) x) (hslice_le_G hy₀_mem x)
        _ = 2 * G x := by ring
    · simp only [hn, ↓reduceIte, norm_zero]
      exact Real.rpow_nonneg (by positivity) p
  have hseq_pt : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ seq n x) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hc_u : Continuous (fun y : ℝ ↦ uhpCoord (y, x)) := by
      simp only [uhpCoord_def]; fun_prop
    have hc_f : ContinuousAt (fun y : ℝ ↦ f (uhpCoord (y, x))) y₀ :=
      ContinuousAt.comp (g := f) (f := fun y : ℝ ↦ uhpCoord (y, x)) (x := y₀)
        (hf.1.continuousOn.continuousAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
            (uhpCoord_mem_upperHalfPlaneSet (yx := (y₀, x)) hy₀)))
        (hc_u.continuousAt (x := y₀))
    have hlim : Tendsto (fun n : ℕ ↦ ‖f (uhpCoord (u n, x)) - f (uhpCoord (y₀, x))‖ ^ p)
        atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun n : ℕ ↦ ‖f (uhpCoord (u n, x)) - f (uhpCoord (y₀, x))‖)
          atTop (𝓝 0) := by
        simpa using (hc_f.tendsto.comp hu).sub_const (f (uhpCoord (y₀, x))) |>.norm
      simpa [Real.zero_rpow hp0.ne'] using hsub0.rpow_const (Or.inr hp0.le)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [seq, hn]
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, seq n x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ (2 * G x) ^ p)
      hseq_meas hint_dom hseq_dom hseq_pt
  have hpow_tend : Tendsto (fun n : ℕ ↦ (∫ x : ℝ, seq n x) ^ (1 / p)) atTop (𝓝 0) := by
    have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
    have hpow := hcont0.tendsto.comp hint_tend
    rwa [Real.zero_rpow (by positivity : (1 / p) ≠ 0)] at hpow
  refine hpow_tend.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hyun : 0 < u n := by linarith [(hN n hn).1]
  have hseq_eq : (fun x : ℝ ↦ seq n x) =
      fun x : ℝ ↦ ‖f (uhpCoord (u n, x)) - f (uhpCoord (y₀, x))‖ ^ p := by
    ext x; simp [seq, hn]
  have hint_n :
      Integrable (fun x : ℝ ↦ ‖f (uhpCoord (u n, x)) - f (uhpCoord (y₀, x))‖ ^ p) volume := by
    rw [← hseq_eq]; exact hint_dom.mono' (hseq_meas n) (hseq_dom n)
  have haes_sub : AEStronglyMeasurable
      (fun x : ℝ ↦ f (uhpCoord (u n, x)) - f (uhpCoord (y₀, x))) volume :=
    (aestronglyMeasurable_slice_local hf.1 hyun).sub (aestronglyMeasurable_slice_local hf.1 hy₀)
  dsimp only [Function.comp_apply]
  rw [hseq_eq, eLpNorm_toReal_eq_integral_rpow hp0 haes_sub hint_n]

/-- **Continuity of the horizontal $L^p$ slice norm (`prop:densityomega` (i), `l. 515`)**:
for $1 \le p, q < \infty$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $k \in \mathbb{R}$, and
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, $y \mapsto \|f(\cdot + iy)\|_{L^p(\mathbb{R})}$
is continuous on $(0, \infty)$. -/
theorem continuousOn_slice_eLpNorm {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f) :
    ContinuousOn
      (fun y : ℝ ↦
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume))
      (Set.Ioi 0) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pe) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ η hη
  have hy₀_pos : 0 < y₀ := Set.mem_Ioi.mp hy₀
  have htend := tendsto_slice_eLpNorm_sub_zero hΦ hp hq ε k hf hy₀_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (Metric.tendsto_nhds.mp htend η hη)
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  have hy_pos : 0 < y := Set.mem_Ioi.mp hy
  rw [Real.dist_eq, abs_lt]
  have h1 : eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume ≤
      eLpNorm (fun x : ℝ ↦ f (uhpCoord (y₀, x))) pe volume +
        eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x)) - f (uhpCoord (y₀, x))) pe volume := by
    have heq : (fun x : ℝ ↦ f (uhpCoord (y, x))) =
        (fun x : ℝ ↦ f (uhpCoord (y₀, x))) +
          (fun x : ℝ ↦ f (uhpCoord (y, x)) - f (uhpCoord (y₀, x))) := by ext x; simp
    rw [heq]
    exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
  have h2 : eLpNorm (fun x : ℝ ↦ f (uhpCoord (y₀, x))) pe volume ≤
      eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume +
        eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x)) - f (uhpCoord (y₀, x))) pe volume := by
    have heq : (fun x : ℝ ↦ f (uhpCoord (y₀, x))) =
        (fun x : ℝ ↦ f (uhpCoord (y, x))) -
          (fun x : ℝ ↦ f (uhpCoord (y, x)) - f (uhpCoord (y₀, x))) := by ext x; simp
    rw [heq]
    exact eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp)
  have hfin_y := slice_eLpNorm_lt_top hΦ hp hq ε k hf hy_pos
  have hfin_y₀ := slice_eLpNorm_lt_top hΦ hp hq ε k hf hy₀_pos
  have hfin_sub :
      eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x)) - f (uhpCoord (y₀, x))) pe volume < ∞ :=
    (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hfin_y, hfin_y₀⟩)
  have hsub_lt : ENNReal.toReal
      (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x)) - f (uhpCoord (y₀, x))) pe volume) < η := by
    have hb := hball (Metric.mem_ball.mpr hdist)
    simpa [dist_zero_right, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hb
  have htr1 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin_y₀, hfin_sub⟩).ne h1
  have htr2 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin_y, hfin_sub⟩).ne h2
  rw [ENNReal.toReal_add hfin_y₀.ne hfin_sub.ne] at htr1
  rw [ENNReal.toReal_add hfin_y.ne hfin_sub.ne] at htr2
  constructor <;> linarith

/-- **Vertical-shift invariance (`prop:densityomega` (ii), first part, `l. 516`)**:
for $\delta > 0$, $z \mapsto f(z + i\delta)$ belongs to $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
whenever $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
theorem memMixedBergman_verticalShift {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {δ : ℝ} (hδ : 0 < δ) :
    MemMixedBergman (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ f (z + (δ : ℂ) * Complex.I)) := by
  have hholo : DifferentiableOn ℂ (fun z : ℂ ↦ f (z + (δ : ℂ) * Complex.I))
      UpperHalfPlane.upperHalfPlaneSet :=
    hf.1.comp (differentiableOn_id.add (differentiableOn_const _))
      fun z hz ↦ by
        change 0 < (z + (δ : ℂ) * Complex.I).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        have hz0 : 0 < z.im := hz
        linarith
  refine memMixedBergman_of_eMixedUhNorm_lt_top hholo ?_
  have hanti := antitoneOn_slice_eLpNorm hΦ hα hp hq ε k hf
  have hle : eMixedUhNorm (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ f (z + (δ : ℂ) * Complex.I)) ≤
      eMixedUhNorm (omegaWeight Φ ε k) α p q f := by
    simp only [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def]
    refine eLpNorm_mono_eNorm_ae
      (aestronglyMeasurable_slice_eLpNorm hp
        (aestronglyMeasurable_uhpCoord_of_differentiableOn _ _ hholo)) ?_
    filter_upwards [ae_pos_uhpVerticalMeasure (omegaWeight Φ ε k) α] with y hy
    simp only [eNorm_eq_self]
    have hcoord : (fun x : ℝ ↦ f (uhpCoord (y, x) + (δ : ℂ) * Complex.I)) =
        fun x : ℝ ↦ f (uhpCoord (y + δ, x)) := by
      ext x; simp only [uhpCoord_def, Complex.ofReal_add]; ring
    rw [hcoord]
    exact hanti hy (by linarith : 0 < y + δ) (by linarith : y ≤ y + δ)
  exact hle.trans_lt (MeasureTheory.memProdLp_iff.mp hf.2).2

private lemma tendsto_eMixedUhNorm_sub_zero {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    (hF : ∀ {δ : ℝ}, 0 < δ → MemMixedBergman (omegaWeight Φ ε k) α p q (F δ))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdom : ∀ {δ y : ℝ}, 0 < δ → 0 < y →
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦ F δ (uhpCoord (y, x)) - f (uhpCoord (y, x)))
        (ENNReal.ofReal p) volume) ≤
      C * ENNReal.toReal (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume))
    (hpt : ∀ {y : ℝ}, 0 < y →
      Tendsto (fun δ : ℝ ↦
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦ F δ (uhpCoord (y, x)) - f (uhpCoord (y, x)))
          (ENNReal.ofReal p) volume)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ : ℝ ↦
      ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q (fun z ↦ F δ z - f z)))
      (𝓝[>] 0) (𝓝 0) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  let μ : Measure ℝ := uhpVerticalMeasure (omegaWeight Φ ε k) α
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hqe0 : qe ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqetop : qe ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : qe.toReal = q := ENNReal.toReal_ofReal hq0.le
  let dom : ℝ → ℝ := fun y ↦
    (C * ENNReal.toReal (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume)) ^ q
  have hint_dom : Integrable dom μ := by
    have h1 := (integrable_slice_eLpNorm_rpow hp hq0 ε k hf).const_mul (C ^ q)
    refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [dom]; rw [Real.mul_rpow hC0 ENNReal.toReal_nonneg]
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hu).2
  let seq : ℕ → ℝ → ℝ := fun n y ↦
    if n ≥ N then
      (ENNReal.toReal (eLpNorm (fun x : ℝ ↦
        F (u n) (uhpCoord (y, x)) - f (uhpCoord (y, x))) pe volume)) ^ q
    else 0
  have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) μ := by
    intro n; dsimp [seq]; split_ifs with hn
    · have hd := (hF (hN n hn)).1.sub hf.1
      exact ((ENNReal.measurable_toReal.comp_aemeasurable
        (aestronglyMeasurable_slice_eLpNorm hp
          (aestronglyMeasurable_uhpCoord_of_differentiableOn _ _ hd)).aemeasurable).pow_const q)
        |>.aestronglyMeasurable
    · exact aestronglyMeasurable_zero
  have hseq_dom : ∀ n : ℕ, ∀ᵐ y ∂μ, ‖seq n y‖ ≤ dom y := by
    intro n
    filter_upwards [ae_pos_uhpVerticalMeasure (omegaWeight Φ ε k) α] with y hy
    dsimp only [seq, dom]
    by_cases hn : n ≥ N
    · simp only [hn, ↓reduceIte, Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg q)]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hdom (hN n hn) hy) hq0.le
    · simp only [hn, ↓reduceIte, norm_zero]
      exact Real.rpow_nonneg (by positivity) q
  have hseq_pt : ∀ᵐ y ∂μ, Tendsto (fun n : ℕ ↦ seq n y) atTop (𝓝 0) := by
    filter_upwards [ae_pos_uhpVerticalMeasure (omegaWeight Φ ε k) α] with y hy
    have hpow0 := ((hpt hy).comp hu).rpow_const (Or.inr hq0.le)
    rw [Real.zero_rpow hq0.ne'] at hpow0
    refine hpow0.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [seq, pe, hn]
  have hint_tend : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, seq n y ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence dom hseq_meas hint_dom hseq_dom hseq_pt
  have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ (1 / q)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
  have hpow := hcont0.tendsto.comp hint_tend
  rw [Real.zero_rpow (by positivity : (1 / q) ≠ 0)] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hun : 0 < u n := hN n hn
  have hdiff : MemMixedBergman (omegaWeight Φ ε k) α p q (fun z ↦ F (u n) z - f z) :=
    ⟨(hF hun).1.sub hf.1, (hF hun).2.sub hf.2⟩
  dsimp only [Function.comp_apply]
  change (∫ y : ℝ, seq n y ∂μ) ^ (1 / q) = ENNReal.toReal
    (eLpNorm (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦
      F (u n) (uhpCoord (y, x)) - f (uhpCoord (y, x))) pe volume) qe μ)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqe0 hqetop
    (aestronglyMeasurable_slice_eLpNorm hp hdiff.2.aestronglyMeasurable), hq_real]
  have hae_inner :
      (fun y : ℝ ↦ ‖eLpNorm (fun x : ℝ ↦
        F (u n) (uhpCoord (y, x)) - f (uhpCoord (y, x))) pe volume‖ₑ ^ q) =ᵐ[μ]
        fun y : ℝ ↦ ENNReal.ofReal (seq n y) := by
    filter_upwards [ae_pos_uhpVerticalMeasure (omegaWeight Φ ε k) α] with y hy
    simp only [seq, hn, ↓reduceIte, eNorm_eq_self]
    have hfin : eLpNorm (fun x : ℝ ↦ F (u n) (uhpCoord (y, x)) - f (uhpCoord (y, x)))
        pe volume < ∞ := slice_eLpNorm_lt_top hΦ hp hq ε k hdiff hy
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le,
      ENNReal.ofReal_toReal hfin.ne]
  have hint_n : Integrable (seq n) μ := hint_dom.mono' (hseq_meas n) (hseq_dom n)
  have hnn_n : ∀ y : ℝ, 0 ≤ seq n y := fun y ↦ by
    dsimp only [seq]; by_cases hn : n ≥ N <;> simp [hn, Real.rpow_nonneg ENNReal.toReal_nonneg q]
  have hint_eq : (ENNReal.ofReal (∫ y : ℝ, seq n y ∂μ) ^ (1 / q)).toReal =
      (∫ y : ℝ, seq n y ∂μ) ^ (1 / q) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hnn_n) (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  rw [lintegral_congr_ae hae_inner,
    ← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall hnn_n), hint_eq]

/-- **Vertical-shift approximation (`prop:densityomega` (ii), `ll. 516–527`)**:
for $1 \le p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$,
$k \in \mathbb{R}$, and $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
$f(\cdot + i\delta) \to f$ in $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ as $\delta \to 0^+$. -/
theorem tendsto_verticalShift_mixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    Tendsto
      (fun δ : ℝ ↦
        if hδ : 0 < δ then (memMixedBergman_verticalShift hΦ hα hp hq ε k hf hδ).toMixedBergman
        else hf.toMixedBergman)
      (𝓝[>] 0) (𝓝 hf.toMixedBergman) := by
  have ht := tendsto_eMixedUhNorm_sub_zero hΦ hp hq ε k hf
    (F := fun δ z ↦ f (z + (δ : ℂ) * Complex.I))
    (fun hδ ↦ memMixedBergman_verticalShift hΦ hα hp hq ε k hf hδ)
    (C := 2) zero_le_two
    (fun {δ y} hδ hy ↦ by
      have hcoord : (fun x : ℝ ↦ f (uhpCoord (y, x) + (δ : ℂ) * Complex.I) -
          f (uhpCoord (y, x))) =
          fun x : ℝ ↦ f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)) := by
        ext x; simp only [uhpCoord_def, Complex.ofReal_add]; ring
      have hfin_y := slice_eLpNorm_lt_top hΦ hp hq ε k hf hy
      have hfin_yd := slice_eLpNorm_lt_top hΦ hp hq ε k hf (by linarith : 0 < y + δ)
      have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin_yd, hfin_y⟩).ne
        (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp))
      rw [ENNReal.toReal_add hfin_yd.ne hfin_y.ne] at htr
      change (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)))
        (ENNReal.ofReal p) volume).toReal ≤ _ at htr
      have hanti_r := ENNReal.toReal_mono hfin_y.ne
        (antitoneOn_slice_eLpNorm hΦ hα hp hq ε k hf hy (by linarith : 0 < y + δ)
          (by linarith : y ≤ y + δ))
      dsimp only at hanti_r
      rw [hcoord]; linarith)
    (fun {y} hy ↦ by
      have hadd : Tendsto (fun δ : ℝ ↦ y + δ) (𝓝[>] 0) (𝓝 y) := by
        have hc : Tendsto (fun δ : ℝ ↦ y + δ) (𝓝 (0 : ℝ)) (𝓝 (y + 0)) :=
          (continuous_const_add y).continuousAt.tendsto
        simpa using hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine ((tendsto_slice_eLpNorm_sub_zero hΦ hp hq ε k hf hy).comp hadd).congr fun δ ↦ ?_
      dsimp only [Function.comp_apply]; congr 2 with x
      simp only [uhpCoord_def, Complex.ofReal_add]; ring)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  simp only [dite_eq_left_of_eq_true (eq_true hδ), dist_eq_norm,
    norm_toMixedBergman_sub (memMixedBergman_verticalShift hΦ hα hp hq ε k hf hδ) hf]
  exact (Real.norm_of_nonneg ENNReal.toReal_nonneg).le

end VerticalShiftDensity

/-! ### 2. Density of Unweighted Space $A^{p,q}_\alpha(\mathbb{C}_+)$ (`prop:densitypqrho`) -/

section UnweightedDensity

/-- Damping factor $g_\delta(z) = (1 - i\delta z)^{-m}$ used in `prop:densitypqrho` (`l. 534`). -/
def dampingFactor (δ : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (((1 : ℂ) - (δ : ℂ) * Complex.I * z) ^ m)⁻¹

theorem dampingFactor_def (δ : ℝ) (m : ℕ) (z : ℂ) :
    dampingFactor δ m z = (((1 : ℂ) - (δ : ℂ) * Complex.I * z) ^ m)⁻¹ := rfl

private lemma re_one_sub_mul_I_uhpCoord (δ y x : ℝ) :
    ((1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)).re = 1 + δ * y := by
  simp [uhpCoord_def]

private lemma im_one_sub_mul_I_uhpCoord (δ y x : ℝ) :
    ((1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)).im = -(δ * x) := by
  simp [uhpCoord_def]

private lemma one_add_mul_le_norm_one_sub (δ y x : ℝ) :
    1 + δ * y ≤ ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ := by
  rw [← re_one_sub_mul_I_uhpCoord δ y x]
  exact Complex.re_le_norm _

private lemma one_add_mul_abs_le_two_norm_one_sub {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) (x : ℝ) :
    1 + δ * |x| ≤ 2 * ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ := by
  have hre := one_add_mul_le_norm_one_sub δ y x
  have him : δ * |x| ≤ ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ := by
    have h1 := Complex.abs_im_le_norm ((1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x))
    rw [im_one_sub_mul_I_uhpCoord, abs_neg, abs_mul, abs_of_nonneg hδ] at h1
    exact h1
  have hdy : 0 ≤ δ * y := mul_nonneg hδ hy
  linarith

private lemma differentiableOn_dampingFactor {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    DifferentiableOn ℂ (dampingFactor δ m) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have hne : ((1 : ℂ) - (δ : ℂ) * Complex.I * z) ^ m ≠ 0 := by
    refine pow_ne_zero m fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_sub,
      Complex.zero_re] at hre
    have hz0 : 0 < z.im := hz
    nlinarith
  exact (((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_const ((δ : ℂ) * Complex.I)).mul differentiableAt_id)).pow m).inv hne
    |>.differentiableWithinAt

private lemma norm_dampingFactor_le_one {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) (x : ℝ) (m : ℕ) :
    ‖dampingFactor δ m (uhpCoord (y, x))‖ ≤ 1 := by
  rw [dampingFactor_def, norm_inv, norm_pow]
  have h1 : 1 ≤ ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ := by
    have := one_add_mul_le_norm_one_sub δ y x
    nlinarith
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

private lemma norm_dampingFactor_le {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) (x : ℝ)
    {m : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ)) :
    ‖dampingFactor δ m (uhpCoord (y, x))‖ ≤
      (2 : ℝ) ^ s * (1 + δ * y) ^ (-((m : ℝ) - s)) * (1 + δ * |x|) ^ (-s) := by
  rw [dampingFactor_def, norm_inv, norm_pow]
  have h1y : 0 < 1 + δ * y := by nlinarith
  have h1x : 0 < 1 + δ * |x| := by positivity
  have hge_y := one_add_mul_le_norm_one_sub δ y x
  have hge_x := one_add_mul_abs_le_two_norm_one_sub hδ hy x
  have hnorm_pos : 0 < ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ :=
    lt_of_lt_of_le h1y hge_y
  have hms : 0 ≤ (m : ℝ) - s := sub_nonneg.mpr hsm
  have h1 : (1 + δ * y) ^ ((m : ℝ) - s) ≤
      ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ ((m : ℝ) - s) :=
    Real.rpow_le_rpow h1y.le hge_y hms
  have h2_in : (1 / 2) * (1 + δ * |x|) ≤
      ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ := by linarith
  have h2 : (2 : ℝ) ^ (-s) * (1 + δ * |x|) ^ s ≤
      ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ s := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h2_in hs0)
    rw [Real.mul_rpow (by norm_num) h1x.le, one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two]
  have hpow_ge : (2 : ℝ) ^ (-s) * ((1 + δ * y) ^ ((m : ℝ) - s) * (1 + δ * |x|) ^ s) ≤
      ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ m := by
    have hm_r : (‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ m : ℝ) =
        ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ ((m : ℝ) - s) *
          ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ s := by
      rw [← Real.rpow_add hnorm_pos, sub_add_cancel, Real.rpow_natCast]
    rw [hm_r]
    calc (2 : ℝ) ^ (-s) * ((1 + δ * y) ^ ((m : ℝ) - s) * (1 + δ * |x|) ^ s)
        = (1 + δ * y) ^ ((m : ℝ) - s) * ((2 : ℝ) ^ (-s) * (1 + δ * |x|) ^ s) := by ring
      _ ≤ ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ ((m : ℝ) - s) *
            ‖(1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)‖ ^ s :=
          mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hnorm_pos.le _)
  have hpos_lhs : 0 < (2 : ℝ) ^ (-s) * ((1 + δ * y) ^ ((m : ℝ) - s) * (1 + δ * |x|) ^ s) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two (-s))
      (mul_pos (Real.rpow_pos_of_pos h1y _) (Real.rpow_pos_of_pos h1x _))
  refine (inv_anti₀ hpos_lhs hpow_ge).trans_eq ?_
  rw [mul_inv, Real.rpow_neg zero_le_two, inv_inv, mul_inv,
    ← Real.rpow_neg h1y.le, ← Real.rpow_neg h1x.le]
  ring

private lemma integrable_one_add_mul_abs_rpow {δ s : ℝ} (hδ : 0 < δ) (hs : 1 < s) :
    Integrable (fun x : ℝ ↦ (1 + δ * |x|) ^ (-s)) volume := by
  have hint_pos : IntegrableOn (fun x : ℝ ↦ (1 + δ * x) ^ (-s)) (Set.Ioi 0) := by
    have hbase : IntegrableOn
        (fun x : ℝ ↦ δ ^ (-s) * (x ^ (0 : ℝ) / (δ⁻¹ + x) ^ (1 + (s - 1) + 0))) (Set.Ioi 0) :=
      (integrableOn_rpow_div_add_rpow_Ioi (α := s - 1) (β := 0)
        (by linarith) (by norm_num) (inv_pos.mpr hδ)).const_mul (δ ^ (-s))
    refine hbase.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have h1x : 0 < 1 + δ * x := by positivity
    simp only [Real.rpow_zero, one_div, show 1 + (s - 1) + 0 = s by ring]
    rw [show δ⁻¹ + x = δ⁻¹ * (1 + δ * x) by field_simp [hδ.ne'],
      Real.mul_rpow (inv_nonneg.mpr hδ.le) h1x.le, mul_inv_rev,
      mul_comm (((1 + δ * x) ^ s)⁻¹), Real.inv_rpow hδ.le, inv_inv,
      ← mul_assoc, ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul,
      ← Real.rpow_neg h1x.le]
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ (1 + δ * |x|) ^ (-s)) (Set.Ioi 0) :=
    hint_pos.congr_fun (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hint_Iic : IntegrableOn (fun x : ℝ ↦ (1 + δ * |x|) ^ (-s)) (Set.Iic 0) := by
    have heneg : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Set.Ioi (0 : ℝ))) =
        volume.restrict (Set.Iio (0 : ℝ)) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
      rw [← hpre, ← Measure.restrict_map heneg.measurable measurableSet_Iio,
        (Measure.measurePreserving_neg volume).map_eq]
    have hIio : IntegrableOn (fun x : ℝ ↦ (1 + δ * |x|) ^ (-s)) (Set.Iio 0) := by
      have haes : AEStronglyMeasurable (fun x : ℝ ↦ (1 + δ * |x|) ^ (-s))
          (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        ((continuous_const.add (continuous_const.mul continuous_abs)).rpow_const fun x ↦
          Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ.le (abs_nonneg x))).ne')
          |>.aestronglyMeasurable
      rw [IntegrableOn, ← hmap, integrable_map_measure haes heneg.measurable.aemeasurable]
      refine hint_pos.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.comp_apply]; rw [abs_neg, abs_of_pos hx]
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_Iic.union hint_Ioi

private lemma integrableOn_rpow_mul_one_add_mul_rpow_Ioi {δ α s : ℝ}
    (hδ : 0 < δ) (hα : -1 < α) (hs : 1 + α < s) :
    IntegrableOn (fun y : ℝ ↦ y ^ α * (1 + δ * y) ^ (-s)) (Set.Ioi 0) := by
  have hbase : IntegrableOn
      (fun y : ℝ ↦ δ ^ (-s) * (y ^ α / (δ⁻¹ + y) ^ (1 + (s - (1 + α)) + α))) (Set.Ioi 0) :=
    (integrableOn_rpow_div_add_rpow_Ioi (α := s - (1 + α)) (β := α)
      (by linarith) hα (inv_pos.mpr hδ)).const_mul (δ ^ (-s))
  refine hbase.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  have h1y : 0 < 1 + δ * y := by positivity
  have hdy : 0 < δ⁻¹ + y := by positivity
  simp only [show 1 + (s - (1 + α)) + α = s by ring]
  rw [div_eq_mul_inv (y ^ α), ← Real.rpow_neg hdy.le,
    show δ⁻¹ + y = δ⁻¹ * (1 + δ * y) by field_simp [hδ.ne'],
    Real.mul_rpow (inv_nonneg.mpr hδ.le) h1y.le, Real.inv_rpow hδ.le,
    mul_left_comm (y ^ α),
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hδ (-s)).ne']

/-- For $m > 1/p + (1 + \alpha)/q + 1$ and $\delta > 0$, $g_\delta(z) = (1 - i\delta z)^{-m}$
belongs to the unweighted mixed-norm Bergman space $A^{p,q}_\alpha(\mathbb{C}_+)$ (`l. 534`). -/
theorem memMixedBergman_dampingFactor {α p q δ : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hδ : 0 < δ) {m : ℕ} (hm : 1 / p + (1 + α) / q + 1 < (m : ℝ)) :
    MemMixedBergman (fun _ ↦ 1) α p q (dampingFactor δ m) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let s : ℝ := 1 / p + 1 / 2
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hsp : 1 < s * p := by
    have : s * p = 1 + p / 2 := by dsimp [s]; field_simp [hp0.ne']
    linarith
  have hms : s ≤ (m : ℝ) := by
    have : 0 < (1 + α) / q := div_pos (by linarith) hq0
    dsimp [s]; linarith
  refine memMixedBergman_of_eMixedUhNorm_lt_top (differentiableOn_dampingFactor hδ m) ?_
  have hint_x := integrable_one_add_mul_abs_rpow hδ hsp
  let Cx : ℝ := (2 : ℝ) ^ s * (∫ x : ℝ, (1 + δ * |x|) ^ (-(s * p))) ^ (1 / p)
  have hCx_nn : 0 ≤ Cx := mul_nonneg (Real.rpow_nonneg zero_le_two s)
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg
      (add_nonneg zero_le_one (mul_nonneg hδ.le (abs_nonneg x))) _) _)
  have hslice_x : ∀ {y : ℝ}, 0 < y →
      eLpNorm (fun x : ℝ ↦ dampingFactor δ m (uhpCoord (y, x))) pe volume ≤
        ENNReal.ofReal (Cx * (1 + δ * y) ^ (-((m : ℝ) - s))) := by
    intro y hy
    have h1y : 0 < 1 + δ * y := by positivity
    let c : ℝ := (2 : ℝ) ^ s * (1 + δ * y) ^ (-((m : ℝ) - s))
    have hc_nn : 0 ≤ c := mul_nonneg (Real.rpow_nonneg zero_le_two s) (Real.rpow_nonneg h1y.le _)
    have hpt : ∀ x : ℝ, ‖dampingFactor δ m (uhpCoord (y, x))‖ₑ ≤
        ‖c * (1 + δ * |x|) ^ (-s)‖ₑ := by
      intro x
      have hrhs_nn : 0 ≤ c * (1 + δ * |x|) ^ (-s) := mul_nonneg hc_nn (Real.rpow_nonneg
        (add_nonneg zero_le_one (mul_nonneg hδ.le (abs_nonneg x))) _)
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hrhs_nn]
      exact ENNReal.ofReal_le_ofReal (norm_dampingFactor_le hδ.le hy.le x hs0.le hms)
    refine (eLpNorm_mono_eNorm_ae
      (aestronglyMeasurable_slice_local (differentiableOn_dampingFactor hδ m) hy)
      (Filter.Eventually.of_forall hpt)).trans ?_
    have hint_cp : Integrable (fun x : ℝ ↦ ‖c * (1 + δ * |x|) ^ (-s)‖ ^ p) volume := by
      refine (hint_x.const_mul (c ^ p)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      have h1x : 0 < 1 + δ * |x| :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ.le (abs_nonneg x))
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg h1x.le _)),
        Real.mul_rpow hc_nn (Real.rpow_nonneg h1x.le _), ← Real.rpow_mul h1x.le]
      ring_nf
    have haes_rhs : AEStronglyMeasurable (fun x : ℝ ↦ c * (1 + δ * |x|) ^ (-s)) volume :=
      (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_abs)).rpow_const
        fun x ↦ Or.inl
          (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ.le (abs_nonneg x))).ne'))
        |>.aestronglyMeasurable
    have hfin_rhs := eLpNorm_lt_top_of_rpow_integrable_local hp0 haes_rhs hint_cp
    rw [← ENNReal.ofReal_toReal hfin_rhs.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [eLpNorm_toReal_eq_integral_rpow hp0 haes_rhs hint_cp]
    have hint_eq : (∫ x : ℝ, ‖c * (1 + δ * |x|) ^ (-s)‖ ^ p) =
        c ^ p * ∫ x : ℝ, (1 + δ * |x|) ^ (-(s * p)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have h1x : 0 < 1 + δ * |x| :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ.le (abs_nonneg x))
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg h1x.le _)),
        Real.mul_rpow hc_nn (Real.rpow_nonneg h1x.le _), ← Real.rpow_mul h1x.le]
      ring_nf
    rw [hint_eq, Real.mul_rpow (Real.rpow_nonneg hc_nn p)
      (integral_nonneg fun x ↦ Real.rpow_nonneg
        (add_nonneg zero_le_one (mul_nonneg hδ.le (abs_nonneg x))) (-(s * p))),
      ← Real.rpow_mul hc_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    dsimp [c, Cx]; ring_nf; exact le_rfl
  have hexp_q : 1 + α < ((m : ℝ) - s) * q := by
    have : 1 / p + (1 + α) / q + 1 / 2 < (m : ℝ) := by linarith
    have : (1 + α) / q < (m : ℝ) - s := by dsimp [s]; linarith
    exact (div_lt_iff₀ hq0).mp this
  have hint_y := integrableOn_rpow_mul_one_add_mul_rpow_Ioi hδ hα hexp_q
  rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def]
  let Rhs : ℝ → ℝ := fun y ↦ Cx * (1 + δ * max y 0) ^ (-((m : ℝ) - s))
  have hdom_v : ∀ᵐ y ∂uhpVerticalMeasure (fun _ ↦ 1) α,
      ‖eLpNorm (fun x : ℝ ↦ dampingFactor δ m (uhpCoord (y, x))) pe volume‖ₑ ≤ ‖Rhs y‖ₑ := by
    filter_upwards [ae_pos_uhpVerticalMeasure (fun _ ↦ 1) α] with y hy
    simp only [eNorm_eq_self, Rhs, max_eq_left hy.le]
    rw [← ofReal_norm, Real.norm_of_nonneg
      (mul_nonneg hCx_nn (Real.rpow_nonneg (by positivity : 0 ≤ 1 + δ * y) _))]
    exact hslice_x hy
  refine (eLpNorm_mono_eNorm_ae
    (aestronglyMeasurable_slice_eLpNorm hp
      (aestronglyMeasurable_uhpCoord_of_differentiableOn _ _ (differentiableOn_dampingFactor hδ m)))
    hdom_v).trans_lt ?_
  have hcont_rhs : Continuous Rhs :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul
      (continuous_id.max continuous_const))).rpow_const fun y ↦ Or.inl
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ.le (le_max_right y 0))).ne')
  have hint_rhs : Integrable (fun y : ℝ ↦ ‖Rhs y‖ ^ q) (uhpVerticalMeasure (fun _ ↦ 1) α) := by
    rw [uhpVerticalMeasure_def]
    refine (integrable_withDensity_iff
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const α)))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
    have hint_yc :
        IntegrableOn (fun y : ℝ ↦ Cx ^ q * (y ^ α * (1 + δ * y) ^ (-(((m : ℝ) - s) * q))))
          (Set.Ioi 0) := hint_y.const_mul (Cx ^ q)
    refine hint_yc.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp [Rhs]
    have h1y : 0 < 1 + δ * y := by positivity
    rw [max_eq_left hy.le, ENNReal.toReal_ofReal (by positivity), one_mul,
      abs_of_nonneg (mul_nonneg hCx_nn (Real.rpow_nonneg h1y.le _)),
      Real.mul_rpow hCx_nn (Real.rpow_nonneg h1y.le _),
      ← Real.rpow_mul h1y.le]
    ring
  exact eLpNorm_lt_top_of_rpow_integrable_local hq0 hcont_rhs.aestronglyMeasurable hint_rhs

private lemma exists_bound_verticalShift_of_neg_rpow {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) {k : ℝ} (hk : 0 < k)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε (-k)) α p q f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y x : ℝ), 0 < y →
      ‖f (uhpCoord (y, x) + (δ : ℂ) * Complex.I)‖ ≤ M := by
  obtain ⟨C, hC0, hpt⟩ := exists_pointwise_bound_mixedBergman hΦ hp hq ε (-k) hf
  obtain ⟨Cw0, _, hlog⟩ := weightOmega_le_one_add_posLog hΦ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let γ : ℝ := (1 + α) / q + 1 / p
  have hγ : 0 < γ := add_pos (div_pos (by linarith) hq0) (one_div_pos.mpr hp0)
  let s : ℝ := γ / (2 * (k / q + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  let B : ℝ := Cw0 * (1 + max (Real.log δ⁻¹) 0 + 1 / s)
  let A : ℝ := B * max 1 (δ ^ (-s))
  have hCw0_1 : 1 ≤ Cw0 := by
    have := hlog (false, false) 1 zero_lt_one
    simpa [weightOmega_apply] using this
  have hB1 : 1 ≤ B := by
    have : 0 ≤ max (Real.log δ⁻¹) 0 := le_max_right _ _
    have : 0 ≤ 1 / s := by positivity
    dsimp [B]; nlinarith
  have hApos : 0 < A :=
    mul_pos (zero_lt_one.trans_le hB1) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let M : ℝ := C * A ^ (k / q) * (δ ^ (-γ / 2) + δ ^ (-γ))
  refine ⟨M, by positivity, fun y x hy ↦ ?_⟩
  have hyd : 0 < y + δ := by linarith
  have hcoord : uhpCoord (y, x) + (δ : ℂ) * Complex.I = uhpCoord (y + δ, x) := by
    simp only [uhpCoord_def, Complex.ofReal_add]; ring
  rw [hcoord]
  have hw_le : weightOmega Φ ε (y + δ) ≤ A * (y + δ) ^ s := by
    have h1 := hlog ε (y + δ) hyd
    have hinv_le : max (Real.log (y + δ)⁻¹) 0 ≤ max (Real.log δ⁻¹) 0 :=
      max_le_max_right 0 (Real.log_le_log (inv_pos.mpr hyd) (inv_anti₀ hδ (by linarith)))
    have hlog_le : max (Real.log (y + δ)) 0 ≤ (y + δ) ^ s / s := by
      refine max_le ?_ (by positivity)
      refine (le_div_iff₀' hs).mpr ?_; rw [← Real.log_rpow hyd s]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hyd s)).trans (by linarith)
    rcases le_or_gt 1 (y + δ) with hyd1 | hyd1
    · have hy_s1 : 1 ≤ (y + δ) ^ s := Real.one_le_rpow hyd1 hs.le
      calc weightOmega Φ ε (y + δ)
          ≤ Cw0 * (1 + max (Real.log (y + δ)⁻¹) 0 + max (Real.log (y + δ)) 0) := h1
        _ ≤ Cw0 * (1 + max (Real.log δ⁻¹) 0 + (y + δ) ^ s / s) := by gcongr
        _ ≤ Cw0 * ((1 + max (Real.log δ⁻¹) 0) * (y + δ) ^ s + (y + δ) ^ s / s) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity [le_max_right (Real.log δ⁻¹) 0]) hy_s1
        _ = B * (y + δ) ^ s := by dsimp [B]; ring
        _ ≤ A * (y + δ) ^ s := by
            dsimp [A]
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (zero_le_one.trans hB1) (le_max_left _ _))
              (Real.rpow_nonneg hyd.le s)
    · have hlog_neg : max (Real.log (y + δ)) 0 = 0 :=
        max_eq_right (Real.log_nonpos hyd.le hyd1.le)
      have hys_ge : 1 ≤ max 1 (δ ^ (-s)) * (y + δ) ^ s := by
        calc (1 : ℝ) = δ ^ (-s) * δ ^ s := by
              rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
          _ ≤ max 1 (δ ^ (-s)) * (y + δ) ^ s :=
              mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hδ.le (by linarith) hs.le)
                (Real.rpow_nonneg hδ.le s) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
      calc weightOmega Φ ε (y + δ)
          ≤ Cw0 * (1 + max (Real.log (y + δ)⁻¹) 0 + max (Real.log (y + δ)) 0) := h1
        _ = Cw0 * (1 + max (Real.log (y + δ)⁻¹) 0) := by rw [hlog_neg, add_zero]
        _ ≤ B := by
            have : max (Real.log (y + δ)⁻¹) 0 ≤ max (Real.log δ⁻¹) 0 := hinv_le
            have : 0 ≤ 1 / s := by positivity
            dsimp [B]; nlinarith
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * (max 1 (δ ^ (-s)) * (y + δ) ^ s) :=
            mul_le_mul_of_nonneg_left hys_ge (zero_le_one.trans hB1)
        _ = A * (y + δ) ^ s := by dsimp [A]; ring
  have hkq_nn : 0 ≤ k / q := div_nonneg hk.le hq0.le
  have hexp : s * (k / q) ≤ γ / 2 := by
    dsimp [s]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    have : k / q ≤ k / q + 1 := by linarith
    nlinarith
  have hprod_le : (weightOmega Φ ε (y + δ)) ^ (k / q) * (y + δ) ^ (-(1 + α) / q - 1 / p) ≤
      A ^ (k / q) * (δ ^ (-γ / 2) + δ ^ (-γ)) := by
    rw [show -(1 + α) / q - 1 / p = -γ by dsimp [γ]; ring]
    have h1 := Real.rpow_le_rpow (weightOmega_pos Φ ε (y + δ)).le hw_le hkq_nn
    rw [Real.mul_rpow hApos.le (Real.rpow_nonneg hyd.le s), ← Real.rpow_mul hyd.le] at h1
    rcases le_or_gt 1 (y + δ) with hyd1 | hyd1
    · have h2 : (y + δ) ^ (s * (k / q)) ≤ (y + δ) ^ (γ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hyd1 hexp
      have h3 : (y + δ) ^ (γ / 2) * (y + δ) ^ (-γ) = (y + δ) ^ (-γ / 2) := by
        rw [← Real.rpow_add hyd]; congr 1; ring
      have h4 : (y + δ) ^ (-γ / 2) ≤ δ ^ (-γ / 2) + δ ^ (-γ) := by
        have hle := Real.rpow_le_rpow_of_nonpos hδ (by linarith : δ ≤ y + δ)
          (by linarith : -γ / 2 ≤ 0)
        linarith [hle, Real.rpow_pos_of_pos hδ (-γ)]
      calc (weightOmega Φ ε (y + δ)) ^ (k / q) * (y + δ) ^ (-γ)
          ≤ (A ^ (k / q) * (y + δ) ^ (s * (k / q))) * (y + δ) ^ (-γ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hyd.le _)
        _ ≤ (A ^ (k / q) * (y + δ) ^ (γ / 2)) * (y + δ) ^ (-γ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hApos.le _))
              (Real.rpow_nonneg hyd.le _)
        _ = A ^ (k / q) * ((y + δ) ^ (γ / 2) * (y + δ) ^ (-γ)) := by ring
        _ = A ^ (k / q) * (y + δ) ^ (-γ / 2) := by rw [h3]
        _ ≤ A ^ (k / q) * (δ ^ (-γ / 2) + δ ^ (-γ)) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hApos.le _)
    · have h2 : (y + δ) ^ (s * (k / q)) ≤ 1 :=
        Real.rpow_le_one hyd.le hyd1.le (mul_nonneg hs.le hkq_nn)
      have h3 : (y + δ) ^ (-γ) ≤ δ ^ (-γ / 2) + δ ^ (-γ) := by
        linarith [Real.rpow_le_rpow_of_nonpos hδ (by linarith : δ ≤ y + δ) (by linarith : -γ ≤ 0),
          Real.rpow_pos_of_pos hδ (-γ / 2)]
      calc (weightOmega Φ ε (y + δ)) ^ (k / q) * (y + δ) ^ (-γ)
          ≤ (A ^ (k / q) * (y + δ) ^ (s * (k / q))) * (y + δ) ^ (-γ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hyd.le _)
        _ ≤ (A ^ (k / q) * 1) * (y + δ) ^ (-γ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hApos.le _))
              (Real.rpow_nonneg hyd.le _)
        _ = A ^ (k / q) * (y + δ) ^ (-γ) := by ring
        _ ≤ A ^ (k / q) * (δ ^ (-γ / 2) + δ ^ (-γ)) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hApos.le _)
  refine (hpt (y := y + δ) (x := x) hyd).trans ?_
  rw [show -(-k) / q = k / q by ring]
  calc C * ((weightOmega Φ ε (y + δ)) ^ (k / q) * (y + δ) ^ (-(1 + α) / q - 1 / p))
      ≤ C * (A ^ (k / q) * (δ ^ (-γ / 2) + δ ^ (-γ))) :=
        mul_le_mul_of_nonneg_left hprod_le hC0
    _ = M := by dsimp [M]; ring

/-- For $f \in A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$ ($k > 0$), $\delta > 0$, and
$m > 1/p + (1 + \alpha)/q + 1$, the damped shift
$F^{(\delta)}(z) = (1 - i\delta z)^{-m} f(z + i\delta)$ lies in the unweighted space
$A^{p,q}_\alpha(\mathbb{C}_+)$ (`ll. 536–538`). -/
theorem memMixedBergman_dampedShift_unweighted {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) {k : ℝ} (hk : 0 < k)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε (-k)) α p q f)
    {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 / p + (1 + α) / q + 1 < (m : ℝ)) :
    MemMixedBergman (fun _ ↦ 1) α p q
      (fun z : ℂ ↦ dampingFactor δ m z * f (z + (δ : ℂ) * Complex.I)) := by
  have hdamp := memMixedBergman_dampingFactor hα hp hq hδ hm
  have hshift := memMixedBergman_verticalShift hΦ hα hp hq ε (-k) hf hδ
  refine memMixedBergman_of_eMixedUhNorm_lt_top (hdamp.1.mul hshift.1) ?_
  obtain ⟨M, hM0, hM⟩ := exists_bound_verticalShift_of_neg_rpow hΦ hα hp hq ε hk hf hδ
  have hMe : ‖(M : ℂ)‖ₑ = ENNReal.ofReal M := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM0]
  have hle : eMixedUhNorm (fun _ ↦ 1) α p q
      (fun z : ℂ ↦ dampingFactor δ m z * f (z + (δ : ℂ) * Complex.I)) ≤
      ENNReal.ofReal M * eMixedUhNorm (fun _ ↦ 1) α p q (dampingFactor δ m) := by
    simp only [eMixedUhNorm_def]
    refine (MeasureTheory.eProdLpNorm_mono_enorm_ae
      (aestronglyMeasurable_uhpCoord_of_differentiableOn _ _ (hdamp.1.mul hshift.1)) ?_).trans
      (MeasureTheory.eProdLpNorm_const_smul_le (M : ℂ) hdamp.2.aestronglyMeasurable
        (ENNReal.ofReal q) (ENNReal.ofReal p) |>.trans_eq (by rw [hMe]))
    filter_upwards [ae_pos_uhpVerticalMeasure_prod (fun _ ↦ 1) α] with ⟨y, x⟩ hy
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, eNorm_mul, hMe]
    rw [mul_comm (ENNReal.ofReal M)]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : 0 ≤ ‖dampingFactor δ m (uhpCoord (y, x))‖ₑ)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM y x hy)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (MeasureTheory.memProdLp_iff.mp hdamp.2).2)

/-- For $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ ($k \in \mathbb{R}$), $\delta > 0$, and
$m \in \mathbb{N}$, $F^{(\delta)}(z) = (1 - i\delta z)^{-m} f(z + i\delta)$ lies in
$A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ (`l. 537`). -/
theorem memMixedBergman_dampedShift_weighted {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    MemMixedBergman (omegaWeight Φ ε k) α p q
      (fun z : ℂ ↦ dampingFactor δ m z * f (z + (δ : ℂ) * Complex.I)) := by
  have hshift := memMixedBergman_verticalShift hΦ hα hp hq ε k hf hδ
  refine memMixedBergman_of_eMixedUhNorm_lt_top
    ((differentiableOn_dampingFactor hδ m).mul hshift.1) ?_
  have hle : eMixedUhNorm (omegaWeight Φ ε k) α p q
      (fun z : ℂ ↦ dampingFactor δ m z * f (z + (δ : ℂ) * Complex.I)) ≤
      eMixedUhNorm (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ f (z + (δ : ℂ) * Complex.I)) := by
    simp only [eMixedUhNorm_def]
    refine MeasureTheory.eProdLpNorm_mono_enorm_ae
      (aestronglyMeasurable_uhpCoord_of_differentiableOn _ _
        ((differentiableOn_dampingFactor hδ m).mul hshift.1)) ?_
    filter_upwards [ae_pos_uhpVerticalMeasure_prod (omegaWeight Φ ε k) α] with ⟨y, x⟩ hy
    simp only [eNorm_mul]
    exact mul_le_of_le_one_left bot_le (by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (norm_dampingFactor_le_one hδ.le hy.le x m))
  exact hle.trans_lt (MeasureTheory.memProdLp_iff.mp hshift.2).2

private lemma tendsto_slice_eLpNorm_dampingFactor_sub_zero {Φ : ℝ → ℝ}
    (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f) (m : ℕ)
    {y : ℝ} (hy : 0 < y) :
    Tendsto
      (fun δ : ℝ ↦
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦
          (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x)))
          (ENNReal.ofReal p) volume))
      (𝓝[>] 0) (𝓝 0) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin_y := slice_eLpNorm_lt_top hΦ hp hq ε k hf hy
  have hint_x : Integrable (fun x : ℝ ↦ (2 * ‖f (uhpCoord (y, x))‖) ^ p) volume := by
    have hmem_x : MemLp (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume := by
      rw [memLp_iff]; exact hfin_y
    have h1 := (hmem_x.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).const_mul ((2 : ℝ) ^ p)
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.mul_rpow zero_le_two (norm_nonneg _)]
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have hu0 : Tendsto u atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hu).1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hu).2
  let seq_x : ℕ → ℝ → ℝ := fun n x ↦
    if n ≥ N then
      ‖(dampingFactor (u n) m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))‖ ^ p
    else 0
  have hseq_x_meas : ∀ n : ℕ, AEStronglyMeasurable (seq_x n) volume := by
    intro n; dsimp [seq_x]; split_ifs with hn
    · have hdamp_diff : DifferentiableOn ℂ
          (fun z : ℂ ↦ (dampingFactor (u n) m z - 1) * f z)
          UpperHalfPlane.upperHalfPlaneSet :=
        ((differentiableOn_dampingFactor (hN n hn) m).sub (differentiableOn_const 1)).mul hf.1
      exact ((aestronglyMeasurable_slice_local hdamp_diff hy).norm.aemeasurable.pow_const p)
        |>.aestronglyMeasurable
    · exact aestronglyMeasurable_zero
  have hseq_x_dom : ∀ n : ℕ, ∀ᵐ x ∂volume,
      ‖seq_x n x‖ ≤ (2 * ‖f (uhpCoord (y, x))‖) ^ p := by
    intro n; refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp [seq_x]; split_ifs with hn
    · rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖dampingFactor (u n) m (uhpCoord (y, x)) - 1‖
          ≤ ‖dampingFactor (u n) m (uhpCoord (y, x))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_dampingFactor_le_one (hN n hn).le hy.le x m) (by simp)
        _ = 2 := by norm_num
    · rw [abs_zero]; exact Real.rpow_nonneg (by positivity) p
  have hseq_x_pt : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ seq_x n x) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hd0 : Tendsto (fun n : ℕ ↦ dampingFactor (u n) m (uhpCoord (y, x))) atTop (𝓝 1) := by
      have hc : ContinuousAt
          (fun δ : ℝ ↦ ((1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)) ^ m) 0 :=
        ((continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).mul
          continuous_const)).pow m).continuousAt
      have h1 : Tendsto (fun δ : ℝ ↦ ((1 : ℂ) - (δ : ℂ) * Complex.I * uhpCoord (y, x)) ^ m)
          (𝓝 0) (𝓝 1) := by simpa using hc.tendsto
      simpa [dampingFactor_def] using (h1.comp hu0).inv₀ one_ne_zero
    have hlim : Tendsto
        (fun n : ℕ ↦
          ‖(dampingFactor (u n) m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))‖ ^ p)
        atTop (𝓝 0) := by
      have hsub0 : Tendsto
          (fun n : ℕ ↦
            ‖(dampingFactor (u n) m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))‖)
          atTop (𝓝 0) := by
        simpa using ((hd0.sub_const (1 : ℂ)).mul_const (f (uhpCoord (y, x)))).norm
      have hpow0 := hsub0.rpow_const (Or.inr hp0.le)
      rwa [Real.zero_rpow hp0.ne'] at hpow0
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [seq_x, hn]
  have hint_x_tend : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, seq_x n x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (fun x : ℝ ↦ (2 * ‖f (uhpCoord (y, x))‖) ^ p) hseq_x_meas hint_x hseq_x_dom hseq_x_pt
  have hcont0 : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
  have hpow := hcont0.tendsto.comp hint_x_tend
  rw [Real.zero_rpow (by positivity : (1 / p) ≠ 0)] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hdamp_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ (dampingFactor (u n) m z - 1) * f z)
      UpperHalfPlane.upperHalfPlaneSet :=
    ((differentiableOn_dampingFactor (hN n hn) m).sub (differentiableOn_const 1)).mul hf.1
  have hseq_eq : (fun x : ℝ ↦ seq_x n x) =
      fun x : ℝ ↦
        ‖(dampingFactor (u n) m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))‖ ^ p := by
    ext x; simp [seq_x, hn]
  have hint_xn : Integrable
      (fun x : ℝ ↦
        ‖(dampingFactor (u n) m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))‖ ^ p) volume := by
    rw [← hseq_eq]; exact hint_x.mono' (hseq_x_meas n) (hseq_x_dom n)
  dsimp only [Function.comp_apply]
  rw [hseq_eq, eLpNorm_toReal_eq_integral_rpow hp0
    (aestronglyMeasurable_slice_local hdamp_diff hy) hint_xn]

/-- **Convergence of damped vertical shifts (`prop:densitypqrho`, `l. 540`)**:
$F^{(\delta)}(z) = (1 - i\delta z)^{-m} f(z + i\delta) \to f$ in
$A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ as $\delta \to 0^+$. -/
theorem tendsto_dampedShift_mixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f) (m : ℕ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    Tendsto
      (fun δ : ℝ ↦
        if hδ : 0 < δ then
          (memMixedBergman_dampedShift_weighted hΦ hα hp hq ε k hf hδ m).toMixedBergman
        else hf.toMixedBergman)
      (𝓝[>] 0) (𝓝 hf.toMixedBergman) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pe) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hslice_tri : ∀ {δ y : ℝ}, 0 < δ → 0 < y →
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦
        dampingFactor δ m (uhpCoord (y, x)) * f (uhpCoord (y, x) + (δ : ℂ) * Complex.I) -
          f (uhpCoord (y, x))) pe volume) ≤
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦
          f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x))) pe volume) +
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦
          (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))) pe volume) := by
    intro δ y hδ hy
    have hd1 : DifferentiableOn ℂ
        (fun z : ℂ ↦ dampingFactor δ m z * (f (z + (δ : ℂ) * Complex.I) - f z))
        UpperHalfPlane.upperHalfPlaneSet :=
      (differentiableOn_dampingFactor hδ m).mul
        ((memMixedBergman_verticalShift hΦ hα hp hq ε k hf hδ).1.sub hf.1)
    have hd2 : DifferentiableOn ℂ
        (fun z : ℂ ↦ (dampingFactor δ m z - 1) * f z) UpperHalfPlane.upperHalfPlaneSet :=
      ((differentiableOn_dampingFactor hδ m).sub (differentiableOn_const 1)).mul hf.1
    have hfin1 : eLpNorm (fun x : ℝ ↦
        f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x))) pe volume < ∞ :=
      (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp)).trans_lt
        (ENNReal.add_lt_top.mpr
          ⟨slice_eLpNorm_lt_top hΦ hp hq ε k hf (by linarith),
           slice_eLpNorm_lt_top hΦ hp hq ε k hf hy⟩)
    have hfin2 : eLpNorm (fun x : ℝ ↦
        (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))) pe volume < ∞ := by
      refine (eLpNorm_mono_eNorm_ae (g := fun x : ℝ ↦ (2 : ℂ) * f (uhpCoord (y, x)))
        (aestronglyMeasurable_slice_local hd2 hy)
        (Filter.Eventually.of_forall fun x ↦ ?_)).trans_lt ?_
      · show ‖(dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))‖ₑ ≤
          ‖(2 : ℂ) * f (uhpCoord (y, x))‖ₑ
        rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖dampingFactor δ m (uhpCoord (y, x)) - 1‖
            ≤ ‖dampingFactor δ m (uhpCoord (y, x))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_dampingFactor_le_one hδ.le hy.le x m) (by simp)
          _ = 2 := by norm_num
      · change eLpNorm ((2 : ℂ) • fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume < ∞
        rw [eLpNorm_const_smul]
        exact ENNReal.mul_lt_top (by simp) (slice_eLpNorm_lt_top hΦ hp hq ε k hf hy)
    have hle1 : eLpNorm (fun x : ℝ ↦ dampingFactor δ m (uhpCoord (y, x)) *
          (f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)))) pe volume ≤
        eLpNorm (fun x : ℝ ↦ f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x))) pe volume := by
      refine eLpNorm_mono_eNorm_ae (by
        have hce : (fun x : ℝ ↦ dampingFactor δ m (uhpCoord (y, x)) *
            (f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)))) =
            fun x : ℝ ↦ dampingFactor δ m (uhpCoord (y, x)) *
              (f (uhpCoord (y, x) + (δ : ℂ) * Complex.I) - f (uhpCoord (y, x))) := by
          ext x; simp only [uhpCoord_def, Complex.ofReal_add]; ring
        rw [hce]; exact aestronglyMeasurable_slice_local hd1 hy)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [eNorm_mul]
      exact mul_le_of_le_one_left bot_le (by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.mpr (norm_dampingFactor_le_one hδ.le hy.le x m))
    have hsplit : (fun x : ℝ ↦
        dampingFactor δ m (uhpCoord (y, x)) * f (uhpCoord (y, x) + (δ : ℂ) * Complex.I) -
          f (uhpCoord (y, x))) =
        (fun x : ℝ ↦ dampingFactor δ m (uhpCoord (y, x)) *
          (f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)))) +
        (fun x : ℝ ↦ (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))) := by
      ext x; simp only [Pi.add_apply, uhpCoord_def, Complex.ofReal_add]; ring_nf
    rw [hsplit]
    have htri : eLpNorm
        ((fun x : ℝ ↦ dampingFactor δ m (uhpCoord (y, x)) *
          (f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)))) +
        (fun x : ℝ ↦ (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x)))) pe volume ≤
        eLpNorm (fun x : ℝ ↦ f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x))) pe volume +
        eLpNorm (fun x : ℝ ↦ (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x)))
          pe volume :=
      (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add hle1 le_rfl)
    have htr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩).ne htri
    rwa [ENNReal.toReal_add hfin1.ne hfin2.ne] at htr
  have ht := tendsto_eMixedUhNorm_sub_zero hΦ hp hq ε k hf
    (F := fun δ z ↦ dampingFactor δ m z * f (z + (δ : ℂ) * Complex.I))
    (fun hδ ↦ memMixedBergman_dampedShift_weighted hΦ hα hp hq ε k hf hδ m)
    (C := 4) (by norm_num)
    (fun {δ y} hδ hy ↦ by
      have hfin_y := slice_eLpNorm_lt_top hΦ hp hq ε k hf hy
      have hfin_yd := slice_eLpNorm_lt_top hΦ hp hq ε k hf (by linarith : 0 < y + δ)
      have h1 := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin_yd, hfin_y⟩).ne
        (eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hp))
      rw [ENNReal.toReal_add hfin_yd.ne hfin_y.ne] at h1
      change (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)))
        (ENNReal.ofReal p) volume).toReal ≤ _ at h1
      have hanti_r := ENNReal.toReal_mono hfin_y.ne
        (antitoneOn_slice_eLpNorm hΦ hα hp hq ε k hf hy (by linarith : 0 < y + δ)
          (by linarith : y ≤ y + δ))
      dsimp only at hanti_r
      have hd2 : DifferentiableOn ℂ
          (fun z : ℂ ↦ (dampingFactor δ m z - 1) * f z) UpperHalfPlane.upperHalfPlaneSet :=
        ((differentiableOn_dampingFactor hδ m).sub (differentiableOn_const 1)).mul hf.1
      have h2_le : eLpNorm (fun x : ℝ ↦
          (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))) pe volume ≤
          ENNReal.ofReal 2 * eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume := by
        refine (eLpNorm_mono_eNorm_ae (g := fun x : ℝ ↦ (2 : ℂ) * f (uhpCoord (y, x)))
          (aestronglyMeasurable_slice_local hd2 hy)
          (Filter.Eventually.of_forall fun x ↦ ?_)).trans ?_
        · show ‖(dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))‖ₑ ≤
            ‖(2 : ℂ) * f (uhpCoord (y, x))‖ₑ
          rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖dampingFactor δ m (uhpCoord (y, x)) - 1‖
              ≤ ‖dampingFactor δ m (uhpCoord (y, x))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (norm_dampingFactor_le_one hδ.le hy.le x m) (by simp)
            _ = 2 := by norm_num
        · change eLpNorm ((2 : ℂ) • fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume ≤ _
          have h2e : ‖(2 : ℂ)‖ₑ = ENNReal.ofReal 2 := by
            rw [← ofReal_norm, Complex.norm_ofNat]
          rw [eLpNorm_const_smul, h2e]
      have h2 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_y).ne h2_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_two] at h2
      have h12 : (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x)))
          pe volume).toReal ≤
          2 * (eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) pe volume).toReal := by
        dsimp only [pe]; linarith
      have hsum := (hslice_tri hδ hy).trans (add_le_add h12 h2)
      dsimp only [pe] at hsum h2
      change (eLpNorm (fun x : ℝ ↦
        dampingFactor δ m (uhpCoord (y, x)) * f (uhpCoord (y, x) + (δ : ℂ) * Complex.I) -
          f (uhpCoord (y, x))) (ENNReal.ofReal p) volume).toReal ≤ _
      linarith)
    (fun {y} hy ↦ by
      have hadd : Tendsto (fun δ : ℝ ↦ y + δ) (𝓝[>] 0) (𝓝 y) := by
        have hc : Tendsto (fun δ : ℝ ↦ y + δ) (𝓝 (0 : ℝ)) (𝓝 (y + 0)) :=
          (continuous_const_add y).continuousAt.tendsto
        simpa using hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have ht1 : Tendsto (fun δ : ℝ ↦
          ENNReal.toReal (eLpNorm (fun x : ℝ ↦
            f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x))) pe volume)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_slice_eLpNorm_sub_zero hΦ hp hq ε k hf hy).comp hadd
      have hsum : Tendsto (fun δ : ℝ ↦
          ENNReal.toReal (eLpNorm (fun x : ℝ ↦
            f (uhpCoord (y + δ, x)) - f (uhpCoord (y, x))) pe volume) +
          ENNReal.toReal (eLpNorm (fun x : ℝ ↦
            (dampingFactor δ m (uhpCoord (y, x)) - 1) * f (uhpCoord (y, x))) pe volume))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using ht1.add (tendsto_slice_eLpNorm_dampingFactor_sub_zero hΦ hp hq ε k hf m hy)
      refine squeeze_zero_norm' ?_ hsum
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact hslice_tri hδ hy)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  simp only [dite_eq_left_of_eq_true (eq_true hδ), dist_eq_norm,
    norm_toMixedBergman_sub (memMixedBergman_dampedShift_weighted hΦ hα hp hq ε k hf hδ m) hf]
  exact (Real.norm_of_nonneg ENNReal.toReal_nonneg).le

/-- **Density of $A^{p,q}_\alpha(\mathbb{C}_+)$ in $A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$
(`prop:densitypqrho`, `ll. 529–532`)**:
for $1 \le p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, and $k > 0$,
every $f \in A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$ can be approximated arbitrarily closely
in $A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$ by functions belonging to both
$A^{p,q}_\alpha(\mathbb{C}_+)$ and $A^{p,q}_{\omega^{-k},\alpha}(\mathbb{C}_+)$. -/
theorem dense_unweighted_mixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) {k : ℝ} (hk : 0 < k)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε (-k)) α p q f)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ → ℂ,
      MemMixedBergman (fun _ ↦ 1) α p q g ∧
      MemMixedBergman (omegaWeight Φ ε (-k)) α p q g ∧
      ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε (-k)) α p q (g - f)) < η := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / p + (1 + α) / q + 1)
  have htend := tendsto_dampedShift_mixedBergman hΦ hα hp hq ε (-k) hf m
  obtain ⟨δ, hδ_lt, hδ_pos⟩ := ((Metric.tendsto_nhds.mp htend η hη).and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ_pos
  let g : ℂ → ℂ := fun z : ℂ ↦ dampingFactor δ m z * f (z + (δ : ℂ) * Complex.I)
  have hg := memMixedBergman_dampedShift_weighted hΦ hα hp hq ε (-k) hf hδ0 m
  refine ⟨g, memMixedBergman_dampedShift_unweighted hΦ hα hp hq ε hk hf hδ0 hm, hg, ?_⟩
  simp only [dite_eq_left_of_eq_true (eq_true hδ0), dist_eq_norm] at hδ_lt
  rwa [norm_toMixedBergman_sub hg hf] at hδ_lt

end UnweightedDensity

end
end Papers.arxiv_2401_02507
