module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Hierarchical Over-the-Air Federated Learning with Awareness of Interference and Data
   Heterogeneity", arXiv:2401.01442 (v1), https://arxiv.org/abs/2401.01442. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01442/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model, MCP-H Geometry, and Rayleigh Fading Laws

This module formalizes the planar wireless network topology, Matérn Cluster Process with Holes
(MCP-H) offspring distribution, exponential integral function, single-slope path-loss model,
Rayleigh fading laws, and active device subsets under standard Lean axioms.

## Main declarations

- `PlanarPoint`, `planarPointEquivProd`: Two-dimensional Euclidean plane $\mathbb{R}^2$ and its
  volume-preserving measurable equivalence with $\mathbb{R} \times \mathbb{R}$.
- `mcphRadialDensity`: Radial probability density $f_{\|y\|}(y) = 2y / (R^2 - r_0^2)$ on
  $[r_0, R]$, together with unit normalization and $(2 + \alpha)$-moment evaluation.
- `mcphAnnulus`, `mcphOffspringMeasure`: Uniform probability measure on the planar annulus
  $\{y \in \mathbb{R}^2 : r_0 \le \|y\| \le R\}$ and its radial moment identity.
- `expIntegralE1`, `integrableOn_exp_neg_div_Ioi`: Exponential integral
  $\mathrm{Ei}(x) = \int_x^\infty (e^{-t}/t)\,dt$, improper integrability, positivity, and
  truncated inverse-gain expectation under $\mathrm{Exp}(1)$.
- `pathLossAmp`, `pathLossPow`, `activeDevices`: Single-slope path-loss amplitude/power gains,
  Rayleigh fading second-moment expectations (`integral_id_expMeasure_one_eq_one` and
  `integral_id_expMeasure_inv_eq`), and active device subsets above threshold $\mathrm{th}_1$.

## Source correspondence

- `HierOtA_conf7.tex` (`arXiv:2401.01442v1`), Section II
  (Network Topology and Channel Model, lines 96–126) and Section IV (truncated power control
  and active device probability, lines 199–201).
-/

public section

namespace Papers.arxiv_2401_01442

open MeasureTheory ProbabilityTheory Set

/-! ### Planar Topology and Polar Coordinates -/

/-- A point in the two-dimensional Euclidean plane $\mathbb{R}^2$ hosting edge servers and
wireless devices. -/
abbrev PlanarPoint := EuclideanSpace ℝ (Fin 2)

/-- Volume-preserving measurable equivalence identifying `PlanarPoint` with `ℝ × ℝ`. -/
noncomputable def planarPointEquivProd : PlanarPoint ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem planarPointEquivProd_def :
    planarPointEquivProd =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow := by
  unfold planarPointEquivProd
  rfl

@[simp]
theorem planarPointEquivProd_apply (y : PlanarPoint) :
    planarPointEquivProd y = (y 0, y 1) := by
  unfold planarPointEquivProd
  rfl

@[simp]
theorem planarPointEquivProd_symm_apply (p : ℝ × ℝ) :
    planarPointEquivProd.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

/-- The coordinate equivalence `planarPointEquivProd` preserves Lebesgue volume. -/
theorem volume_preserving_planarPointEquivProd :
    MeasurePreserving planarPointEquivProd volume volume := by
  unfold planarPointEquivProd
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

theorem norm_sq_planarPointEquivProd_symm (p : ℝ × ℝ) :
    ‖planarPointEquivProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_planarPointEquivProd_symm (p : ℝ × ℝ) :
    ‖planarPointEquivProd.symm p‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarPointEquivProd_symm]

private lemma norm_planarPointEquivProd_symm_polarCoord_symm (p : ℝ × ℝ) :
    ‖planarPointEquivProd.symm (polarCoord.symm p)‖ = |p.1| := by
  rw [norm_planarPointEquivProd_symm]
  have h : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    simp only [polarCoord_symm_apply]
    calc
      (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [h, Real.sqrt_sq_eq_abs]

private lemma norm_planarPointEquivProd_symm_polarCoord_symm_of_nonneg
    {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ‖planarPointEquivProd.symm (polarCoord.symm p)‖ = p.1 := by
  rw [norm_planarPointEquivProd_symm_polarCoord_symm, abs_of_nonneg hp]

/-! ### Matérn Cluster Process with Holes (MCP-H) Radial Density -/

/-- Radial probability density function $f_{\|y\|}(y) = 2y / (R^2 - r_0^2)$ for
$r_0 \le y \le R$ of offspring distances around a cluster center in a Matérn Cluster Process
with Holes (MCP-H). -/
noncomputable def mcphRadialDensity (r₀ R y : ℝ) : ℝ :=
  if r₀ ≤ y ∧ y ≤ R then 2 * y / (R ^ 2 - r₀ ^ 2) else 0

theorem mcphRadialDensity_def :
    mcphRadialDensity = fun r₀ R y ↦ if r₀ ≤ y ∧ y ≤ R then 2 * y / (R ^ 2 - r₀ ^ 2) else 0 := by
  unfold mcphRadialDensity
  rfl

@[simp]
theorem mcphRadialDensity_apply (r₀ R y : ℝ) :
    mcphRadialDensity r₀ R y = if r₀ ≤ y ∧ y ≤ R then 2 * y / (R ^ 2 - r₀ ^ 2) else 0 := by
  unfold mcphRadialDensity
  rfl

theorem mcphRadialDensity_of_mem {r₀ R y : ℝ} (hy₀ : r₀ ≤ y) (hyR : y ≤ R) :
    mcphRadialDensity r₀ R y = 2 * y / (R ^ 2 - r₀ ^ 2) := by
  rw [mcphRadialDensity_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy₀, hyR⟩ h

theorem mcphRadialDensity_of_not_mem {r₀ R y : ℝ} (hy : ¬ (r₀ ≤ y ∧ y ≤ R)) :
    mcphRadialDensity r₀ R y = 0 := by
  rw [mcphRadialDensity_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hy

private lemma sq_sub_sq_pos_of_lt {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    0 < R ^ 2 - r₀ ^ 2 := by
  nlinarith

/-- Nonnegativity of the MCP-H radial density when $0 \le r_0 < R$. -/
theorem mcphRadialDensity_nonneg {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (y : ℝ) :
    0 ≤ mcphRadialDensity r₀ R y := by
  rw [mcphRadialDensity_apply]
  split_ifs with hy
  · exact div_nonneg (by linarith [hy.1]) (sq_sub_sq_pos_of_lt hr₀ hR).le
  · exact le_rfl

/-- Normalization of the MCP-H radial density: $\int_{r_0}^R f_{\|y\|}(y)\,dy = 1$. -/
theorem integral_mcphRadialDensity_eq_one {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    ∫ y in r₀..R, mcphRadialDensity r₀ R y = 1 := by
  have hden : R ^ 2 - r₀ ^ 2 ≠ 0 := (sq_sub_sq_pos_of_lt hr₀ hR).ne'
  have hcongr : ∀ᵐ y ∂volume, y ∈ uIoc r₀ R →
      mcphRadialDensity r₀ R y = (2 / (R ^ 2 - r₀ ^ 2)) * y := by
    filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    rw [mcphRadialDensity_of_mem hy.1.le hy.2]
    ring
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul, integral_id]
  field_simp [hden]

/-- Fractional radial moment $\int_{r_0}^R y^\alpha f_{\|y\|}(y)\,dy =
\frac{2}{2 + \alpha} \frac{R^{\alpha + 2} - r_0^{\alpha + 2}}{R^2 - r_0^2}$ for $0 \le r_0 < R$
and $-2 < \alpha$. -/
theorem integral_mcphRadialDensity_rpow_alpha {r₀ R α : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (hα : -2 < α) :
    ∫ y in r₀..R, y ^ α * mcphRadialDensity r₀ R y =
      2 / (2 + α) * ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2)) := by
  have hden : R ^ 2 - r₀ ^ 2 ≠ 0 := (sq_sub_sq_pos_of_lt hr₀ hR).ne'
  have hα2 : 2 + α ≠ 0 := by linarith
  have hcongr : ∀ᵐ y ∂volume, y ∈ uIoc r₀ R →
      y ^ α * mcphRadialDensity r₀ R y = (2 / (R ^ 2 - r₀ ^ 2)) * y ^ (α + 1) := by
    filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    have hy_pos : 0 < y := lt_of_le_of_lt hr₀ hy.1
    rw [mcphRadialDensity_of_mem hy.1.le hy.2, Real.rpow_add_one hy_pos.ne']
    ring
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith))]
  have hexp : α + 1 + 1 = 2 + α := by ring
  have hexp2 : α + 2 = 2 + α := by ring
  rw [hexp, hexp2]
  field_simp [hden, hα2]

/-! ### Planar Annulus Offspring Measure -/

/-- Planar annulus $\{y \in \mathbb{R}^2 : r_0 \le \|y\| \le R\}$ supporting an MCP-H cluster. -/
def mcphAnnulus (r₀ R : ℝ) : Set PlanarPoint :=
  {y : PlanarPoint | r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R}

@[simp]
theorem mem_mcphAnnulus {r₀ R : ℝ} {y : PlanarPoint} :
    y ∈ mcphAnnulus r₀ R ↔ r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R := by
  unfold mcphAnnulus
  exact Iff.rfl

theorem measurableSet_mcphAnnulus (r₀ R : ℝ) : MeasurableSet (mcphAnnulus r₀ R) := by
  unfold mcphAnnulus
  exact (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

theorem mcphAnnulus_subset_closedBall (r₀ R : ℝ) :
    mcphAnnulus r₀ R ⊆ Metric.closedBall 0 R := by
  intro y hy
  rw [mem_mcphAnnulus] at hy
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hy.2

theorem volume_mcphAnnulus_ne_top (r₀ R : ℝ) :
    volume (mcphAnnulus r₀ R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (mcphAnnulus_subset_closedBall r₀ R))
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Uniform planar probability measure on the annulus $\{y \in \mathbb{R}^2 : r_0 \le \|y\| \le R\}$
for $0 \le r_0 < R$. -/
noncomputable def mcphOffspringMeasure (r₀ R : ℝ) : Measure PlanarPoint :=
  ENNReal.ofReal (Real.pi * (R ^ 2 - r₀ ^ 2))⁻¹ • volume.restrict (mcphAnnulus r₀ R)

theorem mcphOffspringMeasure_def :
    mcphOffspringMeasure = fun r₀ R ↦
      ENNReal.ofReal (Real.pi * (R ^ 2 - r₀ ^ 2))⁻¹ • volume.restrict (mcphAnnulus r₀ R) := by
  unfold mcphOffspringMeasure
  rfl

theorem mcphOffspringMeasure_apply (r₀ R : ℝ) (s : Set PlanarPoint) :
    mcphOffspringMeasure r₀ R s =
      ENNReal.ofReal (Real.pi * (R ^ 2 - r₀ ^ 2))⁻¹ * volume (mcphAnnulus r₀ R ∩ s) := by
  unfold mcphOffspringMeasure
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_mcphAnnulus r₀ R),
    inter_comm]

private lemma measurableSet_polarCoord_target : MeasurableSet polarCoord.target := by
  rw [polarCoord_target]
  exact (isOpen_Ioi.prod isOpen_Ioo).measurableSet

private lemma polar_target_indicator_ae_eq {r₀ R : ℝ} (f : ℝ → ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ polarCoord.target →
      p.1 • ({q : ℝ × ℝ | r₀ ≤ ‖planarPointEquivProd.symm q‖ ∧
        ‖planarPointEquivProd.symm q‖ ≤ R}.indicator
        (fun q ↦ f ‖planarPointEquivProd.symm q‖) (polarCoord.symm p)) =
      (Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun p : ℝ × ℝ ↦ p.1 * f p.1) p := by
  have hnull : volume (({r₀} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ (({r₀} : Set ℝ) ×ˢ (univ : Set ℝ))ᶜ :=
    compl_mem_ae_iff.mpr hnull
  filter_upwards [hae] with p hp_ne hp_target
  have hp1_ne : p.1 ≠ r₀ := fun h ↦ hp_ne ⟨h, mem_univ _⟩
  rw [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp_target
  have hnorm : ‖planarPointEquivProd.symm (polarCoord.symm p)‖ = p.1 :=
    norm_planarPointEquivProd_symm_polarCoord_symm_of_nonneg hp_target.1.le
  by_cases hp_in : p.1 ∈ Ioc r₀ R
  · have hpS : polarCoord.symm p ∈ {q : ℝ × ℝ | r₀ ≤ ‖planarPointEquivProd.symm q‖ ∧
        ‖planarPointEquivProd.symm q‖ ≤ R} := by
      simp only [mem_ofPred_eq, hnorm]
      exact ⟨hp_in.1.le, hp_in.2⟩
    have hpProd : p ∈ Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi := ⟨hp_in, hp_target.2⟩
    rw [indicator_of_mem hpS, indicator_of_mem hpProd, smul_eq_mul, hnorm]
  · have hpS : polarCoord.symm p ∉ {q : ℝ × ℝ | r₀ ≤ ‖planarPointEquivProd.symm q‖ ∧
        ‖planarPointEquivProd.symm q‖ ≤ R} := by
      simp only [mem_ofPred_eq, hnorm, not_and_or, not_le]
      rcases lt_or_gt_of_ne hp1_ne with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr (not_le.mp fun hle ↦ hp_in ⟨hgt, hle⟩)
    have hpProd : p ∉ Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hp_in h.1
    rw [indicator_of_notMem hpS, indicator_of_notMem hpProd, smul_zero]

/-- Polar-coordinate integration formula for radial functions over the planar annulus
$\{y \in \mathbb{R}^2 : r_0 \le \|y\| \le R\}$. -/
theorem setIntegral_mcphAnnulus_radial {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {f : ℝ → ℝ} (hf : IntervalIntegrable (fun r ↦ r * f r) volume r₀ R) :
    ∫ y in mcphAnnulus r₀ R, f ‖y‖ = 2 * Real.pi * ∫ r in r₀..R, r * f r := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | r₀ ≤ ‖planarPointEquivProd.symm q‖ ∧
    ‖planarPointEquivProd.symm q‖ ≤ R}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).measurableSet.preimage
      planarPointEquivProd.symm.measurable |>.inter
      ((isClosed_le continuous_norm continuous_const).measurableSet.preimage
        planarPointEquivProd.symm.measurable)
  have hpre : planarPointEquivProd.symm ⁻¹' mcphAnnulus r₀ R = S := by
    ext q
    simp only [mem_preimage, mem_mcphAnnulus, S, mem_ofPred_eq]
  have hemp : MeasurableEmbedding planarPointEquivProd.symm :=
    planarPointEquivProd.symm.measurableEmbedding
  have hmp : MeasurePreserving planarPointEquivProd.symm volume volume :=
    volume_preserving_planarPointEquivProd.symm
  rw [← hmp.setIntegral_preimage_emb hemp (fun y ↦ f ‖y‖) (mcphAnnulus r₀ R), hpre,
    ← integral_indicator hS_meas, ← integral_comp_polarCoord_symm,
    setIntegral_congr_ae measurableSet_polarCoord_target (polar_target_indicator_ae_eq f),
    setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  have hinter : polarCoord.target ∩ (Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [polarCoord_target]
    exact inter_eq_right.mpr (prod_mono (fun r hr ↦ lt_of_le_of_lt hr₀ hr.1) Subset.rfl)
  rw [hinter, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod]
  · simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      smul_eq_mul]
    have hpi : (ENNReal.ofReal (Real.pi - -Real.pi)).toReal = 2 * Real.pi := by
      rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    rw [hpi, intervalIntegral.integral_of_le hR.le, integral_const_mul]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hf
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hprod : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * f z.1 * 1)
        (Ioc r₀ R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hf.mul_prod hconst
    exact hprod.congr_fun (fun z _ ↦ mul_one _) (measurableSet_Ioc.prod measurableSet_Ioo)

/-- Planar Lebesgue area of the annulus $\{y \in \mathbb{R}^2 : r_0 \le \|y\| \le R\}$
is $\pi (R^2 - r_0^2)$. -/
theorem volume_real_mcphAnnulus {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    volume.real (mcphAnnulus r₀ R) = Real.pi * (R ^ 2 - r₀ ^ 2) := by
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * (1 : ℝ)) volume r₀ R := by
    simp
  have h := setIntegral_mcphAnnulus_radial hr₀ hR hint
  simp only [setIntegral_const, smul_eq_mul, mul_one, integral_id] at h
  calc
    volume.real (mcphAnnulus r₀ R) = 2 * Real.pi * ((R ^ 2 - r₀ ^ 2) / 2) := h
    _ = Real.pi * (R ^ 2 - r₀ ^ 2) := by ring

theorem volume_mcphAnnulus {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    volume (mcphAnnulus r₀ R) = ENNReal.ofReal (Real.pi * (R ^ 2 - r₀ ^ 2)) := by
  rw [← volume_real_mcphAnnulus hr₀ hR, Measure.real,
    ENNReal.ofReal_toReal (volume_mcphAnnulus_ne_top r₀ R)]

/-- The uniform planar offspring measure `mcphOffspringMeasure r₀ R` is a probability measure
whenever $0 \le r_0 < R$. -/
theorem isProbabilityMeasure_mcphOffspringMeasure {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R) :
    IsProbabilityMeasure (mcphOffspringMeasure r₀ R) where
  measure_univ := by
    rw [mcphOffspringMeasure_apply, inter_univ, volume_mcphAnnulus hr₀ hR,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr
        (mul_nonneg Real.pi_pos.le (sq_sub_sq_pos_of_lt hr₀ hR).le))]
    have hpos : 0 < Real.pi * (R ^ 2 - r₀ ^ 2) :=
      mul_pos Real.pi_pos (sq_sub_sq_pos_of_lt hr₀ hR)
    rw [inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Expectation of a radial observable under `mcphOffspringMeasure r₀ R` reduces to a 1D
integral against `mcphRadialDensity r₀ R`. -/
theorem integral_mcphOffspringMeasure_radial {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ < R)
    {f : ℝ → ℝ} (hf : IntervalIntegrable (fun r ↦ r * f r) volume r₀ R) :
    ∫ y, f ‖y‖ ∂mcphOffspringMeasure r₀ R =
      ∫ r in r₀..R, f r * mcphRadialDensity r₀ R r := by
  have hpos : 0 < Real.pi * (R ^ 2 - r₀ ^ 2) :=
    mul_pos Real.pi_pos (sq_sub_sq_pos_of_lt hr₀ hR)
  have hden : R ^ 2 - r₀ ^ 2 ≠ 0 := (sq_sub_sq_pos_of_lt hr₀ hR).ne'
  rw [mcphOffspringMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul,
    setIntegral_mcphAnnulus_radial hr₀ hR hf]
  have hcongr : ∀ᵐ r ∂volume, r ∈ uIoc r₀ R →
      f r * mcphRadialDensity r₀ R r = (2 / (R ^ 2 - r₀ ^ 2)) * (r * f r) := by
    filter_upwards with r hr
    rw [uIoc_of_le hR.le] at hr
    rw [mcphRadialDensity_of_mem hr.1.le hr.2]
    ring
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]
  field_simp [hden, Real.pi_ne_zero]

/-- Planar offspring radial moment $\mathbb{E}[\|y\|^\alpha] =
\frac{2}{2 + \alpha} \frac{R^{\alpha + 2} - r_0^{\alpha + 2}}{R^2 - r_0^2}$ under
`mcphOffspringMeasure r₀ R` for $0 \le r_0 < R$ and $-2 < \alpha$. -/
theorem integral_mcphOffspringMeasure_norm_rpow {r₀ R α : ℝ}
    (hr₀ : 0 ≤ r₀) (hR : r₀ < R) (hα : -2 < α) :
    ∫ y, ‖y‖ ^ α ∂mcphOffspringMeasure r₀ R =
      2 / (2 + α) * ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2)) := by
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * r ^ α) volume r₀ R := by
    have h1 : IntervalIntegrable (fun r : ℝ ↦ r ^ (α + 1)) volume r₀ R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine h1.congr ?_
    intro r hr
    rw [uIoc_of_le hR.le] at hr
    have hr_pos : 0 < r := lt_of_le_of_lt hr₀ hr.1
    dsimp only
    rw [Real.rpow_add_one hr_pos.ne']
    ring
  rw [integral_mcphOffspringMeasure_radial hr₀ hR hint,
    integral_mcphRadialDensity_rpow_alpha hr₀ hR hα]

/-! ### Exponential Integral Function -/

/-- Exponential integral function $\mathrm{Ei}(x) = \int_x^\infty \frac{e^{-t}}{t}\,dt$. -/
noncomputable def expIntegralE1 (x : ℝ) : ℝ :=
  ∫ t in Ioi x, Real.exp (-t) / t

theorem expIntegralE1_def :
    expIntegralE1 = fun x ↦ ∫ t in Ioi x, Real.exp (-t) / t := by
  unfold expIntegralE1
  rfl

theorem expIntegralE1_eq_real_expIntegralE1 (x : ℝ) :
    expIntegralE1 x = Real.expIntegralE1 x := by
  unfold expIntegralE1
  rw [Real.expIntegralE1_apply]

/-- Integrability of $t \mapsto e^{-t} / t$ on $(x, \infty)$ for $0 < x$. -/
theorem integrableOn_exp_neg_div_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-t) / t) (Ioi x) :=
  Real.integrableOn_exp_neg_div_Ioi hx

/-- Strict positivity of $\mathrm{Ei}(x)$ for $0 < x$. -/
theorem expIntegralE1_pos {x : ℝ} (hx : 0 < x) :
    0 < expIntegralE1 x := by
  rw [expIntegralE1_eq_real_expIntegralE1]
  exact Real.expIntegralE1_pos hx

/-- Upper bound $\mathrm{Ei}(x) \le e^{-x} / x$ for $0 < x$. -/
theorem expIntegralE1_le_exp_neg_div {x : ℝ} (hx : 0 < x) :
    expIntegralE1 x ≤ Real.exp (-x) / x := by
  rw [expIntegralE1_eq_real_expIntegralE1]
  exact Real.expIntegralE1_le_exp_neg_div hx

/-- Truncated inverse-gain expectation $\mathbb{E}[\mathbf{1}_{\{G > \mathrm{th}_1\}} G^{-1}]
= \mathrm{Ei}(\mathrm{th}_1)$ for $G \sim \mathrm{Exp}(1)$ and $\mathrm{th}_1 > 0$. -/
theorem integral_expMeasure_one_indicator_inv_eq_expIntegralE1
    {th₁ : ℝ} (hth₁ : 0 < th₁) :
    ∫ t, (Ioi th₁).indicator (fun t ↦ t⁻¹) t ∂ProbabilityTheory.expMeasure 1 =
      expIntegralE1 th₁ := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  have hcongr : EqOn (fun t : ℝ ↦ (1 * Real.exp (-(1 * t))) • (Ioi th₁).indicator (fun t ↦ t⁻¹) t)
      ((Ioi th₁).indicator (fun t : ℝ ↦ Real.exp (-t) / t)) (Ioi 0) := by
    intro t _
    dsimp only
    by_cases ht : t ∈ Ioi th₁
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, one_mul, one_mul, div_eq_mul_inv]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hth₁.le)]
  unfold expIntegralE1
  rfl

/-! ### Path Loss, Rayleigh Fading, and Active Device Sets -/

/-- Single-slope path-loss amplitude gain $\|u\|^{-\alpha / 2}$ for path-loss exponent $\alpha$. -/
noncomputable def pathLossAmp (α : ℝ) (u : PlanarPoint) : ℝ :=
  ‖u‖ ^ (-α / 2)

theorem pathLossAmp_def :
    pathLossAmp = fun α u ↦ ‖u‖ ^ (-α / 2) := by
  unfold pathLossAmp; rfl

@[simp]
theorem pathLossAmp_apply (α : ℝ) (u : PlanarPoint) :
    pathLossAmp α u = ‖u‖ ^ (-α / 2) := by
  unfold pathLossAmp; rfl

theorem pathLossAmp_nonneg (α : ℝ) (u : PlanarPoint) : 0 ≤ pathLossAmp α u :=
  Real.rpow_nonneg (norm_nonneg u) _

theorem pathLossAmp_pos {α : ℝ} {u : PlanarPoint} (hu : 0 < ‖u‖) : 0 < pathLossAmp α u :=
  Real.rpow_pos_of_pos hu _

/-- Single-slope path-loss power gain $\|u\|^{-\alpha}$ for path-loss exponent $\alpha$. -/
noncomputable def pathLossPow (α : ℝ) (u : PlanarPoint) : ℝ :=
  ‖u‖ ^ (-α)

theorem pathLossPow_def :
    pathLossPow = fun α u ↦ ‖u‖ ^ (-α) := by
  unfold pathLossPow; rfl

@[simp]
theorem pathLossPow_apply (α : ℝ) (u : PlanarPoint) :
    pathLossPow α u = ‖u‖ ^ (-α) := by
  unfold pathLossPow; rfl

theorem pathLossPow_nonneg (α : ℝ) (u : PlanarPoint) : 0 ≤ pathLossPow α u :=
  Real.rpow_nonneg (norm_nonneg u) _

theorem pathLossPow_pos {α : ℝ} {u : PlanarPoint} (hu : 0 < ‖u‖) : 0 < pathLossPow α u :=
  Real.rpow_pos_of_pos hu _

/-- Squaring the path-loss amplitude gain yields the path-loss power gain when $\|u\| > 0$. -/
theorem pathLossAmp_sq_eq_pathLossPow {α : ℝ} {u : PlanarPoint} (hu : 0 < ‖u‖) :
    (pathLossAmp α u) ^ 2 = pathLossPow α u := by
  rw [pathLossAmp_apply, pathLossPow_apply, ← Real.rpow_natCast (‖u‖ ^ (-α / 2)) 2,
    ← Real.rpow_mul hu.le]
  norm_num

/-- Unit-mean Rayleigh fading power gain expectation $\mathbb{E}[G] = 1$ for
$G \sim \mathrm{Exp}(1)$. -/
theorem integral_id_expMeasure_one_eq_one :
    ∫ t, t ∂ProbabilityTheory.expMeasure 1 = 1 := by
  rw [TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]

/-- Scaled Rayleigh fading power gain expectation $\mathbb{E}[G] = \sigma_{\mathrm{d}}^2$ for
$G \sim \mathrm{Exp}((\sigma_{\mathrm{d}}^2)^{-1})$ with $\sigma_{\mathrm{d}}^2 > 0$. -/
theorem integral_id_expMeasure_inv_eq {σdSq : ℝ} (hσ : 0 < σdSq) :
    ∫ t, t ∂ProbabilityTheory.expMeasure (σdSq⁻¹) = σdSq := by
  rw [TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hσ), inv_inv]

/-- Active device subset $\mathcal{A}^{\mathbf{x}} = \{y \in \mathcal{N}^{\mathbf{x}} :
|f_{yx}^x|^2 \ge \mathrm{th}_1\}$ participating in uplink aggregation. -/
noncomputable def activeDevices {ι : Type*} (N : Finset ι) (f : ι → ℂ) (th₁ : ℝ) : Finset ι := by
  classical
  exact N.filter (fun y ↦ th₁ ≤ Complex.normSq (f y))

theorem activeDevices_def {ι : Type*} (N : Finset ι) (f : ι → ℂ) (th₁ : ℝ) :
    activeDevices N f th₁ =
      @Finset.filter ι (fun y ↦ th₁ ≤ Complex.normSq (f y)) (Classical.decPred _) N := by
  unfold activeDevices; rfl

@[simp]
theorem mem_activeDevices {ι : Type*} {N : Finset ι} {f : ι → ℂ} {th₁ : ℝ} {y : ι} :
    y ∈ activeDevices N f th₁ ↔ y ∈ N ∧ th₁ ≤ Complex.normSq (f y) := by
  unfold activeDevices
  classical
  exact Finset.mem_filter

theorem activeDevices_subset {ι : Type*} (N : Finset ι) (f : ι → ℂ) (th₁ : ℝ) :
    activeDevices N f th₁ ⊆ N := fun _ hy ↦ (mem_activeDevices.mp hy).1

theorem activeDevices_card_le {ι : Type*} (N : Finset ι) (f : ι → ℂ) (th₁ : ℝ) :
    (activeDevices N f th₁).card ≤ N.card :=
  Finset.card_le_card (activeDevices_subset N f th₁)

/-- Strict-threshold activation probability $\mathbb{P}(|f_{yx}^x|^2 > \mathrm{th}_1) =
e^{-\mathrm{th}_1}$ under $G \sim \mathrm{Exp}(1)$ for $\mathrm{th}_1 \ge 0$. -/
theorem expMeasure_one_Ioi_eq_exp_neg {th₁ : ℝ} (hth₁ : 0 ≤ th₁) :
    (ProbabilityTheory.expMeasure 1).real (Ioi th₁) = Real.exp (-th₁) := by
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one th₁,
    ite_eq_left_iff.mpr fun h ↦ absurd hth₁ h, one_mul]

/-- Activation probability $\mathbb{P}(|f_{yx}^x|^2 \ge \mathrm{th}_1) = e^{-\mathrm{th}_1}$
under $G \sim \mathrm{Exp}(1)$ for $\mathrm{th}_1 \ge 0$. -/
theorem expMeasure_one_Ici_eq_exp_neg {th₁ : ℝ} (hth₁ : 0 ≤ th₁) :
    (ProbabilityTheory.expMeasure 1).real (Ici th₁) = Real.exp (-th₁) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hsing : (ProbabilityTheory.expMeasure 1).real {th₁} = 0 := by simp [Measure.real]
  rw [← Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton th₁),
    hsing, add_zero, expMeasure_one_Ioi_eq_exp_neg hth₁]

end Papers.arxiv_2401_01442
