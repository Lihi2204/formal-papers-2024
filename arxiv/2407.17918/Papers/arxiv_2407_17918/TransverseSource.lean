module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_17918.RadonDerivative

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Bounded-Domain Transverse-Source Radon Identity and Non-Zero-Divergence Disk Witness

Formalization of the $\Omega$-Radon divergence relation, general $C^1$-chord-domain and open-disk
chord representations of $\Omega$-Radon and line-integral operators, global continuity and
Leibniz differentiability of transverse line integrals under homogeneous Neumann boundary
conditions, the bounded-domain transverse-source identity
$I_L^\perp(e) = -\sigma^{-1} I_L^\perp(j^s)$, and the concrete non-zero-divergence unit-disk
radial witness from Alexandra Koulouri, Mike Brookes, and Ville Rimpiläinen, *Vector tomography
for reconstructing electric fields with non-zero divergence in bounded domains*
(`arXiv:2407.17918v1`).

## Main declarations

- **$\Omega$-Radon divergence & general bounded chord-domain transverse-source theorem**:
  `Papers.arxiv_2407_17918.mul_omegaRadonScalar_planarDiv_eq_neg`,
  `Papers.arxiv_2407_17918.omegaRadonScalar_planarDiv_eq_neg_inv_mul`,
  `Papers.arxiv_2407_17918.transverseIntegral_chordDomain_eq_neg_inv_mul`.
- **Open-disk chord formulas, potential substitution & transverse-source theorems**:
  `Papers.arxiv_2407_17918.omegaRadonScalar_ball_eq_intervalIntegral`,
  `Papers.arxiv_2407_17918.omegaRadonScalar_ball_eq_zero_of_le_abs`,
  `Papers.arxiv_2407_17918.longitudinalIntegral_ball_eq_intervalIntegral`,
  `Papers.arxiv_2407_17918.transverseIntegral_ball_eq_intervalIntegral`,
  `Papers.arxiv_2407_17918.transverseIntegral_ball_eq_zero_of_le_abs`,
  `Papers.arxiv_2407_17918.continuous_transverseIntegral_ball`,
  `Papers.arxiv_2407_17918.hasDerivAt_transverseIntegral_ball`,
  `Papers.arxiv_2407_17918.deriv_transverseIntegral_ball_eq`,
  `Papers.arxiv_2407_17918.deriv_transverseIntegral_ball_eq_neg_inv_mul`,
  `Papers.arxiv_2407_17918.longitudinalIntegral_ball_neg_gradient`,
  `Papers.arxiv_2407_17918.transverseIntegral_ball_neg_gradient_eq_coord`,
  `Papers.arxiv_2407_17918.transverseIntegral_ball_eq_neg_inv_mul`,
  `Papers.arxiv_2407_17918.transverseIntegral_ball_eq_neg_inv_mul_of_sphere_zero`.
- **Concrete non-zero-divergence unit-disk witness**:
  `Papers.arxiv_2407_17918.unitDiskRadialPotential`,
  `Papers.arxiv_2407_17918.unitDiskRadialField`,
  `Papers.arxiv_2407_17918.contDiff_unitDiskRadialField`,
  `Papers.arxiv_2407_17918.unitDiskRadialField_eq`,
  `Papers.arxiv_2407_17918.inner_unitDiskRadialField_eq_zero_on_sphere`,
  `Papers.arxiv_2407_17918.planarDiv_unitDiskRadialField`,
  `Papers.arxiv_2407_17918.deriv_transverseIntegral_ball_unitDiskRadialField`,
  `Papers.arxiv_2407_17918.transverseIntegral_ball_unitDiskRadial_source_witness`.

## Source correspondence

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`):
- Section 3.2 (`\label{dirsub}`,
  lines 469–482): disk specialization of longitudinal and transverse chord potential substitutions.
- Section 3.3 (`\label{sec:TransverseThroughRadon}`, Equations 500, 527, 531, 535, and
  `\label{eq:TranverseIntSource}`): $\Omega$-Radon divergence relation, homogeneous-Neumann
  derivative relation, and transverse-source identity
  $I_L^\perp(e) = -\sigma^{-1} \hat{s}^\perp \cdot \mathcal{R}_\Omega\{j^s\}$.

## Formalization Notes

In `arXiv:2407.17918v1`, Section 3.2 (lines 480–481), the
coordinate formula writes $(\partial_x u\, s_y - \partial_y u\, s_x)$ from substituting
$\hat{s}^\perp = (-s_y, s_x)$; under the orientation convention $\hat{s}^\perp = (\cos\phi,
\sin\phi)$ and $\hat{s} = (-\sin\phi, \cos\phi)$ of Section 2.2 (lines 303–305), the integrand has
the opposite sign $-\partial_x u\, s_y + \partial_y u\, s_x$
(`transverseIntegral_ball_neg_gradient_eq_coord`).
-/

public section

namespace Papers.arxiv_2407_17918

open InnerProductSpace MeasureTheory Real
open scoped Topology Interval

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝕊¹" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private noncomputable def coordCLM (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coordCLM_apply (i : Fin 2) (v : ℝ²) : coordCLM i v = v.ofLp i := rfl

private lemma inner_two_vec (x y : ℝ²) : ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma fderiv_comp_ofLp_apply {F : ℝ² → ℝ²} {x : ℝ²} (hF : DifferentiableAt ℝ F x)
    (i : Fin 2) (v : ℝ²) : fderiv ℝ (fun y ↦ (F y).ofLp i) x v = (fderiv ℝ F x v).ofLp i := by
  have hc : HasFDerivAt (coordCLM i ∘ F) ((coordCLM i).comp (fderiv ℝ F x)) x :=
    (coordCLM i).hasFDerivAt.comp x hF.hasFDerivAt
  change fderiv ℝ (coordCLM i ∘ F) x v = _; rw [hc.fderiv]; rfl

private lemma continuous_lineMap (ω : 𝕊¹) :
    Continuous (fun p : ℝ × ℝ ↦ p.1 • ω.1 + p.2 • MeasureTheory.perpUnit2 ω.1) :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

section ChordDomainTransverseSource

/-- Taking the $\Omega$-Radon transform of $\sigma \nabla \cdot e = -\nabla \cdot j^s$ on $\Omega$
with constant conductivity $\sigma$ yields
$\sigma \mathcal{R}_\Omega\{\nabla \cdot e\} = -\mathcal{R}_\Omega\{\nabla \cdot j^s\}$. -/
theorem mul_omegaRadonScalar_planarDiv_eq_neg {Ω : Set ℝ²} (σ : ℝ) {e j_s : ℝ² → ℝ²}
    (hpde : ∀ x ∈ Ω, σ * planarDiv e x = -planarDiv j_s x) (ω : 𝕊¹) (l : ℝ) :
    σ * omegaRadonScalar Ω (planarDiv e) ω l = -omegaRadonScalar Ω (planarDiv j_s) ω l := by
  rw [← omegaRadonScalar_smul, ← omegaRadonScalar_neg_fun, omegaRadonScalar_apply,
    omegaRadonScalar_apply]
  congr 1 with x; by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.smul_apply, smul_eq_mul,
      Pi.neg_apply, hpde x hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- Solved $\Omega$-Radon divergence relation for constant nonzero conductivity $\sigma \neq 0$:
if $\sigma \nabla \cdot e = -\nabla \cdot j^s$ on $\Omega$, then
$\mathcal{R}_\Omega\{\nabla \cdot e\}(\omega, l) =
-\sigma^{-1} \mathcal{R}_\Omega\{\nabla \cdot j^s\}(\omega, l)$. -/
theorem omegaRadonScalar_planarDiv_eq_neg_inv_mul {Ω : Set ℝ²} {σ : ℝ} (hσ : σ ≠ 0)
    {e j_s : ℝ² → ℝ²} (hpde : ∀ x ∈ Ω, σ * planarDiv e x = -planarDiv j_s x) (ω : 𝕊¹) (l : ℝ) :
    omegaRadonScalar Ω (planarDiv e) ω l = -σ⁻¹ * omegaRadonScalar Ω (planarDiv j_s) ω l := by
  have hmul := mul_omegaRadonScalar_planarDiv_eq_neg σ hpde ω l
  calc omegaRadonScalar Ω (planarDiv e) ω l
      = σ⁻¹ * (σ * omegaRadonScalar Ω (planarDiv e) ω l) := by field_simp [hσ]
    _ = σ⁻¹ * (-omegaRadonScalar Ω (planarDiv j_s) ω l) := by rw [hmul]
    _ = -σ⁻¹ * omegaRadonScalar Ω (planarDiv j_s) ω l := by ring

private lemma omegaRadonScalar_chordDomain_eq_intervalIntegral {Ω : Set ℝ²} (f : ℝ² → ℝ)
    (ω : 𝕊¹) (l : ℝ) {tₐ t_b : ℝ} (hab : tₐ ≤ t_b)
    (hslice : ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω ↔ t ∈ Set.Ioo tₐ t_b) :
    omegaRadonScalar Ω f ω l = ∫ t in tₐ..t_b, f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) := by
  have hind : (fun t : ℝ ↦ Ω.indicator f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) =
      (Set.Ioo tₐ t_b).indicator (fun t ↦ f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) := by
    ext t; by_cases ht : t ∈ Set.Ioo tₐ t_b
    · rw [Set.indicator_of_mem ((hslice t).mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt (hslice t).mp ht), Set.indicator_of_notMem ht]
  rw [omegaRadonScalar_apply, MeasureTheory.realRadonTransform_apply, hind,
    intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma omegaRadonScalar_chordDomain_eq_zero {Ω : Set ℝ²} (f : ℝ² → ℝ) (ω : 𝕊¹) (l : ℝ)
    (hdisj : ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∉ Ω) :
    omegaRadonScalar Ω f ω l = 0 := by
  have hind : (fun t : ℝ ↦ Ω.indicator f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)) =
      fun _ ↦ 0 := funext fun t ↦ Set.indicator_of_notMem (f := f) (hdisj t)
  rw [omegaRadonScalar_apply, MeasureTheory.realRadonTransform_apply, hind, integral_zero]

private lemma transverseIntegral_chordDomain_eq_intervalIntegral {Ω : Set ℝ²}
    {F : ℝ² → ℝ²} (hF : Continuous F) (ω : 𝕊¹) (l : ℝ) {tₐ t_b : ℝ} (hab : tₐ ≤ t_b)
    (hslice : ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω ↔ t ∈ Set.Ioo tₐ t_b) :
    transverseIntegral Ω F ω l =
      ∫ t in tₐ..t_b, ⟪ω.1, F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ := by
  have hint : ∀ k : Fin 2, IntervalIntegrable
      (fun t : ℝ ↦ (F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)).ofLp k) volume tₐ t_b :=
    fun k ↦ (((coordCLM k).continuous.comp hF).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
  rw [transverseIntegral_apply, inner_two_vec]; simp only [omegaRadonVec_ofLp]
  rw [omegaRadonScalar_chordDomain_eq_intervalIntegral _ ω l hab hslice,
    omegaRadonScalar_chordDomain_eq_intervalIntegral _ ω l hab hslice,
    ← intervalIntegral.integral_const_mul (ω.1.ofLp 0),
    ← intervalIntegral.integral_const_mul (ω.1.ofLp 1),
    ← intervalIntegral.integral_add ((hint 0).const_mul _) ((hint 1).const_mul _)]
  exact intervalIntegral.integral_congr fun t _ ↦ (inner_two_vec _ _).symm

private lemma transverseIntegral_chordDomain_eq_zero {Ω : Set ℝ²} (F : ℝ² → ℝ²) (ω : 𝕊¹) (l : ℝ)
    (hdisj : ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∉ Ω) :
    transverseIntegral Ω F ω l = 0 := by
  rw [transverseIntegral_apply, inner_two_vec]
  simp only [omegaRadonVec_ofLp, omegaRadonScalar_chordDomain_eq_zero _ ω l hdisj,
    mul_zero, add_zero]

private lemma continuous_transverseIntegral_chordDomain {Ω : Set ℝ²} {F : ℝ² → ℝ²}
    (hF : Continuous F) (ω : 𝕊¹) {l_min l_max : ℝ} (hl_le : l_min ≤ l_max) {tₐ t_b : ℝ → ℝ}
    (hslice_in : ∀ l ∈ Set.Ioo l_min l_max, tₐ l ≤ t_b l ∧
      ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω ↔ t ∈ Set.Ioo (tₐ l) (t_b l))
    (hslice_out : ∀ l, l ∉ Set.Ioo l_min l_max →
      ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∉ Ω)
    (hta_cont : ContinuousOn tₐ (Set.Icc l_min l_max))
    (htb_cont : ContinuousOn t_b (Set.Icc l_min l_max))
    (hjoin_min : tₐ l_min = t_b l_min) (hjoin_max : tₐ l_max = t_b l_max) :
    Continuous (transverseIntegral Ω F ω) := by
  let cl : ℝ → ℝ := fun l ↦ max l_min (min l_max l)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ l : ℝ, cl l ∈ Set.Icc l_min l_max :=
    fun l ↦ ⟨le_max_left _ _, max_le hl_le (min_le_left _ _)⟩
  have hta_ext : Continuous (fun l ↦ tₐ (cl l)) := hta_cont.comp_continuous hcl_cont hcl_mem
  have htb_ext : Continuous (fun l ↦ t_b (cl l)) := htb_cont.comp_continuous hcl_cont hcl_mem
  let g : ℝ × ℝ → ℝ := fun p ↦ ⟪ω.1, F (p.1 • ω.1 + p.2 • MeasureTheory.perpUnit2 ω.1)⟫_ℝ
  have hg : Continuous g := continuous_const.inner (hF.comp (continuous_lineMap ω))
  have hfun : transverseIntegral Ω F ω =
      fun l ↦ (∫ t in (0 : ℝ)..t_b (cl l), g (l, t)) - ∫ t in (0 : ℝ)..tₐ (cl l), g (l, t) := by
    ext l
    have hi_a : IntervalIntegrable (fun t ↦ g (l, t)) volume 0 (tₐ (cl l)) :=
      (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi_b : IntervalIntegrable (fun t ↦ g (l, t)) volume 0 (t_b (cl l)) :=
      (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    by_cases hl : l ∈ Set.Ioo l_min l_max
    · obtain ⟨hab, hsl⟩ := hslice_in l hl
      have hcl_eq : cl l = l := by dsimp [cl]; rw [min_eq_right hl.2.le, max_eq_right hl.1.le]
      rw [transverseIntegral_chordDomain_eq_intervalIntegral hF ω l hab hsl]
      rw [hcl_eq] at hi_a hi_b ⊢
      exact (intervalIntegral.integral_interval_sub_left hi_b hi_a).symm
    · rw [transverseIntegral_chordDomain_eq_zero F ω l (hslice_out l hl)]
      have hjoin : tₐ (cl l) = t_b (cl l) := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hl
        rcases hl with hle | hge
        · rw [show cl l = l_min by dsimp [cl]; rw [min_eq_right (hle.trans hl_le), max_eq_left hle],
            hjoin_min]
        · rw [show cl l = l_max by dsimp [cl]; rw [min_eq_left hge, max_eq_right hl_le], hjoin_max]
      rw [hjoin, sub_self]
  rw [hfun]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg htb_ext).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg hta_ext)

private lemma hasDerivAt_transverseIntegral_chordDomain {Ω : Set ℝ²} {F : ℝ² → ℝ²}
    (hF : ContDiff ℝ 1 F) (ω : 𝕊¹) {l_min l_max : ℝ} {tₐ t_b : ℝ → ℝ}
    (hslice_in : ∀ l ∈ Set.Ioo l_min l_max, tₐ l < t_b l ∧
      ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω ↔ t ∈ Set.Ioo (tₐ l) (t_b l))
    {l₀ tₐ' t_b' : ℝ} (hl₀ : l₀ ∈ Set.Ioo l_min l_max)
    (htₐ : HasDerivAt tₐ tₐ' l₀) (ht_b : HasDerivAt t_b t_b' l₀)
    (hbry_b : ⟪F (l₀ • ω.1 + t_b l₀ • MeasureTheory.perpUnit2 ω.1),
      t_b' • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0)
    (hbry_a : ⟪F (l₀ • ω.1 + tₐ l₀ • MeasureTheory.perpUnit2 ω.1),
      tₐ' • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0) :
    HasDerivAt (transverseIntegral Ω F ω) (omegaRadonScalar Ω (planarDiv F) ω l₀) l₀ := by
  obtain ⟨hab₀, hsl₀⟩ := hslice_in l₀ hl₀
  have hchord_hd := hasDerivAt_chordIntegral_transverse_eq_planarDiv ω htₐ ht_b hab₀
    isOpen_univ hF.contDiffOn (fun _ _ ↦ trivial) hbry_b hbry_a
  have hev : transverseIntegral Ω F ω =ᶠ[𝓝 l₀]
      fun l ↦ ∫ t in tₐ l..t_b l, ⟪ω.1, F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ := by
    filter_upwards [isOpen_Ioo.mem_nhds hl₀] with l hl
    exact transverseIntegral_chordDomain_eq_intervalIntegral hF.continuous ω l
      (hslice_in l hl).1.le (hslice_in l hl).2
  rw [omegaRadonScalar_chordDomain_eq_intervalIntegral (planarDiv F) ω l₀ hab₀.le hsl₀]
  exact hchord_hd.congr_of_eventuallyEq hev

/-- General bounded chord-domain transverse-source identity: for any domain $\Omega \subseteq
\mathbb{R}^2$ whose slices in direction $\omega$ are open chords $(t_a(l), t_b(l))$ over
$l \in (l_{\min}, l_{\max})$ with continuous endpoints meeting at $l_{\min}, l_{\max}$ and
differentiable on $(l_{\min}, l_{\max})$, if $\sigma \neq 0$, $e, j^s \in C^1(\mathbb{R}^2,
\mathbb{R}^2)$ satisfy $\sigma \nabla \cdot e = -\nabla \cdot j^s$ on $\Omega$ and homogeneous
Neumann tangential boundary conditions at $t_a(l), t_b(l)$, then
$I_L^\perp(e)(\omega, l) = -\sigma^{-1} I_L^\perp(j^s)(\omega, l)$ for every $l \in \mathbb{R}$. -/
theorem transverseIntegral_chordDomain_eq_neg_inv_mul {Ω : Set ℝ²} {σ : ℝ} (hσ : σ ≠ 0)
    {e j_s : ℝ² → ℝ²} (he : ContDiff ℝ 1 e) (hjs : ContDiff ℝ 1 j_s)
    (hpde : ∀ x ∈ Ω, σ * planarDiv e x = -planarDiv j_s x) (ω : 𝕊¹)
    {l_min l_max : ℝ} (hl_le : l_min ≤ l_max) {tₐ t_b : ℝ → ℝ}
    (hslice_in : ∀ l ∈ Set.Ioo l_min l_max, tₐ l < t_b l ∧
      ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω ↔ t ∈ Set.Ioo (tₐ l) (t_b l))
    (hslice_out : ∀ l, l ∉ Set.Ioo l_min l_max →
      ∀ t : ℝ, l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∉ Ω)
    (hta_cont : ContinuousOn tₐ (Set.Icc l_min l_max))
    (htb_cont : ContinuousOn t_b (Set.Icc l_min l_max))
    (hjoin_min : tₐ l_min = t_b l_min) (hjoin_max : tₐ l_max = t_b l_max)
    (hta_diff : ∀ l ∈ Set.Ioo l_min l_max, DifferentiableAt ℝ tₐ l)
    (htb_diff : ∀ l ∈ Set.Ioo l_min l_max, DifferentiableAt ℝ t_b l)
    (hbry_e_b : ∀ l ∈ Set.Ioo l_min l_max,
      ⟪e (l • ω.1 + t_b l • MeasureTheory.perpUnit2 ω.1),
        deriv t_b l • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0)
    (hbry_e_a : ∀ l ∈ Set.Ioo l_min l_max,
      ⟪e (l • ω.1 + tₐ l • MeasureTheory.perpUnit2 ω.1),
        deriv tₐ l • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0)
    (hbry_js_b : ∀ l ∈ Set.Ioo l_min l_max,
      ⟪j_s (l • ω.1 + t_b l • MeasureTheory.perpUnit2 ω.1),
        deriv t_b l • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0)
    (hbry_js_a : ∀ l ∈ Set.Ioo l_min l_max,
      ⟪j_s (l • ω.1 + tₐ l • MeasureTheory.perpUnit2 ω.1),
        deriv tₐ l • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0)
    (l : ℝ) :
    transverseIntegral Ω e ω l = -σ⁻¹ * transverseIntegral Ω j_s ω l := by
  have hslice_le : ∀ s ∈ Set.Ioo l_min l_max, tₐ s ≤ t_b s ∧
      ∀ t, s • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Ω ↔ t ∈ Set.Ioo (tₐ s) (t_b s) :=
    fun s hs ↦ ⟨(hslice_in s hs).1.le, (hslice_in s hs).2⟩
  let φ : ℝ → ℝ := fun s ↦ transverseIntegral Ω e ω s + σ⁻¹ * transverseIntegral Ω j_s ω s
  have hφ_cont : Continuous φ :=
    (continuous_transverseIntegral_chordDomain he.continuous ω hl_le hslice_le hslice_out
      hta_cont htb_cont hjoin_min hjoin_max).add
      (continuous_const.mul (continuous_transverseIntegral_chordDomain hjs.continuous ω hl_le
        hslice_le hslice_out hta_cont htb_cont hjoin_min hjoin_max))
  have hφ_out : ∀ s, s ∉ Set.Ioo l_min l_max → φ s = 0 := fun s hs ↦ by
    dsimp only [φ]
    rw [transverseIntegral_chordDomain_eq_zero e ω s (hslice_out s hs),
      transverseIntegral_chordDomain_eq_zero j_s ω s (hslice_out s hs)]; ring
  have hφ_deriv : ∀ s ∈ Set.Ioo l_min l_max, HasDerivAt φ 0 s := fun s hs ↦ by
    have hd_e := hasDerivAt_transverseIntegral_chordDomain he ω hslice_in hs
      (hta_diff s hs).hasDerivAt (htb_diff s hs).hasDerivAt (hbry_e_b s hs) (hbry_e_a s hs)
    have hd_js := hasDerivAt_transverseIntegral_chordDomain hjs ω hslice_in hs
      (hta_diff s hs).hasDerivAt (htb_diff s hs).hasDerivAt (hbry_js_b s hs) (hbry_js_a s hs)
    have hd_sum := hd_e.add (hd_js.const_mul σ⁻¹)
    have hval_zero : omegaRadonScalar Ω (planarDiv e) ω s +
        σ⁻¹ * omegaRadonScalar Ω (planarDiv j_s) ω s = 0 := by
      rw [omegaRadonScalar_planarDiv_eq_neg_inv_mul hσ hpde ω s]; ring
    rwa [hval_zero] at hd_sum
  have hφ_zero : φ l = 0 := by
    by_cases hl : l ∈ Set.Ioo l_min l_max
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hl.1
        hφ_cont.continuousOn fun s hs ↦ hφ_deriv s ⟨hs.1, hs.2.trans hl.2⟩
      have hdiff_zero : φ l - φ l_min = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hl.1.ne')
      linarith [hφ_out l_min (by simp)]
    · exact hφ_out l hl
  linarith [show φ l = transverseIntegral Ω e ω l + σ⁻¹ * transverseIntegral Ω j_s ω l from rfl]

end ChordDomainTransverseSource

section DiskTransverseSource

private lemma mem_ball_add_perpUnit2_iff (ω : 𝕊¹) {R l : ℝ} (hl : |l| ≤ R) (t : ℝ) :
    l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∈ Metric.ball (0 : ℝ²) R ↔
      t ∈ Set.Ioo (-Real.sqrt (R ^ 2 - l ^ 2)) (Real.sqrt (R ^ 2 - l ^ 2)) := by
  have hR0 : 0 ≤ R := (abs_nonneg l).trans hl
  have hnn : 0 ≤ R ^ 2 - l ^ 2 := by nlinarith [abs_le.mp hl]
  rw [Metric.mem_ball, dist_zero_right, Set.mem_Ioo, ← abs_lt]
  refine ⟨fun hm ↦ ?_, fun ht ↦ ?_⟩
  · have hsq : t ^ 2 < R ^ 2 - l ^ 2 := by
      have hn : ‖l • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ ^ 2 < R ^ 2 :=
        pow_lt_pow_left₀ hm (norm_nonneg _) two_ne_zero
      rw [norm_sq_smul_add_perpUnit2] at hn; linarith
    exact Real.sqrt_sq_eq_abs t ▸ Real.sqrt_lt_sqrt (sq_nonneg t) hsq
  · have hsq := sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)] :
      |t| < |Real.sqrt (R ^ 2 - l ^ 2)|)
    rw [Real.sq_sqrt hnn] at hsq
    have hnsq : ‖l • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ ^ 2 < R ^ 2 := by
      rw [norm_sq_smul_add_perpUnit2]; linarith
    by_contra hnot; rw [not_lt] at hnot; linarith [pow_le_pow_left₀ hR0 hnot 2]

private lemma notMem_ball_add_perpUnit2_of_le_abs (ω : 𝕊¹) {R : ℝ} (hR : 0 ≤ R) {l : ℝ}
    (hl : R ≤ |l|) (t : ℝ) :
    l • ω.1 + t • MeasureTheory.perpUnit2 ω.1 ∉ Metric.ball (0 : ℝ²) R := fun hm ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hm
  have hsq : R ^ 2 ≤ l ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hR hl 2
  have hn : ‖l • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ ^ 2 < R ^ 2 :=
    pow_lt_pow_left₀ hm (norm_nonneg _) two_ne_zero
  rw [norm_sq_smul_add_perpUnit2] at hn; nlinarith [sq_nonneg t]

/-- Interval-integral formula for `omegaRadonScalar` on the open disk $B(0, R)$ when $|l| < R$. -/
theorem omegaRadonScalar_ball_eq_intervalIntegral {R : ℝ} (f : ℝ² → ℝ) (ω : 𝕊¹)
    {l : ℝ} (hl : |l| < R) :
    omegaRadonScalar (Metric.ball 0 R) f ω l =
      ∫ t in (-Real.sqrt (R ^ 2 - l ^ 2))..Real.sqrt (R ^ 2 - l ^ 2),
        f (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) :=
  omegaRadonScalar_chordDomain_eq_intervalIntegral f ω l
    (by linarith [Real.sqrt_nonneg (R ^ 2 - l ^ 2)]) (mem_ball_add_perpUnit2_iff ω hl.le)

/-- Vanishing of `omegaRadonScalar` on $B(0, R)$ when $|l| \ge R$. -/
theorem omegaRadonScalar_ball_eq_zero_of_le_abs {R : ℝ} (hR : 0 ≤ R) (f : ℝ² → ℝ) (ω : 𝕊¹)
    {l : ℝ} (hl : R ≤ |l|) : omegaRadonScalar (Metric.ball 0 R) f ω l = 0 :=
  omegaRadonScalar_chordDomain_eq_zero f ω l (notMem_ball_add_perpUnit2_of_le_abs ω hR hl)

/-- Interval-integral formula for `longitudinalIntegral` on $B(0, R)$ when $|l| < R$. -/
theorem longitudinalIntegral_ball_eq_intervalIntegral {R : ℝ} {F : ℝ² → ℝ²} (hF : Continuous F)
    (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    longitudinalIntegral (Metric.ball 0 R) F ω l =
      ∫ t in (-Real.sqrt (R ^ 2 - l ^ 2))..Real.sqrt (R ^ 2 - l ^ 2),
        ⟪MeasureTheory.perpUnit2 ω.1, F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ := by
  have hint : ∀ k : Fin 2, IntervalIntegrable
      (fun t : ℝ ↦ (F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)).ofLp k) volume
      (-Real.sqrt (R ^ 2 - l ^ 2)) (Real.sqrt (R ^ 2 - l ^ 2)) := fun k ↦
    (((coordCLM k).continuous.comp hF).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
  rw [longitudinalIntegral_apply, inner_two_vec]; simp only [omegaRadonVec_ofLp]
  rw [omegaRadonScalar_ball_eq_intervalIntegral _ ω hl,
    omegaRadonScalar_ball_eq_intervalIntegral _ ω hl,
    ← intervalIntegral.integral_const_mul ((MeasureTheory.perpUnit2 ω.1).ofLp 0),
    ← intervalIntegral.integral_const_mul ((MeasureTheory.perpUnit2 ω.1).ofLp 1),
    ← intervalIntegral.integral_add ((hint 0).const_mul _) ((hint 1).const_mul _)]
  exact intervalIntegral.integral_congr fun t _ ↦ (inner_two_vec _ _).symm

/-- Interval-integral formula for `transverseIntegral` on $B(0, R)$ when $|l| < R$. -/
theorem transverseIntegral_ball_eq_intervalIntegral {R : ℝ} {F : ℝ² → ℝ²} (hF : Continuous F)
    (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    transverseIntegral (Metric.ball 0 R) F ω l =
      ∫ t in (-Real.sqrt (R ^ 2 - l ^ 2))..Real.sqrt (R ^ 2 - l ^ 2),
        ⟪ω.1, F (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ :=
  transverseIntegral_chordDomain_eq_intervalIntegral hF ω l
    (by linarith [Real.sqrt_nonneg (R ^ 2 - l ^ 2)]) (mem_ball_add_perpUnit2_iff ω hl.le)

/-- Vanishing of `transverseIntegral` on $B(0, R)$ when $|l| \ge R$. -/
theorem transverseIntegral_ball_eq_zero_of_le_abs {R : ℝ} (hR : 0 ≤ R) (F : ℝ² → ℝ²) (ω : 𝕊¹)
    {l : ℝ} (hl : R ≤ |l|) : transverseIntegral (Metric.ball 0 R) F ω l = 0 :=
  transverseIntegral_chordDomain_eq_zero F ω l (notMem_ball_add_perpUnit2_of_le_abs ω hR hl)

private lemma hasDerivAt_ballChordHalfLength {R l₀ : ℝ} (hl₀ : |l₀| < R) :
    HasDerivAt (fun l : ℝ ↦ Real.sqrt (R ^ 2 - l ^ 2))
      (-l₀ / Real.sqrt (R ^ 2 - l₀ ^ 2)) l₀ := by
  have hpos : 0 < R ^ 2 - l₀ ^ 2 := by
    have : |l₀| ^ 2 < R ^ 2 := pow_lt_pow_left₀ hl₀ (abs_nonneg l₀) two_ne_zero
    rw [sq_abs] at this; linarith
  have hL₀ : 0 < Real.sqrt (R ^ 2 - l₀ ^ 2) := Real.sqrt_pos.mpr hpos
  have hinner : HasDerivAt (fun l : ℝ ↦ R ^ 2 - l ^ 2) (0 - 2 * l₀) l₀ := by
    convert (hasDerivAt_const l₀ (R ^ 2)).sub (hasDerivAt_pow 2 l₀) using 1; simp
  convert hinner.sqrt hpos.ne' using 1; field_simp [hL₀.ne']; ring

private lemma ball_chord_boundary_orthogonal {R : ℝ} {F : ℝ² → ℝ²}
    (hbry : ∀ x, ‖x‖ = R → ⟪F x, x⟫_ℝ = 0) (ω : 𝕊¹) {l₀ : ℝ} (hl₀ : |l₀| < R) :
    let L := Real.sqrt (R ^ 2 - l₀ ^ 2)
    ⟪F (l₀ • ω.1 + L • MeasureTheory.perpUnit2 ω.1),
        (-l₀ / L) • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0 ∧
      ⟪F (l₀ • ω.1 + (-L) • MeasureTheory.perpUnit2 ω.1),
        (l₀ / L) • ω.1 - MeasureTheory.perpUnit2 ω.1⟫_ℝ = 0 := by
  intro L
  have hR0 : 0 ≤ R := (abs_nonneg l₀).trans hl₀.le
  have hpos : 0 < R ^ 2 - l₀ ^ 2 := by
    have : |l₀| ^ 2 < R ^ 2 := pow_lt_pow_left₀ hl₀ (abs_nonneg l₀) two_ne_zero
    rw [sq_abs] at this; linarith
  have hL₀ : 0 < L := Real.sqrt_pos.mpr hpos
  have hnorm_pt : ∀ t : ℝ, t = L ∨ t = -L →
      ‖l₀ • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ = R := fun t ht ↦ by
    have hsq : ‖l₀ • ω.1 + t • MeasureTheory.perpUnit2 ω.1‖ ^ 2 = R ^ 2 := by
      rw [norm_sq_smul_add_perpUnit2]
      rcases ht with rfl | rfl <;> simp [L, Real.sq_sqrt hpos.le]
    nlinarith [norm_nonneg (l₀ • ω.1 + t • MeasureTheory.perpUnit2 ω.1), hR0]
  refine ⟨?_, ?_⟩
  · have hvec : (-l₀ / L) • ω.1 - MeasureTheory.perpUnit2 ω.1 =
        (-L⁻¹) • (l₀ • ω.1 + L • MeasureTheory.perpUnit2 ω.1) := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hL₀.ne']; ring
    rw [hvec, inner_smul_right, hbry _ (hnorm_pt L (Or.inl rfl)), mul_zero]
  · have hvec : (l₀ / L) • ω.1 - MeasureTheory.perpUnit2 ω.1 =
        L⁻¹ • (l₀ • ω.1 + (-L) • MeasureTheory.perpUnit2 ω.1) := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hL₀.ne']; ring
    rw [hvec, inner_smul_right, hbry _ (hnorm_pt (-L) (Or.inr rfl)), mul_zero]

/-- Continuity of $l \mapsto I_L^\perp(l, \omega)$ on $\mathbb{R}$ for $B(0, R)$ ($R > 0$). -/
theorem continuous_transverseIntegral_ball {R : ℝ} (hR : 0 < R) {F : ℝ² → ℝ²}
    (hF : Continuous F) (ω : 𝕊¹) :
    Continuous (transverseIntegral (Metric.ball 0 R) F ω) := by
  let L : ℝ → ℝ := fun l ↦ Real.sqrt (R ^ 2 - l ^ 2)
  have hL_cont : Continuous L := by fun_prop
  exact continuous_transverseIntegral_chordDomain hF ω (l_min := -R) (l_max := R) (by linarith)
    (tₐ := fun l ↦ -L l) (t_b := L)
    (fun l hl ↦ ⟨by linarith [Real.sqrt_nonneg (R ^ 2 - l ^ 2)],
      mem_ball_add_perpUnit2_iff ω (abs_lt.mpr hl).le⟩)
    (fun l hl ↦ notMem_ball_add_perpUnit2_of_le_abs ω hR.le
      (le_of_not_gt fun habs ↦ hl (abs_lt.mp habs)))
    hL_cont.neg.continuousOn hL_cont.continuousOn (by simp [L]) (by simp [L])

/-- Differentiability of the disk transverse integral for $|l_0| < R$ under the homogeneous
Neumann tangential boundary condition $\langle F(x), x \rangle = 0$ on $\|x\| = R$. -/
theorem hasDerivAt_transverseIntegral_ball {R : ℝ} {F : ℝ² → ℝ²} (hF : ContDiff ℝ 1 F)
    (hbry : ∀ x, ‖x‖ = R → ⟪F x, x⟫_ℝ = 0) (ω : 𝕊¹) {l₀ : ℝ} (hl₀ : |l₀| < R) :
    HasDerivAt (transverseIntegral (Metric.ball 0 R) F ω)
      (omegaRadonScalar (Metric.ball 0 R) (planarDiv F) ω l₀) l₀ := by
  let L : ℝ → ℝ := fun l ↦ Real.sqrt (R ^ 2 - l ^ 2)
  have hL_deriv : HasDerivAt L (-l₀ / L l₀) l₀ := hasDerivAt_ballChordHalfLength hl₀
  have hLa_deriv : HasDerivAt (fun l ↦ -L l) (l₀ / L l₀) l₀ := by
    convert hL_deriv.neg using 1; ring
  obtain ⟨hb_orth, ha_orth⟩ := ball_chord_boundary_orthogonal hbry ω hl₀
  refine hasDerivAt_transverseIntegral_chordDomain hF ω (l_min := -R) (l_max := R)
    (tₐ := fun l ↦ -L l) (t_b := L) (fun l hl ↦ ?_) (abs_lt.mp hl₀) hLa_deriv hL_deriv
    hb_orth ha_orth
  have hpos : 0 < R ^ 2 - l ^ 2 := by
    have : |l| ^ 2 < R ^ 2 := pow_lt_pow_left₀ (abs_lt.mpr hl) (abs_nonneg l) two_ne_zero
    rw [sq_abs] at this; linarith
  exact ⟨by linarith [Real.sqrt_pos.mpr hpos], mem_ball_add_perpUnit2_iff ω (abs_lt.mpr hl).le⟩

/-- Derivative identity on $B(0, R)$: for $|l| < R$,
$\partial_l I_L^\perp(l, \omega) = \mathcal{R}_{B(0, R)}(\nabla \cdot F)(\omega, l)$. -/
theorem deriv_transverseIntegral_ball_eq {R : ℝ} {F : ℝ² → ℝ²} (hF : ContDiff ℝ 1 F)
    (hbry : ∀ x, ‖x‖ = R → ⟪F x, x⟫_ℝ = 0) (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    deriv (transverseIntegral (Metric.ball 0 R) F ω) l =
      omegaRadonScalar (Metric.ball 0 R) (planarDiv F) ω l :=
  (hasDerivAt_transverseIntegral_ball hF hbry ω hl).deriv

/-- Derivative relation between the disk transverse line integrals of $e$ and $j^s$ for
$|l| < R$ under $\sigma \nabla \cdot e = -\nabla \cdot j^s$ on $B(0, R)$ ($\sigma \neq 0$) and
homogeneous Neumann boundary conditions:
$\partial_l I_L^\perp(e)(\omega, l) = -\sigma^{-1} \partial_l I_L^\perp(j^s)(\omega, l)$. -/
theorem deriv_transverseIntegral_ball_eq_neg_inv_mul {R σ : ℝ} (hσ : σ ≠ 0) {e j_s : ℝ² → ℝ²}
    (he : ContDiff ℝ 1 e) (hjs : ContDiff ℝ 1 j_s)
    (hpde : ∀ x ∈ Metric.ball (0 : ℝ²) R, σ * planarDiv e x = -planarDiv j_s x)
    (hbry_e : ∀ x, ‖x‖ = R → ⟪e x, x⟫_ℝ = 0) (hbry_js : ∀ x, ‖x‖ = R → ⟪j_s x, x⟫_ℝ = 0)
    (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    deriv (transverseIntegral (Metric.ball 0 R) e ω) l =
      -σ⁻¹ * deriv (transverseIntegral (Metric.ball 0 R) j_s ω) l := by
  rw [deriv_transverseIntegral_ball_eq he hbry_e ω hl,
    deriv_transverseIntegral_ball_eq hjs hbry_js ω hl,
    omegaRadonScalar_planarDiv_eq_neg_inv_mul hσ hpde ω l]

/-- Disk specialization of longitudinal chord potential substitution on $B(0, R)$ ($|l| < R$):
`longitudinalIntegral (Metric.ball 0 R) (-gradient u) ω l = u x_a - u x_b`. -/
theorem longitudinalIntegral_ball_neg_gradient {R : ℝ} {u : ℝ² → ℝ} (hu : ContDiff ℝ 1 u)
    (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    let L := Real.sqrt (R ^ 2 - l ^ 2)
    longitudinalIntegral (Metric.ball 0 R) (-gradient u) ω l =
      u (l • ω.1 + (-L) • MeasureTheory.perpUnit2 ω.1) -
        u (l • ω.1 + L • MeasureTheory.perpUnit2 ω.1) := by
  intro L
  rw [longitudinalIntegral_ball_eq_intervalIntegral (hu.continuous_gradient one_ne_zero).neg ω hl]
  have hcongr : (∫ t in (-L)..L,
        ⟪MeasureTheory.perpUnit2 ω.1, (-gradient u) (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ)
      = ∫ t in (-L)..L,
        ⟪-gradient u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1),
          MeasureTheory.perpUnit2 ω.1⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.neg_apply, real_inner_comm]
  rw [hcongr, chord_longitudinalIntegral_eq_potential_sub hu ω l (-L) L]

/-- Disk specialization of transverse chord coordinate substitution on $B(0, R)$ ($|l| < R$). -/
theorem transverseIntegral_ball_neg_gradient_eq_coord {R : ℝ} {u : ℝ² → ℝ} (hu : ContDiff ℝ 1 u)
    (ω : 𝕊¹) {l : ℝ} (hl : |l| < R) :
    let L := Real.sqrt (R ^ 2 - l ^ 2)
    transverseIntegral (Metric.ball 0 R) (-gradient u) ω l =
      ∫ t in (-L)..L,
        (-(fderiv ℝ u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) (EuclideanSpace.single 0 1)) *
            (MeasureTheory.perpUnit2 ω.1).ofLp 1 +
          (fderiv ℝ u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1) (EuclideanSpace.single 1 1)) *
            (MeasureTheory.perpUnit2 ω.1).ofLp 0) := by
  intro L
  rw [transverseIntegral_ball_eq_intervalIntegral (hu.continuous_gradient one_ne_zero).neg ω hl]
  have hcongr : (∫ t in (-L)..L,
        ⟪ω.1, (-gradient u) (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1)⟫_ℝ) =
      ∫ t in (-L)..L, ⟪-gradient u (l • ω.1 + t • MeasureTheory.perpUnit2 ω.1), ω.1⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [Pi.neg_apply, real_inner_comm]
  rw [hcongr, chord_transverseIntegral_eq_coord u ω l (-L) L]

/-- Bounded-domain transverse-source identity on $B(0, R)$ ($R > 0$): for $\sigma \neq 0$,
$e, j^s \in C^1(\mathbb{R}^2, \mathbb{R}^2)$ satisfying $\sigma \nabla \cdot e = -\nabla \cdot j^s$
on $B(0, R)$ and homogeneous Neumann boundary conditions
$\langle e(x), x \rangle = \langle j^s(x), x \rangle = 0$ on $\|x\| = R$,
$I_L^\perp(e)(\omega, l) = -\sigma^{-1} I_L^\perp(j^s)(\omega, l)$ for all $\omega$ and $l$. -/
theorem transverseIntegral_ball_eq_neg_inv_mul {R σ : ℝ} (hR : 0 < R) (hσ : σ ≠ 0)
    {e j_s : ℝ² → ℝ²} (he : ContDiff ℝ 1 e) (hjs : ContDiff ℝ 1 j_s)
    (hpde : ∀ x ∈ Metric.ball (0 : ℝ²) R, σ * planarDiv e x = -planarDiv j_s x)
    (hbry_e : ∀ x, ‖x‖ = R → ⟪e x, x⟫_ℝ = 0) (hbry_js : ∀ x, ‖x‖ = R → ⟪j_s x, x⟫_ℝ = 0)
    (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral (Metric.ball 0 R) e ω l =
      -σ⁻¹ * transverseIntegral (Metric.ball 0 R) j_s ω l := by
  let L : ℝ → ℝ := fun s ↦ Real.sqrt (R ^ 2 - s ^ 2)
  have hL_cont : Continuous L := by fun_prop
  have hL_hd : ∀ s ∈ Set.Ioo (-R) R, HasDerivAt L (-s / L s) s :=
    fun s hs ↦ hasDerivAt_ballChordHalfLength (abs_lt.mpr hs)
  have hLa_hd : ∀ s ∈ Set.Ioo (-R) R, HasDerivAt (fun r ↦ -L r) (s / L s) s := fun s hs ↦ by
    convert (hL_hd s hs).neg using 1; ring
  refine transverseIntegral_chordDomain_eq_neg_inv_mul hσ he hjs hpde ω
    (l_min := -R) (l_max := R) (by linarith) (tₐ := fun s ↦ -L s) (t_b := L) (fun s hs ↦ ?_)
    (fun s hs ↦ notMem_ball_add_perpUnit2_of_le_abs ω hR.le
      (le_of_not_gt fun habs ↦ hs (abs_lt.mp habs)))
    hL_cont.neg.continuousOn hL_cont.continuousOn (by simp [L]) (by simp [L])
    (fun s hs ↦ (hLa_hd s hs).differentiableAt) (fun s hs ↦ (hL_hd s hs).differentiableAt)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) l
  · have hpos : 0 < R ^ 2 - s ^ 2 := by
      have : |s| ^ 2 < R ^ 2 := pow_lt_pow_left₀ (abs_lt.mpr hs) (abs_nonneg s) two_ne_zero
      rw [sq_abs] at this; linarith
    exact ⟨by linarith [Real.sqrt_pos.mpr hpos], mem_ball_add_perpUnit2_iff ω (abs_lt.mpr hs).le⟩
  · rw [(hL_hd s hs).deriv]; exact (ball_chord_boundary_orthogonal hbry_e ω (abs_lt.mpr hs)).1
  · rw [(hLa_hd s hs).deriv]; exact (ball_chord_boundary_orthogonal hbry_e ω (abs_lt.mpr hs)).2
  · rw [(hL_hd s hs).deriv]; exact (ball_chord_boundary_orthogonal hbry_js ω (abs_lt.mpr hs)).1
  · rw [(hLa_hd s hs).deriv]; exact (ball_chord_boundary_orthogonal hbry_js ω (abs_lt.mpr hs)).2

/-- Specialization of `transverseIntegral_ball_eq_neg_inv_mul` when the primary current source
$j^s$ vanishes identically on $\|x\| = R$. -/
theorem transverseIntegral_ball_eq_neg_inv_mul_of_sphere_zero {R σ : ℝ} (hR : 0 < R) (hσ : σ ≠ 0)
    {e j_s : ℝ² → ℝ²} (he : ContDiff ℝ 1 e) (hjs : ContDiff ℝ 1 j_s)
    (hpde : ∀ x ∈ Metric.ball (0 : ℝ²) R, σ * planarDiv e x = -planarDiv j_s x)
    (hbry_e : ∀ x, ‖x‖ = R → ⟪e x, x⟫_ℝ = 0) (hsphere_js : ∀ x, ‖x‖ = R → j_s x = 0)
    (ω : 𝕊¹) (l : ℝ) :
    transverseIntegral (Metric.ball 0 R) e ω l =
      -σ⁻¹ * transverseIntegral (Metric.ball 0 R) j_s ω l :=
  transverseIntegral_ball_eq_neg_inv_mul hR hσ he hjs hpde hbry_e
    (fun x hx ↦ by simp [hsphere_js x hx]) ω l

end DiskTransverseSource

section UnitDiskWitness

/-- Smooth quartic radial potential $u(x) = \frac{1}{4}(\|x\|^2 - 1)^2$ on $\mathbb{R}^2$ whose
negative gradient $e = -\nabla u$ has non-zero divergence inside $B(0, 1)$ and satisfies the
homogeneous Neumann boundary condition on $\|x\| = 1$. -/
noncomputable def unitDiskRadialPotential (x : ℝ²) : ℝ := (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2

lemma unitDiskRadialPotential_def :
    unitDiskRadialPotential = fun x : ℝ² ↦ (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2 := by rfl

@[simp, grind =] theorem unitDiskRadialPotential_apply (x : ℝ²) :
    unitDiskRadialPotential x = (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) ^ 2 := by rfl

/-- Explicit non-zero-divergence irrotational vector field $e(x) = (1 - \|x\|^2) x = -\nabla u(x)$
on $B(0, 1)$. -/
noncomputable def unitDiskRadialField (x : ℝ²) : ℝ² := (1 - ‖x‖ ^ 2) • x

lemma unitDiskRadialField_def : unitDiskRadialField = fun x : ℝ² ↦ (1 - ‖x‖ ^ 2) • x := by rfl

@[simp, grind =] theorem unitDiskRadialField_apply (x : ℝ²) :
    unitDiskRadialField x = (1 - ‖x‖ ^ 2) • x := by rfl

private lemma unitDiskRadialField_coord (x : ℝ²) :
    unitDiskRadialField x = (1 - (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) • x := by
  rw [unitDiskRadialField_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

/-- Smoothness ($C^n$ for all $n$) of `unitDiskRadialField`. -/
theorem contDiff_unitDiskRadialField {n : WithTop ℕ∞} : ContDiff ℝ n unitDiskRadialField := by
  have hfun : unitDiskRadialField =
      fun x : ℝ² ↦ (1 - ((coordCLM 0 x) ^ 2 + (coordCLM 1 x) ^ 2)) • x := by
    ext x i; rw [unitDiskRadialField_coord]; rfl
  rw [hfun]
  exact (contDiff_const.sub (((coordCLM 0).contDiff.pow 2).add
    ((coordCLM 1).contDiff.pow 2))).smul contDiff_id

/-- Identity `unitDiskRadialField x = -gradient unitDiskRadialPotential x`. -/
theorem unitDiskRadialField_eq (x : ℝ²) :
    unitDiskRadialField x = -gradient unitDiskRadialPotential x := by
  let g : ℝ² → ℝ := fun y ↦ 2 / 2 * ‖y‖ ^ 2 + (-1)
  have hg : HasGradientAt g ((2 : ℝ) • x) x := TauCeti.hasGradientAt_mul_norm_sq_add 2 (-1) x
  have hf : HasDerivAt (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ 2) ((1 / 4 : ℝ) * (2 * g x)) (g x) := by
    convert (hasDerivAt_pow 2 (g x)).const_mul (1 / 4 : ℝ) using 1; ring
  have hcomp := hf.comp_hasGradientAt hg
  have hfun : (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ 2) ∘ g = unitDiskRadialPotential := by
    ext y; simp [g, unitDiskRadialPotential_apply]; ring
  rw [hfun] at hcomp; rw [hcomp.gradient, unitDiskRadialField_apply]
  ext i; simp only [g, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Homogeneous Neumann boundary condition: `unitDiskRadialField` vanishes on $\|x\| = 1$. -/
theorem inner_unitDiskRadialField_eq_zero_on_sphere {x : ℝ²} (hx : ‖x‖ = 1) :
    ⟪unitDiskRadialField x, x⟫_ℝ = 0 := by simp [unitDiskRadialField_apply, hx]

/-- Explicit non-zero divergence $\nabla \cdot e(x) = 2 - 4 \|x\|^2$ of `unitDiskRadialField`. -/
theorem planarDiv_unitDiskRadialField (x : ℝ²) :
    planarDiv unitDiskRadialField x = 2 - 4 * ‖x‖ ^ 2 := by
  have c0 := (coordCLM 0).hasFDerivAt (x := x); have c1 := (coordCLM 1).hasFDerivAt (x := x)
  have hd0 : HasFDerivAt (fun y : ℝ² ↦ (unitDiskRadialField y).ofLp 0)
      ((1 - 3 * x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) • coordCLM 0 -
        (2 * x.ofLp 0 * x.ofLp 1) • coordCLM 1) x := by
    have h0 : (fun y : ℝ² ↦ (unitDiskRadialField y).ofLp 0) =
        fun y ↦ coordCLM 0 y - (coordCLM 0 y) ^ 3 - coordCLM 0 y * (coordCLM 1 y) ^ 2 := by
      ext y; rw [unitDiskRadialField_coord]
      simp only [PiLp.smul_apply, smul_eq_mul, coordCLM_apply]; ring
    rw [h0]; convert (c0.sub (c0.pow 3)).sub (c0.mul (c1.pow 2)) using 1
    ext v; simp only [sub_apply, add_apply, smul_apply, coordCLM_apply, smul_eq_mul]; ring
  have hd1 : HasFDerivAt (fun y : ℝ² ↦ (unitDiskRadialField y).ofLp 1)
      ((-(2 * x.ofLp 0 * x.ofLp 1)) • coordCLM 0 +
        (1 - x.ofLp 0 ^ 2 - 3 * x.ofLp 1 ^ 2) • coordCLM 1) x := by
    have h1 : (fun y : ℝ² ↦ (unitDiskRadialField y).ofLp 1) =
        fun y ↦ coordCLM 1 y - (coordCLM 0 y) ^ 2 * coordCLM 1 y - (coordCLM 1 y) ^ 3 := by
      ext y; rw [unitDiskRadialField_coord]
      simp only [PiLp.smul_apply, smul_eq_mul, coordCLM_apply]; ring
    rw [h1]; convert (c1.sub ((c0.pow 2).mul c1)).sub (c1.pow 3) using 1
    ext v; simp only [sub_apply, add_apply, smul_apply, coordCLM_apply, smul_eq_mul]; ring
  have hdiff : DifferentiableAt ℝ unitDiskRadialField x :=
    (contDiff_unitDiskRadialField (n := 1)).differentiable one_ne_zero x
  have hs00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by simp
  have hs01 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
  have hs10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by simp
  have hs11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by simp
  rw [planarDiv_apply, ← fderiv_comp_ofLp_apply hdiff 0, ← fderiv_comp_ofLp_apply hdiff 1,
    hd0.fderiv, hd1.fderiv, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [sub_apply, add_apply, smul_apply, coordCLM_apply, hs00, hs01, hs10, hs11,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring

/-- Explicit evaluation of $\partial_l I_L^\perp(l, \omega)$ on the unit disk $B(0, 1)$ for
`unitDiskRadialField`, which has non-zero interior divergence $\nabla \cdot e(0) = 2$. -/
theorem deriv_transverseIntegral_ball_unitDiskRadialField (ω : 𝕊¹) {l : ℝ} (hl : |l| < 1) :
    planarDiv unitDiskRadialField 0 = 2 ∧
      deriv (transverseIntegral (Metric.ball 0 1) unitDiskRadialField ω) l =
        omegaRadonScalar (Metric.ball 0 1) (fun x ↦ 2 - 4 * ‖x‖ ^ 2) ω l := by
  refine ⟨by rw [planarDiv_unitDiskRadialField]; simp, ?_⟩
  rw [deriv_transverseIntegral_ball_eq contDiff_unitDiskRadialField
    (fun _ hx ↦ inner_unitDiskRadialField_eq_zero_on_sphere hx) ω hl]
  congr 1; ext x; exact planarDiv_unitDiskRadialField x

/-- Explicit unit-disk instantiation of `transverseIntegral_ball_eq_neg_inv_mul` with $R = 1$,
$\sigma = 2$, $e = \mathrm{unitDiskRadialField}$, and $j^s = -2 e$, satisfying
$\nabla \cdot e(0) = 2$ and $I_L^\perp(e)(\omega_0, 1/2) \neq 0$. -/
theorem transverseIntegral_ball_unitDiskRadial_source_witness :
    let e := unitDiskRadialField
    let j_s : ℝ² → ℝ² := (-2 : ℝ) • e
    let ω₀ := MeasureTheory.unitCircleMap 0
    planarDiv e 0 = 2 ∧
      (∀ x ∈ Metric.ball (0 : ℝ²) 1, (2 : ℝ) * planarDiv e x = -planarDiv j_s x) ∧
      (∀ x, ‖x‖ = 1 → ⟪e x, x⟫_ℝ = 0 ∧ j_s x = 0) ∧
      (∀ ω l, transverseIntegral (Metric.ball 0 1) e ω l =
        -(2 : ℝ)⁻¹ * transverseIntegral (Metric.ball 0 1) j_s ω l) ∧
      transverseIntegral (Metric.ball 0 1) e ω₀ (1 / 2) ≠ 0 := by
  intro e j_s ω₀
  have hpde : ∀ x ∈ Metric.ball (0 : ℝ²) 1, (2 : ℝ) * planarDiv e x = -planarDiv j_s x :=
    fun x _ ↦ by dsimp only [j_s]; rw [planarDiv_smul]; ring
  have hbry : ∀ x, ‖x‖ = 1 → ⟪e x, x⟫_ℝ = 0 ∧ j_s x = 0 := fun x hx ↦
    ⟨inner_unitDiskRadialField_eq_zero_on_sphere hx,
      by simp [j_s, e, unitDiskRadialField_apply, hx]⟩
  have hrel := transverseIntegral_ball_eq_neg_inv_mul_of_sphere_zero zero_lt_one two_ne_zero
    contDiff_unitDiskRadialField (contDiff_unitDiskRadialField.const_smul (-2 : ℝ))
    hpde (fun x hx ↦ (hbry x hx).1) (fun x hx ↦ (hbry x hx).2)
  refine ⟨by rw [planarDiv_unitDiskRadialField]; simp, hpde, hbry, hrel, ?_⟩
  rw [transverseIntegral_ball_eq_intervalIntegral
    (contDiff_unitDiskRadialField (n := 1)).continuous ω₀ (by norm_num : |(1 / 2 : ℝ)| < 1)]
  set L : ℝ := Real.sqrt (1 ^ 2 - (1 / 2 : ℝ) ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by norm_num)
  have hL_sq : L ^ 2 = 3 / 4 := by dsimp [L]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hint_pos : 0 < ∫ t in (-L)..L,
      ⟪ω₀.1, e ((1 / 2 : ℝ) • ω₀.1 + t • MeasureTheory.perpUnit2 ω₀.1)⟫_ℝ := by
    have hpt : ∀ t : ℝ, ⟪ω₀.1, e ((1 / 2 : ℝ) • ω₀.1 + t • MeasureTheory.perpUnit2 ω₀.1)⟫_ℝ =
        (3 / 8 : ℝ) - (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
      have hin : ⟪ω₀.1, (1 / 2 : ℝ) • ω₀.1 + t • MeasureTheory.perpUnit2 ω₀.1⟫_ℝ = 1 / 2 := by
        rw [real_inner_comm]; exact inner_add_smul_perpUnit2 ω₀ (1 / 2) t
      dsimp only [e]
      rw [unitDiskRadialField_apply, real_inner_smul_right, norm_sq_smul_add_perpUnit2, hin]; ring
    simp_rw [hpt]
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 8 : ℝ)) volume (-L) L :=
      intervalIntegrable_const
    have hc2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) volume (-L) L :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc1 hc2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]
    rw [show L ^ (2 + 1) - (-L) ^ (2 + 1) = 2 * L * L ^ 2 by ring, hL_sq]; linarith
  exact hint_pos.ne'

end UnitDiskWitness

end Papers.arxiv_2407_17918
