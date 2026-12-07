module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v3), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Dominated Convergence in Probability and $L^2$ Concentration Helpers

This module formalizes Lemma 5 (`\label{DOM}` — Dominated convergence in probability) from
Appendix A of Jansson and Cronie (`arXiv:2405.19523v3`), together with $L^p$ upgrades and
$L^2$-to-in-probability and Minkowski integral helpers used in Theorems 2 and 3.

## Main declarations

- `Papers.«arxiv-2405.19523».tendsto_eLpNorm_sub_of_tendstoInMeasure`: Dominated convergence in
  probability in $L^p$ (`1 ≤ p < ∞`) on a finite measure space.
- `Papers.«arxiv-2405.19523».tendsto_integral_norm_sub_of_tendstoInMeasure`: $L^1$ dominated
  convergence in probability ($\mathbb{E}[\|Y_n - Y\|] \to 0$).
- `Papers.«arxiv-2405.19523».tendsto_integral_of_tendstoInMeasure`: expectation convergence
  under dominated convergence in probability ($\mathbb{E}[Y_n] \to \mathbb{E}[Y]$).
- `Papers.«arxiv-2405.19523».tendstoInMeasure_of_tendsto_integral_abs`: Markov's inequality
  bridge from $L^1$ convergence to convergence in probability.
- `Papers.«arxiv-2405.19523».tendstoInMeasure_of_tendsto_integral_sq`: Chebyshev's inequality
  bridge from $L^2$ convergence to convergence in probability.
- `Papers.«arxiv-2405.19523».integral_setIntegral_sq_le_sq_setIntegral`: Cauchy–Schwarz /
  Minkowski $L^2$ integral bound over a measurable domain $A$.

## Source correspondence

- `main.tex` (`arXiv:2405.19523v3`), Appendix A.1, Lemma 5
  (`\label{DOM}`).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_19523

/-- **Dominated convergence in probability ($L^p$ form)**: if
`Y n → Ylim` in measure (`TendstoInMeasure P Y atTop Ylim`), `Y n` are a.e. strongly measurable,
and `‖Y n ω‖ ≤ Z ω` `P`-a.e. for some `Z ∈ L^p(P)` with `p < ∞`, then
`eLpNorm (Y n - Ylim) p P → 0`. -/
theorem tendsto_eLpNorm_sub_of_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp_top : p ≠ ∞)
    {Y : ℕ → Ω → E} {Ylim : Ω → E} {Z : Ω → ℝ}
    (hYm : ∀ n, AEStronglyMeasurable (Y n) P)
    (hZ : MemLp Z p P) (hdom : ∀ n, ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ Z ω)
    (hconv : TendstoInMeasure P Y atTop Ylim) :
    Tendsto (fun n ↦ eLpNorm (Y n - Ylim) p P) atTop (𝓝 0) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsub : TendstoInMeasure P (Y ∘ ns) atTop Ylim := hconv.comp hns
  obtain ⟨ms, _, hms_ae⟩ := hsub.exists_seq_tendsto_ae
  have hae_dom_sub : ∀ k, ∀ᵐ ω ∂P, ‖Y (ns (ms k)) ω‖ ≤ Z ω := fun k ↦ hdom (ns (ms k))
  have hae_lim : ∀ᵐ ω ∂P, ‖Ylim ω‖ ≤ Z ω := by
    filter_upwards [ae_all_iff.mpr hae_dom_sub, hms_ae] with ω hω hlim
    exact le_of_tendsto hlim.norm (Eventually.of_forall fun k ↦ hω k)
  have hbound : ∀ k, ∀ᵐ ω ∂P, ‖Y (ns (ms k)) ω - Ylim ω‖ₑ ≤ (2 : ℝ≥0) * ‖Z ω‖ₑ := by
    intro k
    filter_upwards [hae_dom_sub k, hae_lim] with ω h1 h2
    have hZ0 : 0 ≤ Z ω := (norm_nonneg _).trans h1
    have hnorm : ‖Y (ns (ms k)) ω - Ylim ω‖ ≤ 2 * ‖Z ω‖ := by
      calc ‖Y (ns (ms k)) ω - Ylim ω‖
          ≤ ‖Y (ns (ms k)) ω‖ + ‖Ylim ω‖ := norm_sub_le _ _
        _ ≤ Z ω + Z ω := add_le_add h1 h2
        _ = 2 * ‖Z ω‖ := by rw [Real.norm_of_nonneg hZ0]; ring
    have hnorm' : ‖Y (ns (ms k)) ω - Ylim ω‖₊ ≤ (2 : ℝ≥0) * ‖Z ω‖₊ := by
      simpa [← NNReal.coe_le_coe] using hnorm
    simpa [eNorm_eq_nnNorm, ENNReal.coe_mul] using ENNReal.coe_le_coe.mpr hnorm'
  exact ⟨ms, TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp_top
    (Eventually.of_forall fun k ↦ hYm (ns (ms k))) hZ (Eventually.of_forall hbound) hms_ae⟩

/-- **Dominated convergence in probability ($L^1$ norm difference)**: if `Y n → Ylim` in measure
and `‖Y n ω‖ ≤ Z ω` `P`-a.e. for integrable `Z`, then
`∫ ω, ‖Y n ω - Ylim ω‖ ∂P → 0`. -/
theorem tendsto_integral_norm_sub_of_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E]
    {Y : ℕ → Ω → E} {Ylim : Ω → E} {Z : Ω → ℝ}
    (hYm : ∀ n, AEStronglyMeasurable (Y n) P) (hLimM : AEStronglyMeasurable Ylim P)
    (hZ : Integrable Z P) (hdom : ∀ n, ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ Z ω)
    (hconv : TendstoInMeasure P Y atTop Ylim) :
    Tendsto (fun n ↦ ∫ ω, ‖Y n ω - Ylim ω‖ ∂P) atTop (𝓝 0) := by
  have hLp := tendsto_eLpNorm_sub_of_tendstoInMeasure ENNReal.one_ne_top
    hYm (memLp_one_iff_integrable.mpr hZ) hdom hconv
  have htoReal : Tendsto (fun n ↦ (eLpNorm (Y n - Ylim) 1 P).toReal) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLp
  refine htoReal.congr fun n ↦ ?_
  have hsub_int : Integrable (Y n - Ylim) P := by
    have hLim_dom : ∀ᵐ ω ∂P, ‖Ylim ω‖ ≤ Z ω := by
      obtain ⟨ms, _, hms_ae⟩ := hconv.exists_seq_tendsto_ae
      filter_upwards [ae_all_iff.mpr hdom, hms_ae] with ω hω hlim
      exact le_of_tendsto hlim.norm (Eventually.of_forall fun k ↦ hω (ms k))
    have hYn : Integrable (Y n) P := hZ.mono' (hYm n) (hdom n)
    have hYlim : Integrable Ylim P := hZ.mono' hLimM hLim_dom
    exact hYn.sub hYlim
  change (eLpNorm (Y n - Ylim) 1 P).toReal = ∫ ω, ‖(Y n - Ylim) ω‖ ∂P
  rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]

/-- **Dominated convergence in probability (expectation form, Lemma 5 `DOM`)**: if
`Y n → Ylim` in measure and `‖Y n ω‖ ≤ Z ω` `P`-a.e. for integrable `Z`, then
`∫ ω, Y n ω ∂P → ∫ ω, Ylim ω ∂P`. -/
theorem tendsto_integral_of_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℕ → Ω → E} {Ylim : Ω → E} {Z : Ω → ℝ}
    (hYm : ∀ n, AEStronglyMeasurable (Y n) P) (hLimM : AEStronglyMeasurable Ylim P)
    (hZ : Integrable Z P) (hdom : ∀ n, ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ Z ω)
    (hconv : TendstoInMeasure P Y atTop Ylim) :
    Tendsto (fun n ↦ ∫ ω, Y n ω ∂P) atTop (𝓝 (∫ ω, Ylim ω ∂P)) := by
  have hLim_dom : ∀ᵐ ω ∂P, ‖Ylim ω‖ ≤ Z ω := by
    obtain ⟨ms, _, hms_ae⟩ := hconv.exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.mpr hdom, hms_ae] with ω hω hlim
    exact le_of_tendsto hlim.norm (Eventually.of_forall fun k ↦ hω (ms k))
  have hYlim : Integrable Ylim P := hZ.mono' hLimM hLim_dom
  have hL1 := tendsto_integral_norm_sub_of_tendstoInMeasure hYm hLimM hZ hdom hconv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1
  have hYn : Integrable (Y n) P := hZ.mono' (hYm n) (hdom n)
  rw [← integral_sub hYn hYlim]
  exact norm_integral_le_integral_norm _

/-- **Markov's inequality bridge from $L^1$ convergence to convergence in probability**: if
`∫ ω, |f n ω - g ω| ∂P → 0`, then `f n → g` in measure under `P`. -/
theorem tendstoInMeasure_of_tendsto_integral_abs {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ f i ω - g ω) P)
    (hlim : Tendsto (fun i ↦ ∫ ω, |f i ω - g ω| ∂P) l (𝓝 0)) :
    TendstoInMeasure P f l g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hdiv_tendsto : Tendsto (fun i ↦ ENNReal.ofReal (∫ ω, |f i ω - g ω| ∂P) / ENNReal.ofReal ε)
      l (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hlim)
        (Or.inr (ENNReal.inv_ne_top.mpr hε_pos.ne'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_tendsto
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hint] with i hi
  have hmarkov := mul_meas_ge_le_lintegral₀ hi.aestronglyMeasurable.eNorm (ENNReal.ofReal ε)
  have hle : P {ω | ε ≤ dist (f i ω) (g ω)} ≤
      P {ω | ENNReal.ofReal ε ≤ ‖f i ω - g ω‖ₑ} := by
    refine measure_mono fun ω hω ↦ ?_
    simpa [Real.dist_eq, eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs] using
      ENNReal.ofReal_le_ofReal hω
  have hlint : ∫⁻ ω, ‖f i ω - g ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, |f i ω - g ω| ∂P) := by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact (ofReal_integral_eq_lintegral_ofReal hi.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
  rw [hlint] at hmarkov
  exact hle.trans (ENNReal.le_div_iff_mul_le (Or.inl hε_pos.ne') (Or.inl ENNReal.ofReal_ne_top)
    |>.mpr (by simpa [mul_comm] using hmarkov))

private lemma integral_mul_le_l2_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hf_int := hf.integrable_mul hg
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hf.abs)
    (by rw [ENNReal.ofReal_ofNat]; exact hg.abs)
  have hle : ∫ ω, f ω * g ω ∂P ≤ ∫ ω, |f ω| * |g ω| ∂P := by
    refine integral_mono hf_int (hf.abs.integrable_mul hg.abs) fun ω ↦ ?_
    simpa [abs_mul] using le_abs_self (f ω * g ω)
  have hsqrt_f : (∫ ω, |f ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; simp [sq_abs]
  have hsqrt_g : (∫ ω, |g ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; simp [sq_abs]
  exact hle.trans (by simpa only [hsqrt_f, hsqrt_g] using hcs)

/-- **Chebyshev's inequality bridge from $L^2$ convergence to convergence in probability**: if
`∫ ω, (f n ω - g ω)^2 ∂P → 0` on a finite measure space, then `f n → g` in measure. -/
theorem tendstoInMeasure_of_tendsto_integral_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hmem : ∀ᶠ i in l, MemLp (fun ω ↦ f i ω - g ω) 2 P)
    (hlim : Tendsto (fun i ↦ ∫ ω, (f i ω - g ω) ^ 2 ∂P) l (𝓝 0)) :
    TendstoInMeasure P f l g := by
  refine tendstoInMeasure_of_tendsto_integral_abs
    (hmem.mono fun i hi ↦ hi.integrable one_le_two) ?_
  have hsqrt : Tendsto
      (fun i ↦ Real.sqrt (P.real Set.univ) * Real.sqrt (∫ ω, (f i ω - g ω) ^ 2 ∂P))
      l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.sqrt (P.real Set.univ))).mul
      ((Real.continuous_sqrt.tendsto 0).comp hlim)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (hmem.mono fun i hi ↦ ?_) hsqrt
  have hcs := integral_mul_le_l2_sqrt (P := P) (memLp_const (1 : ℝ)) hi.abs
  have hL2_1 : Real.sqrt (∫ _ : Ω, (1 : ℝ) ^ 2 ∂P) = Real.sqrt (P.real Set.univ) := by
    simp [integral_const]
  have hL2_abs : Real.sqrt (∫ ω, |f i ω - g ω| ^ 2 ∂P) =
      Real.sqrt (∫ ω, (f i ω - g ω) ^ 2 ∂P) := by
    simp [sq_abs]
  simpa only [Pi.abs_apply, one_mul, hL2_1, hL2_abs] using hcs

/-- **Minkowski $L^2$ integral inequality** over a measurable domain `A`: for a jointly
measurable bounded `F : Ω → S → ℝ`,
`∫ ω, (∫ u in A, F ω u ∂μ)^2 ∂P ≤ (∫ u in A, √(∫ ω, (F ω u)^2 ∂P) ∂μ)^2`. -/
theorem integral_setIntegral_sq_le_sq_setIntegral {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure S} [SFinite μ] {A : Set S}
    {F : Ω → S → ℝ} (hF_meas : AEStronglyMeasurable (Function.uncurry F) (P.prod (μ.restrict A)))
    (hF_bdd : ∃ C : ℝ, ∀ᵐ p ∂(P.prod (μ.restrict A)), |F p.1 p.2| ≤ C)
    (hA_fin : μ A ≠ ⊤) :
    ∫ ω, (∫ u in A, F ω u ∂μ) ^ 2 ∂P ≤
      (∫ u in A, Real.sqrt (∫ ω, (F ω u) ^ 2 ∂P) ∂μ) ^ 2 := by
  obtain ⟨C, hC⟩ := hF_bdd
  let ν := μ.restrict A
  have : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply_univ] using hA_fin.lt_top⟩
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ᵐ p ∂(P.prod ν), |F p.1 p.2| ≤ C' :=
    hC.mono fun _ h ↦ h.trans (le_max_left C 0)
  have hF_int : Integrable (Function.uncurry F) (P.prod ν) :=
    Integrable.of_bound hF_meas C' (by
      filter_upwards [hC'] with p hp
      simpa [Function.uncurry, Real.norm_eq_abs] using hp)
  have hF_sq_meas : AEStronglyMeasurable (fun p : Ω × S ↦ F p.1 p.2 ^ 2) (P.prod ν) :=
    (continuous_pow 2).comp_aestronglyMeasurable hF_meas
  have hF_sq_bdd : ∀ᵐ p ∂(P.prod ν), ‖F p.1 p.2 ^ 2‖ ≤ C' ^ 2 := by
    filter_upwards [hC'] with p hp
    rw [Real.norm_eq_abs, abs_pow, sq, sq]
    exact mul_le_mul hp hp (abs_nonneg _) hC'_nonneg
  have hF_sq_int : Integrable (fun p : Ω × S ↦ F p.1 p.2 ^ 2) (P.prod ν) :=
    Integrable.of_bound hF_sq_meas (C' ^ 2) hF_sq_bdd
  have hF_ae_int : ∀ᵐ ω ∂P, Integrable (F ω) ν := hF_int.prod_right_ae
  have hF_ae_int_u : ∀ᵐ u ∂ν, Integrable (fun ω ↦ F ω u) P := hF_int.prod_left_ae
  have hF_sq_ae_int_u : ∀ᵐ u ∂ν, Integrable (fun ω ↦ F ω u ^ 2) P := hF_sq_int.prod_left_ae
  have hF_memLp_u : ∀ᵐ u ∂ν, MemLp (fun ω ↦ F ω u) 2 P := by
    filter_upwards [hF_ae_int_u, hF_sq_ae_int_u] with u hu hsq
    exact (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hsq
  let q1 : Ω × (S × S) → Ω × S := fun q ↦ (q.1, q.2.1)
  let q2 : Ω × (S × S) → Ω × S := fun q ↦ (q.1, q.2.2)
  have hq1_qmp : QuasiMeasurePreserving q1 (P.prod (ν.prod ν)) (P.prod ν) :=
    (QuasiMeasurePreserving.id P).prodMap Measure.quasiMeasurePreserving_fst
  have hq2_qmp : QuasiMeasurePreserving q2 (P.prod (ν.prod ν)) (P.prod ν) :=
    (QuasiMeasurePreserving.id P).prodMap Measure.quasiMeasurePreserving_snd
  have hprod_meas : AEStronglyMeasurable
      (fun q : Ω × (S × S) ↦ F q.1 q.2.1 * F q.1 q.2.2) (P.prod (ν.prod ν)) :=
    (hF_meas.comp_quasiMeasurePreserving hq1_qmp).mul
      (hF_meas.comp_quasiMeasurePreserving hq2_qmp)
  have hprod_bdd : ∀ᵐ q ∂(P.prod (ν.prod ν)), |F q.1 q.2.1 * F q.1 q.2.2| ≤ C' ^ 2 := by
    filter_upwards [hq1_qmp.ae hC', hq2_qmp.ae hC'] with q h1 h2
    rw [abs_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) hC'_nonneg
  have hprod_int : Integrable (fun q : Ω × (S × S) ↦ F q.1 q.2.1 * F q.1 q.2.2)
      (P.prod (ν.prod ν)) :=
    Integrable.of_bound hprod_meas (C' ^ 2) (by
      filter_upwards [hprod_bdd] with q hq
      simpa [Real.norm_eq_abs] using hq)
  have hswap : ∫ ω, (∫ p : S × S, F ω p.1 * F ω p.2 ∂(ν.prod ν)) ∂P =
      ∫ p : S × S, (∫ ω, F ω p.1 * F ω p.2 ∂P) ∂(ν.prod ν) :=
    integral_integral_swap hprod_int
  have hlhs : ∫ ω, (∫ u, F ω u ∂ν) ^ 2 ∂P =
      ∫ ω, (∫ p : S × S, F ω p.1 * F ω p.2 ∂(ν.prod ν)) ∂P := by
    refine integral_congr_ae (hF_ae_int.mono fun ω _ ↦ ?_)
    dsimp only
    rw [sq, ← integral_prod_mul (F ω) (F ω)]
  let g : S → ℝ := fun u ↦ Real.sqrt (∫ ω, (F ω u) ^ 2 ∂P)
  have hg_meas : AEStronglyMeasurable g ν :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      hF_sq_int.integral_prod_right.aestronglyMeasurable
  have hC'_ae_u : ∀ᵐ u ∂ν, ∀ᵐ ω ∂P, |F ω u| ≤ C' := by
    have hswap_bdd : ∀ᵐ p : S × Ω ∂(ν.prod P), |F p.2 p.1| ≤ C' :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hC'
    exact Measure.ae_ae_of_ae_prod hswap_bdd
  have hg_bdd : ∀ᵐ u ∂ν, ‖g u‖ ≤ Real.sqrt (P.real Set.univ * C' ^ 2) := by
    filter_upwards [hF_sq_ae_int_u, hC'_ae_u] with u hu_sq hu_bdd
    have hint_le : ∫ ω, F ω u ^ 2 ∂P ≤ P.real Set.univ * C' ^ 2 := by
      have h1 : (fun ω ↦ F ω u ^ 2) ≤ᵐ[P] fun _ ↦ C' ^ 2 := by
        filter_upwards [hu_bdd] with ω hω
        rw [← sq_abs (F ω u)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      have h2 := integral_mono_ae hu_sq (integrable_const (C' ^ 2)) h1
      simpa [integral_const] using h2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hint_le
  have hg_int : Integrable g ν :=
    Integrable.of_bound hg_meas (Real.sqrt (P.real Set.univ * C' ^ 2)) hg_bdd
  have hgg_int : Integrable (fun p : S × S ↦ g p.1 * g p.2) (ν.prod ν) :=
    hg_int.mul_prod hg_int
  have hmono : ∫ p : S × S, (∫ ω, F ω p.1 * F ω p.2 ∂P) ∂(ν.prod ν) ≤
      ∫ p : S × S, g p.1 * g p.2 ∂(ν.prod ν) := by
    refine integral_mono_ae hprod_int.integral_prod_right hgg_int ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF_memLp_u,
      Measure.quasiMeasurePreserving_snd.ae hF_memLp_u] with p hp1 hp2
    exact integral_mul_le_l2_sqrt hp1 hp2
  rw [hlhs, hswap, sq]
  exact hmono.trans_eq (integral_prod_mul g g)

end Papers.arxiv_2405_19523
