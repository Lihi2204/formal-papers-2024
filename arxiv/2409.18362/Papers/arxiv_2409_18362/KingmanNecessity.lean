module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18362.IntensityCharacterization
public import Papers.arxiv_2409_18362.KingmanNecessityBinary
public import Papers.arxiv_2409_18362.PointProcessEquivalence

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Full Necessity Theorem: From General DSPP-Renewal Equality to Kingman's Transform

This module completes the necessity direction (`→`) of Headline Theorem 3.1
and Property 3.2 of Xinlong Du and Harsha Honnappa, *Renewal Processes
Represented as Doubly Stochastic Poisson Processes* (`arXiv:2409.18362v1`), starting from an
arbitrary renewal arrival process `renewalArrivalMeasure W` (`W_m ~ i.i.d. F`) equal in point
process distribution to a general directed Cox process `IsCoxProcess P N` driven by a bounded
nonnegative almost surely right-continuous intensity `Λ`:

1. Invoking `ae_binary_and_initial_of_cox_eq_renewal` (`KingmanNecessityBinary.lean`) yields
   `F {0} = 0`, `lam > 0`, a Bernstein Lévy measure `ν` on `ℝ≥0` such that
   `(1 - φ_F(θ)) / φ_F(θ) = θ / lam + ∫ (1 - e^{-θ w}) dν(w)`, `Λ(0) = lam` a.s., and
   `∀ t : ℝ≥0, Λ(t) ∈ {0, lam}` a.s. (Property 3.1).
2. Modifying `Λ` on a `P`-null set to a pathwise `{0, lam}`-valued right-continuous intensity `Λ'`
   bounded by `lam` extends the analytic resolvent identity to `(-θ / lam, ∞)`.
3. Evaluating along `θ_m = α + (m + 1) * lam`, `z_m = -(m + 1)` as `m → ∞` isolates the Laplace
   transform of the initial on-sojourn survival tail `P(U₀ ≥ x)`, proving `ν(ℝ≥0) < ∞`
   (`IsFiniteMeasure ν`) and `∫_0^∞ e^{-α x} P(U₀ ≥ x) dx = 1 / (α + lam * ν(ℝ≥0))`.
4. Splitting on `ν = 0` (homogeneous Poisson case `G = δ_0`) vs. `ν ≠ 0` (`k = lam * ν(ℝ≥0) > 0`,
   `G = ν(ℝ≥0)⁻¹ • ν`) yields Property 3.2 (`HasLaw U₀ (nnrealExpMeasure k) P` and
   `IsMemorylessSurvival`), Kingman's transform `kingmanLST lam k G θ`,
   `F = randomFailureLaw lam k G`, and equality in distribution of the directing random measure
   with `altDirectingMeasure lam U V`.

## Main declarations

* `Papers.arxiv_2409_18362.necessity_of_cox_eq_renewal`

## Source correspondence

* Section 3 (`Property \ref{binary}`, `Property \ref{exponential}`, necessity direction of
  `Theorem \ref{mainthm}`) of `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

section NecessitySynthesis

/-- Giry measurability of `ω ↦ nnvolume.withDensity (fun t ↦ ENNReal.ofReal (Λ t ω))` for any
jointly measurable intensity `Λ : ℝ → Ω → ℝ`. -/
lemma measurable_withDensity_nnvolume {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ : Measurable (Function.uncurry Λ)) :
    Measurable fun ω ↦
      TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hjoint : Measurable fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Λ (p.1 : ℝ) p.2) :=
    ENNReal.measurable_ofReal.comp
      (hΛ.comp ((measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd))
  have hind_meas : Measurable fun p : ℝ≥0 × Ω ↦
      (s ×ˢ (Set.univ : Set Ω)).indicator
        (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (Λ (q.1 : ℝ) q.2)) p :=
    hjoint.indicator (hs.prod MeasurableSet.univ)
  have hfun : (fun ω ↦
      (TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)) s) =
      fun ω ↦ ∫⁻ t : ℝ≥0, (s ×ˢ (Set.univ : Set Ω)).indicator
        (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (Λ (q.1 : ℝ) q.2)) (t, ω)
        ∂TauCeti.nnvolume := by
    ext ω
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hfun]
  exact hind_meas.lintegral_prod_left'

private def onDeficit {Ω : Type*} (Λ : ℝ → Ω → ℝ) (lam : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lam * (t : ℝ) - cumIntensity Λ t ω

@[simp]
private lemma onDeficit_zero {Ω : Type*} (Λ : ℝ → Ω → ℝ) (lam : ℝ) (ω : Ω) :
    onDeficit Λ lam 0 ω = 0 := by
  simp [onDeficit]

private lemma onDeficit_sub_bounds {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 ≤ lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) (ω : Ω) :
    0 ≤ onDeficit Λ lam t₂ ω - onDeficit Λ lam t₁ ω ∧
      onDeficit Λ lam t₂ ω - onDeficit Λ lam t₁ ω ≤ lam * ((t₂ : ℝ) - (t₁ : ℝ)) := by
  have hsub_eq : onDeficit Λ lam t₂ ω - onDeficit Λ lam t₁ ω =
      lam * ((t₂ : ℝ) - (t₁ : ℝ)) - ∫ s in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), Λ s ω := by
    dsimp only [onDeficit]
    rw [← cumIntensity_sub_eq hΛ_meas hlam hΛ_nn hΛ_le ht ω]
    ring
  rw [hsub_eq]
  have hm_slice : Measurable fun s ↦ Λ s ω := hΛ_meas.comp (measurable_id.prodMk measurable_const)
  have hint_on : IntegrableOn (fun s ↦ Λ s ω) (Set.Ioc (t₁ : ℝ) (t₂ : ℝ)) volume := by
    refine (integrableOn_const (C := lam) (by simp)).mono' hm_slice.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_
    rw [Real.norm_of_nonneg (hΛ_nn s ω)]
    exact hΛ_le s ω
  have hint_nn : 0 ≤ ∫ s in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), Λ s ω :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nn s ω
  have hint_le : ∫ s in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), Λ s ω ≤ lam * ((t₂ : ℝ) - (t₁ : ℝ)) := by
    calc ∫ s in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), Λ s ω
        ≤ ∫ _ in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), lam :=
          setIntegral_mono_on hint_on (integrableOn_const (by simp)) measurableSet_Ioc
            fun s _ ↦ hΛ_le s ω
      _ = lam * ((t₂ : ℝ) - (t₁ : ℝ)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)), smul_eq_mul,
            mul_comm]
  exact ⟨by linarith, by linarith⟩

private lemma monotone_onDeficit {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 ≤ lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam)
    (ω : Ω) :
    Monotone fun t : ℝ≥0 ↦ onDeficit Λ lam t ω := fun _ _ ht ↦
  sub_nonneg.mp (onDeficit_sub_bounds hΛ_meas hlam hΛ_nn hΛ_le ht ω).1

private lemma onDeficit_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 ≤ lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam)
    (t : ℝ≥0) (ω : Ω) :
    0 ≤ onDeficit Λ lam t ω := by
  simpa using monotone_onDeficit hΛ_meas hlam hΛ_nn hΛ_le ω (zero_le : (0 : ℝ≥0) ≤ t)

private lemma continuous_onDeficit {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 < lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam)
    (ω : Ω) :
    Continuous fun t : ℝ≥0 ↦ onDeficit Λ lam t ω := by
  rw [Metric.continuous_iff]
  intro t₁ ε hε
  refine ⟨ε / lam, div_pos hε hlam, fun t₂ ht₂ ↦ ?_⟩
  rw [Real.dist_eq]
  have habs : |onDeficit Λ lam t₂ ω - onDeficit Λ lam t₁ ω| ≤ lam * dist t₂ t₁ := by
    rcases le_total t₁ t₂ with hle | hle
    · have hb := onDeficit_sub_bounds hΛ_meas hlam.le hΛ_nn hΛ_le hle ω
      rw [abs_of_nonneg hb.1, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      exact hb.2
    · have hb := onDeficit_sub_bounds hΛ_meas hlam.le hΛ_nn hΛ_le hle ω
      rw [abs_sub_comm, abs_of_nonneg hb.1, dist_comm, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      exact hb.2
  calc |onDeficit Λ lam t₂ ω - onDeficit Λ lam t₁ ω|
      ≤ lam * dist t₂ t₁ := habs
    _ < lam * (ε / lam) := mul_lt_mul_of_pos_left ht₂ hlam
    _ = ε := mul_div_cancel₀ ε hlam.ne'

private def firstOffTimeExt {Ω : Type*} (Λ : ℝ → Ω → ℝ) (lam : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (u : ℝ≥0) (_ : 0 < onDeficit Λ lam u ω), (u : ℝ≥0∞)

private lemma coe_le_firstOffTimeExt_iff {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 < lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam)
    (t : ℝ≥0) (ω : Ω) :
    (t : ℝ≥0∞) ≤ firstOffTimeExt Λ lam ω ↔ onDeficit Λ lam t ω = 0 := by
  constructor
  · intro hle
    by_contra hne
    have hpos : 0 < onDeficit Λ lam t ω :=
      lt_of_le_of_ne (onDeficit_nonneg hΛ_meas hlam.le hΛ_nn hΛ_le t ω) (Ne.symm hne)
    have ht_ne0 : t ≠ 0 := by
      intro ht0
      rw [ht0, onDeficit_zero] at hpos
      exact lt_irrefl 0 hpos
    have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne0)
    have hcont := (Metric.continuous_iff.mp
      (continuous_onDeficit hΛ_meas hlam hΛ_nn hΛ_le ω)) t
      (onDeficit Λ lam t ω / 2) (half_pos hpos)
    obtain ⟨δ, hδ, hball⟩ := hcont
    let η : ℝ := min (δ / 2) ((t : ℝ) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos ht_pos)
    have hη_le_t : η ≤ (t : ℝ) := (min_le_right _ _).trans (half_le_self ht_pos.le)
    let u : ℝ≥0 := Real.toNNReal ((t : ℝ) - η)
    have hu_coe : (u : ℝ) = (t : ℝ) - η := Real.coe_toNNReal _ (sub_nonneg.mpr hη_le_t)
    have hu_lt_t : u < t := NNReal.coe_lt_coe.mp (by linarith)
    have hdist_ut : dist u t < δ := by
      rw [NNReal.dist_eq, hu_coe, show (t : ℝ) - η - (t : ℝ) = -η by ring, abs_neg,
        abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hclose := hball u hdist_ut
    rw [Real.dist_eq] at hclose
    have hu_pos : 0 < onDeficit Λ lam u ω := by linarith [(abs_lt.mp hclose).1]
    have hU_le : firstOffTimeExt Λ lam ω ≤ (u : ℝ≥0∞) := iInf₂_le u hu_pos
    exact not_lt_of_ge (hle.trans hU_le) (ENNReal.coe_lt_coe.mpr hu_lt_t)
  · intro hd0
    refine le_iInf₂ fun u hu ↦ ?_
    rcases le_or_gt t u with htu | hut
    · exact ENNReal.coe_le_coe.mpr htu
    · exfalso
      have hle := monotone_onDeficit hΛ_meas hlam.le hΛ_nn hΛ_le ω hut.le
      linarith

private lemma firstOffTimeExt_pos {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 < lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam)
    (h0 : ∀ ω, Λ 0 ω = lam)
    (hbin : ∀ ω (t : ℝ≥0), Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = lam)
    (hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (t : ℝ)) (t : ℝ))
    (ω : Ω) :
    0 < firstOffTimeExt Λ lam ω := by
  have hrc0 := hrc ω 0
  simp only [NNReal.coe_zero] at hrc0
  rw [Metric.continuousWithinAt_iff] at hrc0
  obtain ⟨δ, hδ, hball⟩ := hrc0 (lam / 2) (half_pos hlam)
  let u₀ : ℝ≥0 := Real.toNNReal (δ / 2)
  have hu₀_coe : (u₀ : ℝ) = δ / 2 := Real.coe_toNNReal _ (half_pos hδ).le
  have hu₀_pos : 0 < u₀ := NNReal.coe_pos.mp (by rw [hu₀_coe]; exact half_pos hδ)
  have hval_lam : ∀ s ∈ Set.Ioc (0 : ℝ) (u₀ : ℝ), Λ s ω = lam := by
    intro s hs
    have hclose := hball (Set.mem_Ici.mpr hs.1.le) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2, hu₀_coe])
    rw [Real.dist_eq, h0 ω] at hclose
    have hs_coe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1.le
    rcases hbin ω (Real.toNNReal s) with hz0 | hlam_s
    · exfalso
      rw [hs_coe] at hz0
      rw [hz0, zero_sub, abs_neg, abs_of_pos hlam] at hclose
      linarith
    · rwa [hs_coe] at hlam_s
  have hd0 : onDeficit Λ lam u₀ ω = 0 := by
    dsimp only [onDeficit]
    rw [cumIntensity_def, setIntegral_congr_fun measurableSet_Ioc hval_lam,
      setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal u₀.coe_nonneg, smul_eq_mul, mul_comm, sub_self]
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hu₀_pos)
    ((coe_le_firstOffTimeExt_iff hΛ_meas hlam hΛ_nn hΛ_le u₀ ω).mpr hd0)

private lemma measurable_firstOffTimeExt {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 < lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam) :
    Measurable (firstOffTimeExt Λ lam) := by
  classical
  let S_rat : Ω → ℝ≥0∞ := fun ω ↦
    ⨆ q : {r : ℚ // 0 ≤ r},
      if onDeficit Λ lam (Real.toNNReal (q.1 : ℝ)) ω = 0 then
        (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞)
      else 0
  have heq : firstOffTimeExt Λ lam = S_rat := by
    ext ω
    refine le_antisymm ?_ ?_
    · rcases eq_or_ne (firstOffTimeExt Λ lam ω) ∞ with htop | hfin
      · rw [htop, top_le_iff]
        by_contra hne_top
        let b : ℝ≥0 := (S_rat ω).toNNReal
        have hb_eq : S_rat ω = (b : ℝ≥0∞) := (ENNReal.coe_toNNReal hne_top).symm
        let m : ℕ := ⌈(b : ℝ)⌉₊ + 1
        have hm_le_U : ((m : ℝ≥0) : ℝ≥0∞) ≤ firstOffTimeExt Λ lam ω := by rw [htop]; exact le_top
        have hdm0 : onDeficit Λ lam (m : ℝ≥0) ω = 0 :=
          (coe_le_firstOffTimeExt_iff hΛ_meas hlam hΛ_nn hΛ_le (m : ℝ≥0) ω).mp hm_le_U
        let q_m : {r : ℚ // 0 ≤ r} := ⟨(m : ℚ), Nat.cast_nonneg m⟩
        have hqm_nn : Real.toNNReal (q_m.1 : ℝ) = (m : ℝ≥0) := by
          ext; simp [q_m]
        have hm_le_S : ((m : ℝ≥0) : ℝ≥0∞) ≤ S_rat ω := by
          calc ((m : ℝ≥0) : ℝ≥0∞)
              = if onDeficit Λ lam (Real.toNNReal (q_m.1 : ℝ)) ω = 0 then
                  (Real.toNNReal (q_m.1 : ℝ) : ℝ≥0∞) else 0 := by
                rw [hqm_nn, ite_eq_left hdm0]
            _ ≤ S_rat ω := le_iSup
                (fun q : {r : ℚ // 0 ≤ r} ↦
                  if onDeficit Λ lam (Real.toNNReal (q.1 : ℝ)) ω = 0 then
                    (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else 0) q_m
        rw [hb_eq, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hm_le_S
        have hgt : (b : ℝ) < (m : ℝ) := by
          dsimp only [m]; push_cast; linarith [Nat.le_ceil (b : ℝ)]
        exact not_lt_of_ge hm_le_S hgt
      · let u₀ : ℝ≥0 := (firstOffTimeExt Λ lam ω).toNNReal
        have hu₀_eq : firstOffTimeExt Λ lam ω = (u₀ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
        rw [hu₀_eq]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u₀) with hu0 | hu₀_pos
        · rw [← hu0]; simp
        · by_contra hlt_u₀
          push Not at hlt_u₀
          have hS_ne_top : S_rat ω ≠ ∞ := hlt_u₀.ne_top
          let b : ℝ≥0 := (S_rat ω).toNNReal
          have hb_eq : S_rat ω = (b : ℝ≥0∞) := (ENNReal.coe_toNNReal hS_ne_top).symm
          rw [hb_eq, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt_u₀
          obtain ⟨q, hbq, hqu⟩ := exists_rat_btwn hlt_u₀
          have hq_nn : 0 ≤ q := Rat.cast_nonneg.mp (b.coe_nonneg.trans hbq.le)
          let qq : {r : ℚ // 0 ≤ r} := ⟨q, hq_nn⟩
          let u_q : ℝ≥0 := Real.toNNReal (qq.1 : ℝ)
          have huq_coe : (u_q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq_nn)
          have huq_le : (u_q : ℝ≥0∞) ≤ firstOffTimeExt Λ lam ω := by
            rw [hu₀_eq, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, huq_coe]
            exact hqu.le
          have hdq0 : onDeficit Λ lam u_q ω = 0 :=
            (coe_le_firstOffTimeExt_iff hΛ_meas hlam hΛ_nn hΛ_le u_q ω).mp huq_le
          have huq_le_S : (u_q : ℝ≥0∞) ≤ S_rat ω := by
            calc (u_q : ℝ≥0∞)
                = if onDeficit Λ lam (Real.toNNReal (qq.1 : ℝ)) ω = 0 then
                    (Real.toNNReal (qq.1 : ℝ) : ℝ≥0∞) else 0 := by
                  change (u_q : ℝ≥0∞) = if onDeficit Λ lam u_q ω = 0 then (u_q : ℝ≥0∞) else 0
                  rw [ite_eq_left hdq0]
              _ ≤ S_rat ω := le_iSup
                  (fun q : {r : ℚ // 0 ≤ r} ↦
                    if onDeficit Λ lam (Real.toNNReal (q.1 : ℝ)) ω = 0 then
                      (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else 0) qq
          rw [hb_eq, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, huq_coe] at huq_le_S
          exact not_lt_of_ge huq_le_S hbq
    · refine iSup_le fun q ↦ ?_
      split_ifs with hd0
      · exact (coe_le_firstOffTimeExt_iff hΛ_meas hlam hΛ_nn hΛ_le _ ω).mpr hd0
      · exact zero_le
  rw [heq]
  refine Measurable.iSup fun q ↦ Measurable.ite ?_ measurable_const measurable_const
  have hm_def : Measurable fun ω ↦ onDeficit Λ lam (Real.toNNReal (q.1 : ℝ)) ω := by
    dsimp only [onDeficit]
    exact measurable_const.sub ((measurable_cumIntensity_uncurry hΛ_meas).comp
      (measurable_id.prodMk measurable_const))
  exact measurableSet_eq_fun hm_def measurable_const

private lemma firstOffTimeExt_path_props {Ω : Type*} [MeasurableSpace Ω]
    {Λ : ℝ → Ω → ℝ} (hΛ_meas : Measurable (Function.uncurry Λ))
    {lam : ℝ} (hlam : 0 < lam) (hΛ_nn : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ lam)
    (hbin : ∀ ω (t : ℝ≥0), Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = lam)
    (hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (t : ℝ)) (t : ℝ))
    {ω : Ω} (hfin : firstOffTimeExt Λ lam ω ≠ ∞) :
    let u₀ : ℝ≥0 := (firstOffTimeExt Λ lam ω).toNNReal
    (∀ t < u₀, Λ (t : ℝ) ω = lam) ∧ Λ (u₀ : ℝ) ω = 0 := by
  intro u₀
  have hu₀_eq : firstOffTimeExt Λ lam ω = (u₀ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hbefore : ∀ t < u₀, Λ (t : ℝ) ω = lam := by
    intro t ht
    rcases hbin ω t with hz0 | hlam_t
    · exfalso
      have hrct := hrc ω t
      rw [Metric.continuousWithinAt_iff] at hrct
      obtain ⟨δ, hδ, hball⟩ := hrct (lam / 2) (half_pos hlam)
      have ht_lt_coe : (t : ℝ) < (u₀ : ℝ) := NNReal.coe_lt_coe.mpr ht
      let η : ℝ := min (δ / 2) (((u₀ : ℝ) - (t : ℝ)) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht_lt_coe))
      let t' : ℝ≥0 := t + Real.toNNReal η
      have ht'_coe : (t' : ℝ) = (t : ℝ) + η := by
        dsimp only [t']; rw [NNReal.coe_add, Real.coe_toNNReal _ hη_pos.le]
      have ht'_le_u₀ : (t' : ℝ≥0∞) ≤ firstOffTimeExt Λ lam ω := by
        rw [hu₀_eq, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, ht'_coe]
        have hle2 : η ≤ ((u₀ : ℝ) - (t : ℝ)) / 2 := min_le_right _ _
        linarith
      have hdt'0 : onDeficit Λ lam t' ω = 0 :=
        (coe_le_firstOffTimeExt_iff hΛ_meas hlam hΛ_nn hΛ_le t' ω).mp ht'_le_u₀
      have hval0 : ∀ s ∈ Set.Ioc (t : ℝ) (t' : ℝ), Λ s ω = 0 := by
        intro s hs
        have hclose := hball (Set.mem_Ici.mpr hs.1.le) (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
          have hle1 : η ≤ δ / 2 := min_le_left _ _
          linarith [hs.2, ht'_coe])
        rw [Real.dist_eq, hz0, sub_zero] at hclose
        have hs_nn : 0 ≤ s := t.coe_nonneg.trans hs.1.le
        have hs_coe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs_nn
        rcases hbin ω (Real.toNNReal s) with hz_s | hlam_s
        · rwa [hs_coe] at hz_s
        · exfalso
          rw [hs_coe] at hlam_s
          rw [hlam_s, abs_of_pos hlam] at hclose
          linarith
      have hsub := onDeficit_sub_bounds hΛ_meas hlam.le hΛ_nn hΛ_le (le_self_add : t ≤ t') ω
      have hdiff_eq : onDeficit Λ lam t' ω - onDeficit Λ lam t ω = lam * η := by
        dsimp only [onDeficit]
        rw [← sub_sub_sub_comm, ← mul_sub,
          cumIntensity_sub_eq hΛ_meas hlam.le hΛ_nn hΛ_le (le_self_add : t ≤ t') ω,
          setIntegral_congr_fun measurableSet_Ioc hval0, integral_zero, sub_zero, ht'_coe]
        ring
      have hd_nn := onDeficit_nonneg hΛ_meas hlam.le hΛ_nn hΛ_le t ω
      have hpos_η : 0 < lam * η := mul_pos hlam hη_pos
      linarith
    · exact hlam_t
  refine ⟨hbefore, ?_⟩
  rcases hbin ω u₀ with hz0 | hlam_u
  · exact hz0
  · exfalso
    have hrcu := hrc ω u₀
    rw [Metric.continuousWithinAt_iff] at hrcu
    obtain ⟨δ, hδ, hball⟩ := hrcu (lam / 2) (half_pos hlam)
    let η_nn : ℝ≥0 := Real.toNNReal (δ / 2)
    have hη_coe : (η_nn : ℝ) = δ / 2 := Real.coe_toNNReal _ (half_pos hδ).le
    have hη_pos : 0 < η_nn := NNReal.coe_pos.mp (by rw [hη_coe]; exact half_pos hδ)
    have hval_all : ∀ s ∈ Set.Ioc (0 : ℝ) ((u₀ + η_nn : ℝ≥0) : ℝ), Λ s ω = lam := by
      intro s hs
      have hs_coe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1.le
      rcases lt_or_ge s (u₀ : ℝ) with hlt | hge
      · have hlt_nn : Real.toNNReal s < u₀ := NNReal.coe_lt_coe.mp (by rwa [hs_coe])
        have h := hbefore (Real.toNNReal s) hlt_nn
        rwa [hs_coe] at h
      · have hclose := hball (Set.mem_Ici.mpr hge) (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
          have hs_up : s ≤ (u₀ : ℝ) + δ / 2 := by
            simpa [NNReal.coe_add, hη_coe] using hs.2
          linarith)
        rw [Real.dist_eq, hlam_u] at hclose
        rcases hbin ω (Real.toNNReal s) with hz_s | hlam_s
        · exfalso
          rw [hs_coe] at hz_s
          rw [hz_s, zero_sub, abs_neg, abs_of_pos hlam] at hclose
          linarith
        · rwa [hs_coe] at hlam_s
    have hd_all0 : onDeficit Λ lam (u₀ + η_nn) ω = 0 := by
      dsimp only [onDeficit]
      rw [cumIntensity_def, setIntegral_congr_fun measurableSet_Ioc hval_all,
        setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (u₀ + η_nn).coe_nonneg, smul_eq_mul, mul_comm, sub_self]
    have hle_u₀ : ((u₀ + η_nn : ℝ≥0) : ℝ≥0∞) ≤ (u₀ : ℝ≥0∞) := by
      rw [← hu₀_eq]
      exact (coe_le_firstOffTimeExt_iff hΛ_meas hlam hΛ_nn hΛ_le (u₀ + η_nn) ω).mpr hd_all0
    rw [ENNReal.coe_le_coe] at hle_u₀
    exact not_lt_of_ge hle_u₀ (lt_add_of_pos_right u₀ hη_pos)

private lemma map_altDirectingMeasure_eq_prod {Ω_a : Type*} [MeasurableSpace Ω_a]
    {P_a : Measure Ω_a} [IsProbabilityMeasure P_a] {lam k : ℝ} {G : Measure ℝ≥0}
    {Ua Va : ℕ → Ω_a → ℝ≥0}
    (hUa_m : ∀ n, Measurable (Ua n)) (hUa_i : iIndepFun Ua P_a)
    (hUa_l : ∀ n, HasLaw (fun ω_a ↦ (Ua n ω_a : ℝ)) (expMeasure k) P_a)
    (hVa_m : ∀ n, Measurable (Va n)) (hVa_i : iIndepFun Va P_a)
    (hVa_l : ∀ n, HasLaw (Va n) G P_a)
    (hUVa : IndepFun (fun ω_a n ↦ Ua n ω_a) (fun ω_a n ↦ Va n ω_a) P_a) :
    P_a.map (fun ω_a ↦ altDirectingMeasure lam (fun n ↦ Ua n ω_a) (fun n ↦ Va n ω_a)) =
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
        (Measure.infinitePi fun _ : ℕ ↦ G)).map
        (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2) := by
  have hUa_nn : ∀ n, HasLaw (Ua n) (TauCeti.Probability.nnrealExpMeasure k) P_a := fun n ↦ by
    have hm := (hasLaw_map (P := expMeasure k) (X := Real.toNNReal)
      measurable_real_toNNReal.aemeasurable).fun_comp (hUa_l n)
    have hcoe : (fun ω_a ↦ Real.toNNReal (Ua n ω_a : ℝ)) = Ua n :=
      funext fun _ ↦ Real.toNNReal_coe
    rwa [hcoe, ← TauCeti.Probability.nnrealExpMeasure_def] at hm
  have hmap_Ua : P_a.map (fun ω_a n ↦ Ua n ω_a) =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k := by
    rw [hUa_i.map_fun_eq_infinitePi_map hUa_m]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hUa_nn n).map_eq)
  have hmap_Va : P_a.map (fun ω_a n ↦ Va n ω_a) = Measure.infinitePi fun _ : ℕ ↦ G := by
    rw [hVa_i.map_fun_eq_infinitePi_map hVa_m]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hVa_l n).map_eq)
  have hmap_pair : P_a.map (fun ω_a ↦ (fun n ↦ Ua n ω_a, fun n ↦ Va n ω_a)) =
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
        (Measure.infinitePi fun _ : ℕ ↦ G) := by
    rw [hUVa.map_prod_eq_prod_map_map (measurable_pi_iff.mpr hUa_m).aemeasurable
      (measurable_pi_iff.mpr hVa_m).aemeasurable, hmap_Ua, hmap_Va]
  have hm_alt : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2 :=
    measurable_altDirectingMeasure lam (fun n ↦ (measurable_pi_apply n).comp measurable_fst)
      (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
  have hm_pair : Measurable fun ω_a ↦ (fun n ↦ Ua n ω_a, fun n ↦ Va n ω_a) :=
    (measurable_pi_iff.mpr hUa_m).prodMk (measurable_pi_iff.mpr hVa_m)
  have hcomp : (fun ω_a ↦ altDirectingMeasure lam (fun n ↦ Ua n ω_a) (fun n ↦ Va n ω_a)) =
      (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦ altDirectingMeasure lam p.1 p.2) ∘
        (fun ω_a ↦ (fun n ↦ Ua n ω_a, fun n ↦ Va n ω_a)) := rfl
  rw [hcomp, ← Measure.map_map hm_alt hm_pair, hmap_pair]

private lemma dir_ident_of_randomFailureLaw
    {Ω Ω₁ Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₁ : Measure Ω₁} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {L : ℝ} (hL : 0 < L) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ L)
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {F : Measure ℝ≥0}
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁)
    (hmap : P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W))
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hF_law : F = randomFailureLaw lam k G)
    {U V : ℕ → Ω₀ → ℝ≥0}
    (hU_m : ∀ n, Measurable (U n)) (hU_i : iIndepFun U P₀)
    (hU_l : ∀ n, HasLaw (fun ω₀ ↦ (U n ω₀ : ℝ)) (expMeasure k) P₀)
    (hV_m : ∀ n, Measurable (V n)) (hV_i : iIndepFun V P₀)
    (hV_l : ∀ n, HasLaw (V n) G P₀)
    (hUV : IndepFun (fun ω₀ n ↦ U n ω₀) (fun ω₀ n ↦ V n ω₀) P₀) :
    P.map (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)) =
      P₀.map (fun ω₀ ↦ altDirectingMeasure lam (fun n ↦ U n ω₀) (fun n ↦ V n ω₀)) := by
  let _ := hCox.isProbabilityMeasure
  let _ := hW_indep.isProbabilityMeasure
  obtain ⟨Ω_g, _, P_g, _, N_g, U_g, V_g, hUg_m, hUg_i, hUg_l, hVg_m, hVg_i, hVg_l,
    hUV_g, _, hCox_g⟩ := exists_global_alternating_dspp hlam hk G
  have hNg_eq : P_g.map N_g = P₁.map (TauCeti.Probability.renewalArrivalMeasure W) :=
    cox_alternating_eq_of_isCoxProcess hlam hk hCox_g hUg_m hUg_i hUg_l hVg_m hVg_i hVg_l
      hUV_g rfl hW_meas hW_indep (fun m ↦ by rw [← hF_law]; exact hW_law m)
  have hfin_P : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)) (Set.Iic T) <
        ∞ := by
    refine ae_of_all _ fun ω T ↦ ?_
    rw [withDensity_nnvolume_Iic_eq_cumIntensity hΛ_meas hL.le hΛ_nonneg hΛ_le T ω]
    exact ENNReal.ofReal_lt_top
  have hfin_g : ∀ᵐ ω_g ∂P_g, ∀ T : ℝ≥0,
      altDirectingMeasure lam (fun n ↦ U_g n ω_g) (fun n ↦ V_g n ω_g) (Set.Iic T) < ∞ :=
    ae_of_all _ fun _ T ↦ altDirectingMeasure_Iic_lt_top hlam.le _ _ T
  have hmap_dir_g := isCoxProcess_map_right_eq_of_map_left_eq hCox hCox_g hfin_P hfin_g
    (hmap.trans hNg_eq.symm)
  rw [hmap_dir_g,
    map_altDirectingMeasure_eq_prod hUg_m hUg_i hUg_l hVg_m hVg_i hVg_l hUV_g,
    map_altDirectingMeasure_eq_prod hU_m hU_i hU_l hV_m hV_i hV_l hUV]

/-- **Full Necessity Theorem (`Theorem \ref{mainthm}` forward direction, `Property \ref{binary}`,
`Property \ref{exponential}`, and directing-measure identification).**
Let `F` be an arbitrary probability measure on `ℝ≥0`, and suppose the renewal arrival point process
`renewalArrivalMeasure W` (`W_m ~ i.i.d. F`) has the same point-process law as a general directed
Cox process `IsCoxProcess P N` driven by a nonnegative bounded almost surely right-continuous
intensity process `Λ`. Then without any a priori structural assumption on `Λ` or `F`:
1. `F {0} = 0`;
2. there exist `lam > 0`, `k > 0`, and a probability measure `G` on `ℝ≥0` such that `Λ 0 =ᵐ[P] lam`
   and `∀ᵐ ω ∂P, ∀ t : ℝ≥0, Λ t ω = 0 ∨ Λ t ω = lam` (`Property \ref{binary}`);
3. either `G = Measure.dirac 0` and `F = nnrealExpMeasure lam` (homogeneous Poisson process), or
   `G {0} = 0` and the initial on-state sojourn `U₀` of `Λ` satisfies
   `∀ᵐ ω ∂P, (∀ t < U₀ ω, Λ t ω = lam) ∧ Λ (U₀ ω) ω = 0`, `IsMemorylessSurvival`,
   `HasLaw (fun ω ↦ (U₀ ω : ℝ)) (expMeasure k) P`, and `HasLaw U₀ (nnrealExpMeasure k) P`
   (`Property \ref{exponential}`);
4. the Laplace–Stieltjes transform of `F` equals `kingmanLST lam k G θ` for all `θ ≥ 0`, and
   `F = randomFailureLaw lam k G`;
5. the directing random measure of `(N, Λ)` has the exact distribution of
   `altDirectingMeasure lam U V` (`U_n ~ i.i.d. Exp(k)`, `V_n ~ i.i.d. G`). -/
theorem necessity_of_cox_eq_renewal
    {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁}
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {L : ℝ} (hL : 0 < L) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ L)
    (hΛ_rc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (t : ℝ)) (t : ℝ))
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m) F P₁)
    (hmap : P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W)) :
    ∃ (lam k : ℝ) (G : Measure ℝ≥0),
      0 < lam ∧ 0 < k ∧ IsProbabilityMeasure G ∧
      F {0} = 0 ∧
      (∀ᵐ ω ∂P, Λ 0 ω = lam) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = lam) ∧
      ((G = Measure.dirac 0 ∧ F = TauCeti.Probability.nnrealExpMeasure lam) ∨
        (G {0} = 0 ∧ ∃ U₀ : Ω → ℝ≥0, Measurable U₀ ∧
          (∀ᵐ ω ∂P, (∀ t < U₀ ω, Λ (t : ℝ) ω = lam) ∧ Λ (U₀ ω : ℝ) ω = 0) ∧
          IsMemorylessSurvival (fun s : ℝ ↦ P.real {ω | s < (U₀ ω : ℝ)}) ∧
          HasLaw (fun ω ↦ (U₀ ω : ℝ)) (expMeasure k) P ∧
          HasLaw U₀ (TauCeti.Probability.nnrealExpMeasure k) P)) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂F = kingmanLST lam k G θ) ∧
      F = randomFailureLaw lam k G ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
        {U V : ℕ → Ω₀ → ℝ≥0},
        (∀ n, Measurable (U n)) → iIndepFun U P₀ →
        (∀ n, HasLaw (fun ω₀ ↦ (U n ω₀ : ℝ)) (expMeasure k) P₀) →
        (∀ n, Measurable (V n)) → iIndepFun V P₀ →
        (∀ n, HasLaw (V n) G P₀) →
        IndepFun (fun ω₀ n ↦ U n ω₀) (fun ω₀ n ↦ V n ω₀) P₀ →
        P.map (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)) =
          P₀.map (fun ω₀ ↦ altDirectingMeasure lam (fun n ↦ U n ω₀) (fun n ↦ V n ω₀)) := by
  classical
  let _ := hCox.isProbabilityMeasure
  let _ := hW_indep.isProbabilityMeasure
  obtain ⟨lam, ν, hlam, hν, hF0, hlk_eq, h0_lam, hbin_all⟩ :=
    ae_binary_and_initial_of_cox_eq_renewal hΛ_meas hL hΛ_nonneg hΛ_le hΛ_rc hCox
      hW_meas hW_indep hW_law hmap
  let Good : Set Ω := {ω | Λ 0 ω = lam ∧
    (∀ t : ℝ≥0, Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = lam) ∧
    (∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (t : ℝ)) (t : ℝ))}
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [h0_lam, hbin_all, hΛ_rc] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨E_null, hGood_sub, hE_meas, hE_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hGood_ae)
  let Λ' : ℝ → Ω → ℝ := fun s ω ↦
    if ω ∈ E_null then lam else if s < 0 then 0 else max 0 (min lam (Λ s ω))
  have hΛ'_meas : Measurable (Function.uncurry Λ') := by
    have heq : Function.uncurry Λ' = fun p : ℝ × Ω ↦
        if p.2 ∈ E_null then lam else if p.1 < 0 then 0 else max 0 (min lam (Λ p.1 p.2)) := rfl
    rw [heq]
    refine Measurable.ite (hE_meas.preimage measurable_snd) measurable_const ?_
    refine Measurable.ite (measurableSet_Iio.preimage measurable_fst) measurable_const ?_
    exact measurable_const.max (measurable_const.min hΛ_meas)
  have hΛ'_nn : ∀ s ω, 0 ≤ Λ' s ω := fun s ω ↦ by
    dsimp only [Λ']
    split_ifs
    · exact hlam.le
    · exact le_rfl
    · exact le_max_left 0 _
  have hΛ'_le : ∀ s ω, Λ' s ω ≤ lam := fun s ω ↦ by
    dsimp only [Λ']
    split_ifs
    · exact le_rfl
    · exact hlam.le
    · exact max_le hlam.le (min_le_left lam _)
  have hΛ'_eq_not_null : ∀ {ω : Ω}, ω ∉ E_null → ∀ t : ℝ≥0, Λ' (t : ℝ) ω = Λ (t : ℝ) ω := by
    intro ω hnot t
    have hG : ω ∈ Good := not_not.mp fun hc ↦ hnot (hGood_sub hc)
    dsimp only [Λ']
    rw [ite_eq_right hnot, ite_eq_right (not_lt.mpr t.coe_nonneg)]
    rcases hG.2.1 t with hz0 | hlam_t
    · rw [hz0, min_eq_right hlam.le, max_self]
    · rw [hlam_t, min_self, max_eq_right hlam.le]
  have hΛ'_0 : ∀ ω, Λ' 0 ω = lam := fun ω ↦ by
    by_cases hmem : ω ∈ E_null
    · simp [Λ', hmem]
    · have hG : ω ∈ Good := not_not.mp fun hc ↦ hmem (hGood_sub hc)
      simpa using (hΛ'_eq_not_null hmem 0).trans hG.1
  have hΛ'_bin : ∀ ω (t : ℝ≥0), Λ' (t : ℝ) ω = 0 ∨ Λ' (t : ℝ) ω = lam := fun ω t ↦ by
    by_cases hmem : ω ∈ E_null
    · exact Or.inr (by simp [Λ', hmem])
    · have hG : ω ∈ Good := not_not.mp fun hc ↦ hmem (hGood_sub hc)
      rw [hΛ'_eq_not_null hmem t]
      exact hG.2.1 t
  have hΛ'_rc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s ↦ Λ' s ω) (Set.Ici (t : ℝ)) (t : ℝ) := by
    intro ω t
    by_cases hmem : ω ∈ E_null
    · have hc : (fun s ↦ Λ' s ω) = fun _ ↦ lam := funext fun s ↦ by simp [Λ', hmem]
      rw [hc]
      exact continuousWithinAt_const
    · have hG : ω ∈ Good := not_not.mp fun hc ↦ hmem (hGood_sub hc)
      refine (hG.2.2 t).congr (fun s hs ↦ ?_) (hΛ'_eq_not_null hmem t)
      have hs_nn : 0 ≤ s := t.coe_nonneg.trans (Set.mem_Ici.mp hs)
      have hs_coe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs_nn
      simpa [hs_coe] using hΛ'_eq_not_null hmem (Real.toNNReal s)
  have hdir_ae : (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω))
      =ᵐ[P] (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ' (t : ℝ) ω)) := by
    have hae_not : ∀ᵐ ω ∂P, ω ∉ E_null := ae_iff.mpr (by simpa using hE_zero)
    filter_upwards [hae_not] with ω hnot
    congr 1; ext t; rw [hΛ'_eq_not_null hnot t]
  have hCox' : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ' (t : ℝ) ω)) :=
    hCox.congr hCox.measurable_left (measurable_withDensity_nnvolume hΛ'_meas)
      Filter.EventuallyEq.rfl hdir_ae
  obtain ⟨_, _, _, _, hφ_bounds, _, hana'⟩ :=
    exists_levyKhintchine_of_cox_eq_renewal hΛ'_meas hlam hΛ'_nn hΛ'_le hCox' hF0
      hW_meas hW_indep hW_law hmap
  let φ := TauCeti.laplaceTransform F
  let ψ := fun θ ↦ (1 - φ θ) / φ θ
  let U₀_ext := firstOffTimeExt Λ' lam
  have hU₀_ext_meas : Measurable U₀_ext :=
    measurable_firstOffTimeExt hΛ'_meas hlam hΛ'_nn hΛ'_le
  have hU₀_ext_pos : ∀ ω, 0 < U₀_ext ω :=
    firstOffTimeExt_pos hΛ'_meas hlam hΛ'_nn hΛ'_le hΛ'_0 hΛ'_bin hΛ'_rc
  let I_surv : ℝ → ℝ := fun α ↦
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(α * x)) *
      P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω}
  have hexp_int_Ioi : ∀ {α : ℝ}, 0 < α →
      IntegrableOn (fun x : ℝ ↦ Real.exp (-(α * x))) (Set.Ioi 0) volume := by
    intro α hα
    let _ := isProbabilityMeasure_expMeasure hα
    have h1 : IntegrableOn (fun x : ℝ ↦ (α * Real.exp (-(α * x))) • (1 : ℝ)) (Set.Ioi 0) volume :=
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hα (fun _ ↦ (1 : ℝ))).mp
        (integrable_const 1)
    have h2 : IntegrableOn
        (fun x : ℝ ↦ (1 / α) * ((α * Real.exp (-(α * x))) • (1 : ℝ))) (Set.Ioi 0) volume :=
      h1.const_mul (1 / α)
    refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, mul_one]
    field_simp
  have hsurv_meas : Measurable fun x : ℝ ↦ P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} := by
    have hanti : Antitone fun u : ℝ≥0 ↦ P.real {ω | (u : ℝ≥0∞) ≤ U₀_ext ω} := fun u₁ u₂ hu ↦
      measureReal_mono (fun ω hω ↦ (ENNReal.coe_le_coe.mpr hu).trans hω)
    exact hanti.measurable.comp measurable_real_toNNReal
  have hlim_lhs_α : ∀ {α : ℝ}, 0 < α →
      Tendsto (fun m : ℕ ↦
        (1 / (α + ((m : ℝ) + 1) * lam)) *
          ∫ t : ℝ≥0, (∫ ω, Real.exp (((m : ℝ) + 1) * cumIntensity Λ' t ω) ∂P)
            ∂TauCeti.Probability.nnrealExpMeasure (α + ((m : ℝ) + 1) * lam))
        atTop (𝓝 (I_surv α)) := by
    intro α hα
    have hterm_eq : ∀ m : ℕ,
        (1 / (α + ((m : ℝ) + 1) * lam)) *
          (∫ t : ℝ≥0, (∫ ω, Real.exp (((m : ℝ) + 1) * cumIntensity Λ' t ω) ∂P)
            ∂TauCeti.Probability.nnrealExpMeasure (α + ((m : ℝ) + 1) * lam)) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(α * x)) *
          (∫ ω, Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam (Real.toNNReal x) ω)) ∂P) := by
      intro m
      let θ_m : ℝ := α + ((m : ℝ) + 1) * lam
      have hθm : 0 < θ_m := by positivity
      let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθm
      have hz_lt : -θ_m / lam < -((m : ℝ) + 1) := by
        dsimp only [θ_m]
        rw [neg_add_rev, add_div, neg_div, neg_div, mul_div_cancel_right₀ _ hlam.ne']
        have hpos : 0 < α / lam := div_pos hα hlam
        linarith
      have hprod_m := (hana' θ_m hθm (-((m : ℝ) + 1)) hz_lt).1
      simp only [neg_neg] at hprod_m
      have hg_asm : AEStronglyMeasurable
          (fun t : ℝ≥0 ↦ ∫ ω, Real.exp (((m : ℝ) + 1) * cumIntensity Λ' t ω) ∂P)
          (TauCeti.Probability.nnrealExpMeasure θ_m) :=
        hprod_m.integral_prod_right.aestronglyMeasurable
      rw [TauCeti.Probability.nnrealExpMeasure_def,
        integral_map measurable_real_toNNReal.aemeasurable
          (by rw [← TauCeti.Probability.nnrealExpMeasure_def]; exact hg_asm),
        TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hθm,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      dsimp only [smul_eq_mul]
      have hθm_ne : θ_m ≠ 0 := hθm.ne'
      have hx_coe : ((Real.toNNReal x : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx.le
      have hc1 : (1 / θ_m) * (θ_m * Real.exp (-(θ_m * x)) *
          ∫ ω, Real.exp (((m : ℝ) + 1) * cumIntensity Λ' (Real.toNNReal x) ω) ∂P) =
          Real.exp (-(θ_m * x)) *
            ∫ ω, Real.exp (((m : ℝ) + 1) * cumIntensity Λ' (Real.toNNReal x) ω) ∂P := by
        field_simp
      rw [hc1, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [θ_m, onDeficit]
      rw [hx_coe]
      ring
    simp_rw [hterm_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Real.exp (-(α * x))) (fun m ↦ ?_) (hexp_int_Ioi hα)
      (fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_) ?_
    · have hg_anti : Antitone fun u : ℝ≥0 ↦
          ∫ ω, Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam u ω)) ∂P := by
        intro u₁ u₂ hu
        have hint_u : ∀ v : ℝ≥0, Integrable
            (fun ω ↦ Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam v ω))) P := fun v ↦ by
          have hm_v : Measurable fun ω ↦ onDeficit Λ' lam v ω :=
            measurable_const.sub ((measurable_cumIntensity_uncurry hΛ'_meas).comp
              (measurable_id.prodMk measurable_const))
          refine (integrable_const (1 : ℝ)).mono'
            ((Real.continuous_exp.measurable.comp
              (Measurable.neg (measurable_const.mul hm_v))).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
          exact mul_nonneg (by positivity) (onDeficit_nonneg hΛ'_meas hlam.le hΛ'_nn hΛ'_le v ω)
        refine integral_mono (hint_u u₂) (hint_u u₁) fun ω ↦ Real.exp_le_exp.mpr ?_
        exact neg_le_neg (mul_le_mul_of_nonneg_left
          (monotone_onDeficit hΛ'_meas hlam.le hΛ'_nn hΛ'_le ω hu) (by positivity))
      exact ((Real.continuous_exp.measurable.comp
        (Measurable.neg (measurable_const.mul measurable_id))).mul
          (hg_anti.measurable.comp measurable_real_toNNReal)).aestronglyMeasurable
    · have hint_u : Integrable
          (fun ω ↦ Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam (Real.toNNReal x) ω))) P := by
        have hm_v : Measurable fun ω ↦ onDeficit Λ' lam (Real.toNNReal x) ω :=
          measurable_const.sub ((measurable_cumIntensity_uncurry hΛ'_meas).comp
            (measurable_id.prodMk measurable_const))
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_exp.measurable.comp
            (Measurable.neg (measurable_const.mul hm_v))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (by positivity)
          (onDeficit_nonneg hΛ'_meas hlam.le hΛ'_nn hΛ'_le (Real.toNNReal x) ω)
      have hnn_int : 0 ≤ ∫ ω,
          Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam (Real.toNNReal x) ω)) ∂P :=
        integral_nonneg fun _ ↦ (Real.exp_pos _).le
      have hle1 : (∫ ω,
          Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam (Real.toNNReal x) ω)) ∂P) ≤ 1 := by
        calc ∫ ω, Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam (Real.toNNReal x) ω)) ∂P
            ≤ ∫ _ : Ω, (1 : ℝ) ∂P := integral_mono hint_u (integrable_const 1) fun ω ↦
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity)
                  (onDeficit_nonneg hΛ'_meas hlam.le hΛ'_nn hΛ'_le (Real.toNNReal x) ω)))
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn_int)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hle1
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_
      refine tendsto_const_nhds.mul ?_
      let u_x : ℝ≥0 := Real.toNNReal x
      let S_x : Set Ω := {ω | (u_x : ℝ≥0∞) ≤ U₀_ext ω}
      have hm_Sx : MeasurableSet S_x := measurableSet_le measurable_const hU₀_ext_meas
      have hSx_eq : P.real S_x = ∫ ω, S_x.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [integral_indicator_const 1 hm_Sx, smul_eq_mul, mul_one]
      change Tendsto
        (fun m : ℕ ↦ ∫ ω, Real.exp (-(((m : ℝ) + 1) * onDeficit Λ' lam u_x ω)) ∂P)
        atTop (𝓝 (P.real S_x))
      rw [hSx_eq]
      have hm_v : Measurable fun ω ↦ onDeficit Λ' lam u_x ω :=
        measurable_const.sub ((measurable_cumIntensity_uncurry hΛ'_meas).comp
          (measurable_id.prodMk measurable_const))
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun m ↦ ?_)
        (integrable_const 1) (fun m ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
      · exact (Real.continuous_exp.measurable.comp
          (Measurable.neg (measurable_const.mul hm_v))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (by positivity)
          (onDeficit_nonneg hΛ'_meas hlam.le hΛ'_nn hΛ'_le u_x ω)
      · by_cases hmem : ω ∈ S_x
        · have hd0 : onDeficit Λ' lam u_x ω = 0 :=
            (coe_le_firstOffTimeExt_iff hΛ'_meas hlam hΛ'_nn hΛ'_le u_x ω).mp hmem
          simp [S_x.indicator_of_mem hmem, hd0]
        · have hne0 : onDeficit Λ' lam u_x ω ≠ 0 := fun hd0 ↦
            hmem ((coe_le_firstOffTimeExt_iff hΛ'_meas hlam hΛ'_nn hΛ'_le u_x ω).mpr hd0)
          have hd_pos : 0 < onDeficit Λ' lam u_x ω :=
            lt_of_le_of_ne (onDeficit_nonneg hΛ'_meas hlam.le hΛ'_nn hΛ'_le u_x ω)
              (Ne.symm hne0)
          have htop_m : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * onDeficit Λ' lam u_x ω)
              atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hd_pos
          rw [S_x.indicator_of_notMem hmem]
          exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop_m)
  have hI1_pos : 0 < I_surv 1 := by
    let A_seq : ℕ → Set Ω := fun m ↦
      {ω | (Real.toNNReal (1 / ((m : ℝ) + 1)) : ℝ≥0∞) ≤ U₀_ext ω}
    have hA_union : ⋃ m, A_seq m = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases eq_or_ne (U₀_ext ω) ∞ with htop | hfin
      · exact ⟨0, by simp [A_seq, htop]⟩
      · let u₀ : ℝ≥0 := (U₀_ext ω).toNNReal
        have hu₀_eq : U₀_ext ω = (u₀ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
        have hu₀_pos : 0 < (u₀ : ℝ) := by
          have hp := hU₀_ext_pos ω
          rw [hu₀_eq, ENNReal.coe_pos, ← NNReal.coe_pos] at hp
          exact hp
        let m₀ : ℕ := ⌊1 / (u₀ : ℝ)⌋₊ + 1
        refine ⟨m₀, ?_⟩
        dsimp only [A_seq]
        rw [Set.mem_ofPred_eq, hu₀_eq, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
          Real.coe_toNNReal _ (by positivity)]
        have hlt_m : 1 / (u₀ : ℝ) < (m₀ : ℝ) + 1 := by
          dsimp only [m₀]; push_cast
          linarith [Nat.lt_floor_add_one (1 / (u₀ : ℝ))]
        have hmul1 : 1 < (u₀ : ℝ) * ((m₀ : ℝ) + 1) := by
          have h := (div_lt_iff₀ hu₀_pos).mp hlt_m
          linarith
        exact (div_le_iff₀ (by positivity)).mpr hmul1.le
    have hex_pos : ∃ m₀ : ℕ, P (A_seq m₀) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hu0 : P (⋃ m, A_seq m) = 0 := measure_iUnion_null hall0
      rw [hA_union, measure_univ] at hu0
      exact one_ne_zero hu0
    obtain ⟨m₀, hm₀_ne⟩ := hex_pos
    have hm₀_pos : 0 < P.real (A_seq m₀) := ENNReal.toReal_pos hm₀_ne (measure_ne_top P _)
    let δ₀ : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_le1 : δ₀ ≤ 1 :=
      div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]) (by positivity)
    have hint_Ioi1 : IntegrableOn
        (fun x : ℝ ↦ Real.exp (-(1 * x)) * P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω})
        (Set.Ioi 0) volume := by
      refine (hexp_int_Ioi zero_lt_one).mono'
        (((Real.continuous_exp.measurable.comp
          (Measurable.neg (measurable_const.mul measurable_id))).mul hsurv_meas)
            |>.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
      have hpr1 : P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} ≤ 1 := by
        rw [← probReal_univ (μ := P)]
        exact measureReal_mono (Set.subset_univ _)
      exact mul_le_of_le_one_right (Real.exp_pos _).le hpr1
    have hsub_int : ∫ x in Set.Ioo (0 : ℝ) δ₀,
        Real.exp (-(1 * x)) * P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} ≤ I_surv 1 :=
      setIntegral_mono_set hint_Ioi1
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
        (Eventually.of_forall fun _ hx ↦ hx.1)
    have hlow_int : δ₀ * (Real.exp (-1) * P.real (A_seq m₀)) ≤
        ∫ x in Set.Ioo (0 : ℝ) δ₀,
          Real.exp (-(1 * x)) * P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} := by
      calc δ₀ * (Real.exp (-1) * P.real (A_seq m₀))
          = ∫ _ in Set.Ioo (0 : ℝ) δ₀, Real.exp (-1) * P.real (A_seq m₀) := by
              rw [setIntegral_const, smul_eq_mul]
              congr 1
              rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hδ₀_pos.le]
        _ ≤ ∫ x in Set.Ioo (0 : ℝ) δ₀,
              Real.exp (-(1 * x)) * P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} := by
            refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
              (hint_Ioi1.mono_set fun _ hx ↦ hx.1) measurableSet_Ioo fun x hx ↦ ?_
            have hexp_le : Real.exp (-1) ≤ Real.exp (-(1 * x)) :=
              Real.exp_le_exp.mpr (by linarith [hx.2, hδ₀_le1])
            have hprob_le : P.real (A_seq m₀) ≤
                P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} := by
              refine measureReal_mono fun ω hω ↦ ?_
              have hto_le : Real.toNNReal x ≤ Real.toNNReal δ₀ :=
                Real.toNNReal_le_toNNReal hx.2.le
              exact (ENNReal.coe_le_coe.mpr hto_le).trans hω
            exact mul_le_mul hexp_le hprob_le measureReal_nonneg (Real.exp_pos _).le
    exact lt_of_lt_of_le (mul_pos hδ₀_pos (mul_pos (Real.exp_pos _) hm₀_pos))
      (hlow_int.trans hsub_int)
  let θ_seq : ℝ → ℕ → ℝ := fun α m ↦ α + ((m : ℝ) + 1) * lam
  have hθ_atTop : ∀ α : ℝ, Tendsto (θ_seq α) atTop atTop := fun α ↦
    (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hlam).atTop_add
      tendsto_const_nhds).congr fun m ↦ add_comm _ α
  have hψ_div_θ : ∀ α : ℝ, Tendsto (fun m : ℕ ↦ ψ (θ_seq α m) / θ_seq α m) atTop (𝓝 (1 / lam)) := by
    intro α
    have hlim0 := (tendsto_bernsteinLevyJumpExponent_div_atTop hν).comp (hθ_atTop α)
    have hlim1 : Tendsto
        (fun m : ℕ ↦ 1 / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m) / θ_seq α m)
        atTop (𝓝 (1 / lam + 0)) := tendsto_const_nhds.add hlim0
    rw [add_zero] at hlim1
    refine hlim1.congr' ?_
    filter_upwards [(hθ_atTop α).eventually_gt_atTop 0] with m hm
    dsimp only [Function.comp_apply, ψ, φ]
    rw [hlk_eq _ hm.le, add_div, mul_div_cancel_right₀ _ hm.ne']
  have hrhs_ident : ∀ {α : ℝ}, 0 < α → ∀ m : ℕ,
      (1 / θ_seq α m) *
        (∫ t : ℝ≥0, (∫ ω, Real.exp (((m : ℝ) + 1) * cumIntensity Λ' t ω) ∂P)
          ∂TauCeti.Probability.nnrealExpMeasure (θ_seq α m)) =
      (ψ (θ_seq α m) / θ_seq α m) /
        (α / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m)) := by
    intro α hα m
    have hθm : 0 < θ_seq α m := by dsimp only [θ_seq]; positivity
    have hz_lt : -θ_seq α m / lam < -((m : ℝ) + 1) := by
      dsimp only [θ_seq]
      rw [neg_add_rev, add_div, neg_div, neg_div, mul_div_cancel_right₀ _ hlam.ne']
      have hp : 0 < α / lam := div_pos hα hlam
      linarith
    have hev := (hana' (θ_seq α m) hθm (-((m : ℝ) + 1)) hz_lt).2
    simp only [neg_neg] at hev
    rw [hev]
    have hsub_eq : ψ (θ_seq α m) + -((m : ℝ) + 1) =
        α / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m) := by
      dsimp only [ψ, φ]
      rw [hlk_eq (θ_seq α m) hθm.le]
      dsimp only [θ_seq]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp
      ring
    change (1 / θ_seq α m) * (ψ (θ_seq α m) / (ψ (θ_seq α m) + -((m : ℝ) + 1))) =
      (ψ (θ_seq α m) / θ_seq α m) /
        (α / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m))
    rw [hsub_eq]
    have hθm_ne : θ_seq α m ≠ 0 := hθm.ne'
    have hJ_nn : 0 ≤ TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m) := by
      rw [TauCeti.bernsteinLevyJumpExponent_apply]
      exact integral_nonneg fun w ↦ sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθm.le w.coe_nonneg)))
    have hden_ne : α / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m) ≠ 0 := by
      have hp : 0 < α / lam := div_pos hα hlam
      linarith
    field_simp
  have hν_fin : IsFiniteMeasure ν := by
    let L₁ : ℕ → ℝ := fun m ↦
      (ψ (θ_seq 1 m) / θ_seq 1 m) /
        (1 / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m))
    have hL₁_lim : Tendsto L₁ atTop (𝓝 (I_surv 1)) := by
      have hl := hlim_lhs_α zero_lt_one
      refine hl.congr fun m ↦ ?_
      exact hrhs_ident zero_lt_one m
    let C_ν : ℝ := (1 / lam) / I_surv 1 - 1 / lam
    have hJ1_lim : Tendsto (fun m : ℕ ↦ TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m))
        atTop (𝓝 C_ν) := by
      have hdiv_lim : Tendsto (fun m : ℕ ↦ (ψ (θ_seq 1 m) / θ_seq 1 m) / L₁ m)
          atTop (𝓝 ((1 / lam) / I_surv 1)) := by
        have hd := (hψ_div_θ 1).div hL₁_lim hI1_pos.ne'
        exact hd.congr fun _ ↦ rfl
      have hdiv_eq : (fun m : ℕ ↦ (ψ (θ_seq 1 m) / θ_seq 1 m) / L₁ m) =
          fun m : ℕ ↦ 1 / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m) := by
        ext m
        have hθm : 0 < θ_seq 1 m := by dsimp only [θ_seq]; positivity
        have hψ_pos : 0 < ψ (θ_seq 1 m) :=
          div_pos (sub_pos.mpr (hφ_bounds _ hθm).2) (hφ_bounds _ hθm).1
        have hnum_ne : ψ (θ_seq 1 m) / θ_seq 1 m ≠ 0 := (div_pos hψ_pos hθm).ne'
        have hJ_nn : 0 ≤ TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m) := by
          rw [TauCeti.bernsteinLevyJumpExponent_apply]
          exact integral_nonneg fun w ↦ sub_nonneg.mpr
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθm.le w.coe_nonneg)))
        have hden_ne : 1 / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m) ≠ 0 := by
          positivity
        dsimp only [L₁]
        field_simp
      rw [hdiv_eq] at hdiv_lim
      have hsub := hdiv_lim.sub (tendsto_const_nhds (x := 1 / lam))
      change Tendsto
        (fun m : ℕ ↦ (1 / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m)) - 1 / lam)
        atTop (𝓝 ((1 / lam) / I_surv 1 - 1 / lam)) at hsub
      simpa only [add_sub_cancel_left] using hsub
    have hJ1_mono : Monotone (fun m : ℕ ↦ TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m)) := by
      intro m₁ m₂ hm
      dsimp only
      have hθ1 : 0 ≤ θ_seq 1 m₁ := by dsimp only [θ_seq]; positivity
      have hθ2 : 0 ≤ θ_seq 1 m₂ := by dsimp only [θ_seq]; positivity
      have hθ_le : θ_seq 1 m₁ ≤ θ_seq 1 m₂ := by
        dsimp only [θ_seq]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hm) 1) hlam.le) 1
      rw [TauCeti.bernsteinLevyJumpExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply]
      refine integral_mono
        (TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one hν.integrable_min_one hθ1)
        (TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one hν.integrable_min_one hθ2)
        fun w ↦ sub_le_sub_left (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right hθ_le w.coe_nonneg))) 1
    have hJ1_le : ∀ m : ℕ, TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m) ≤ C_ν := fun m₀ ↦
      ge_of_tendsto hJ1_lim (Filter.eventually_atTop.mpr ⟨m₀, fun _ hm ↦ hJ1_mono hm⟩)
    let f_enn : ℕ → ℝ≥0 → ℝ≥0∞ := fun m w ↦
      ENNReal.ofReal (1 - Real.exp (-(θ_seq 1 m * (w : ℝ))))
    have hf_meas : ∀ m, Measurable (f_enn m) := fun m ↦ by dsimp only [f_enn]; fun_prop
    have hf_mono : Monotone f_enn := fun m₁ m₂ hm w ↦ by
      dsimp only [f_enn]
      refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) 1)
      have hθ_le : θ_seq 1 m₁ ≤ θ_seq 1 m₂ := by
        dsimp only [θ_seq]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hm) 1) hlam.le) 1
      exact mul_le_mul_of_nonneg_right hθ_le w.coe_nonneg
    have hf_sup_one : ∀ w ∈ ({0}ᶜ : Set ℝ≥0), (⨆ m, f_enn m w) = 1 := by
      intro w hw
      have hw_ne0 : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
      have hw_pos : 0 < (w : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw_ne0)
      have hub : (⨆ m, f_enn m w) ≤ 1 := iSup_le fun m ↦
        ENNReal.ofReal_le_one.mpr (by linarith [Real.exp_pos (-(θ_seq 1 m * (w : ℝ)))])
      refine le_antisymm hub ?_
      by_contra hlt1
      push Not at hlt1
      have hne_top : (⨆ m, f_enn m w) ≠ ∞ := hlt1.ne_top
      let r : ℝ := (⨆ m, f_enn m w).toReal
      have hr_eq : (⨆ m, f_enn m w) = ENNReal.ofReal r :=
        (ENNReal.ofReal_toReal hne_top).symm
      have hr_lt1 : r < 1 := by
        have h1 : ENNReal.ofReal r < ENNReal.ofReal 1 := by simpa [← hr_eq] using hlt1
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1
      have hlim_real : Tendsto (fun m : ℕ ↦ 1 - Real.exp (-(θ_seq 1 m * (w : ℝ))))
          atTop (𝓝 1) := by
        have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(θ_seq 1 m * (w : ℝ)))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp ((hθ_atTop 1).atTop_mul_const hw_pos))
        simpa using tendsto_const_nhds.sub hexp0
      obtain ⟨m₀, hm₀⟩ := ((tendsto_order.mp hlim_real).1 r hr_lt1).exists
      have hpos_m₀ : 0 < 1 - Real.exp (-(θ_seq 1 m₀ * (w : ℝ))) :=
        lt_of_le_of_lt ENNReal.toReal_nonneg hm₀
      have hgt_r : ENNReal.ofReal r < f_enn m₀ w :=
        (ENNReal.ofReal_lt_ofReal_iff hpos_m₀).mpr hm₀
      exact not_lt_of_ge (le_iSup (fun m ↦ f_enn m w) m₀) (by rwa [hr_eq])
    have hcompl_le : ν ({0}ᶜ) ≤ ENNReal.ofReal C_ν := by
      have h1 : ν ({0}ᶜ) = ∫⁻ w in ({0}ᶜ : Set ℝ≥0), (⨆ m, f_enn m w) ∂ν := by
        calc ν ({0}ᶜ)
            = ∫⁻ _ in ({0}ᶜ : Set ℝ≥0), (1 : ℝ≥0∞) ∂ν := by
                rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
          _ = ∫⁻ w in ({0}ᶜ : Set ℝ≥0), (⨆ m, f_enn m w) ∂ν :=
                (setLIntegral_congr_fun (measurableSet_singleton 0).compl
                  (fun w hw ↦ (hf_sup_one w hw).symm))
      rw [h1, lintegral_iSup hf_meas hf_mono]
      refine iSup_le fun m ↦ ?_
      have hθm : 0 ≤ θ_seq 1 m := by dsimp only [θ_seq]; positivity
      have hint_m :=
        TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one hν.integrable_min_one hθm
      have hnn_m : ∀ w : ℝ≥0, 0 ≤ 1 - Real.exp (-(θ_seq 1 m * (w : ℝ))) := fun w ↦
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθm w.coe_nonneg)))
      calc ∫⁻ w in ({0}ᶜ : Set ℝ≥0), f_enn m w ∂ν
          ≤ ∫⁻ w, f_enn m w ∂ν := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (TauCeti.bernsteinLevyJumpExponent ν (θ_seq 1 m)) := by
              rw [TauCeti.bernsteinLevyJumpExponent_apply,
                ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ hnn_m)]
        _ ≤ ENNReal.ofReal C_ν := ENNReal.ofReal_le_ofReal (hJ1_le m)
    refine ⟨?_⟩
    have huniv_eq : (Set.univ : Set ℝ≥0) = {0} ∪ {0}ᶜ := (Set.union_compl_self {0}).symm
    rw [huniv_eq, measure_union disjoint_compl_right (measurableSet_singleton 0).compl,
      hν.measure_singleton_zero, zero_add]
    exact hcompl_le.trans_lt ENNReal.ofReal_lt_top
  have hI_surv_eq : ∀ {α : ℝ}, 0 < α →
      I_surv α = 1 / (α + lam * ν.real Set.univ) := by
    intro α hα
    have hJ_lim_α : Tendsto
        (fun m : ℕ ↦ TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m))
        atTop (𝓝 (ν.real Set.univ)) := by
      have h1_eq : ν.real Set.univ = ∫ _ : ℝ≥0, (1 : ℝ) ∂ν := by
        rw [integral_const, smul_eq_mul, mul_one]
      rw [h1_eq]
      simp_rw [TauCeti.bernsteinLevyJumpExponent_apply]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun _ ↦ by fun_prop) (integrable_const 1)
        (fun m ↦ ae_of_all _ fun w ↦ ?_) ?_
      · have hθm : 0 < θ_seq α m := by dsimp only [θ_seq]; positivity
        have hnn : 0 ≤ 1 - Real.exp (-(θ_seq α m * (w : ℝ))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg hθm.le w.coe_nonneg)))
        rw [Real.norm_of_nonneg hnn]
        linarith [Real.exp_pos (-(θ_seq α m * (w : ℝ)))]
      · have hae_ne0 : ∀ᵐ w ∂ν, w ≠ 0 :=
          ae_iff.mpr (by simpa [Set.ofPred_eq_eq_singleton] using hν.measure_singleton_zero)
        filter_upwards [hae_ne0] with w hw
        have hw_pos : 0 < (w : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
        have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(θ_seq α m * (w : ℝ)))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp ((hθ_atTop α).atTop_mul_const hw_pos))
        simpa using tendsto_const_nhds.sub hexp0
    have hrhs_lim : Tendsto
        (fun m : ℕ ↦
          (ψ (θ_seq α m) / θ_seq α m) /
            (α / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m)))
        atTop (𝓝 (1 / (α + lam * ν.real Set.univ))) := by
      have hden_ne : α / lam + ν.real Set.univ ≠ 0 := by
        have hp : 0 < α / lam := div_pos hα hlam
        have hnn : 0 ≤ ν.real Set.univ := measureReal_nonneg
        linarith
      have hd := (hψ_div_θ α).div
        ((tendsto_const_nhds (x := α / lam)).add hJ_lim_α) hden_ne
      change Tendsto
        (fun m : ℕ ↦
          (ψ (θ_seq α m) / θ_seq α m) /
            (α / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m)))
        atTop (𝓝 ((1 / lam) / (α / lam + ν.real Set.univ))) at hd
      have halg : (1 / lam) / (α / lam + ν.real Set.univ) =
          1 / (α + lam * ν.real Set.univ) := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hd2 : α + lam * ν.real Set.univ ≠ 0 := by
          have hnn : 0 ≤ ν.real Set.univ := measureReal_nonneg
          nlinarith
        field_simp
      rwa [halg] at hd
    have hlhs_lim : Tendsto
        (fun m : ℕ ↦
          (ψ (θ_seq α m) / θ_seq α m) /
            (α / lam + TauCeti.bernsteinLevyJumpExponent ν (θ_seq α m)))
        atTop (𝓝 (I_surv α)) :=
      (hlim_lhs_α hα).congr fun m ↦ hrhs_ident hα m
    exact tendsto_nhds_unique hlhs_lim hrhs_lim
  by_cases hν_zero : ν Set.univ = 0
  · have hν_eq0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν_zero
    let G₀ : Measure ℝ≥0 := Measure.dirac 0
    have hG₀_prob : IsProbabilityMeasure G₀ := inferInstance
    have hLST₀ : ∀ θ : ℝ, 0 ≤ θ →
        ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂F = kingmanLST lam 1 G₀ θ := by
      intro θ hθ
      dsimp only [G₀]
      rw [kingmanLST_dirac_zero]
      rcases eq_or_lt_of_le hθ with rfl | hθ_pos
      · simp [hlam.ne']
      · have hlk := hlk_eq θ hθ
        rw [hν_eq0, TauCeti.bernsteinLevyJumpExponent_apply, integral_zero_measure, add_zero] at hlk
        have hφ_pos := (hφ_bounds θ hθ_pos).1
        have hφ_eq : ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂F = TauCeti.laplaceTransform F θ := by
          rw [TauCeti.laplaceTransform_apply]
          refine integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
        rw [hφ_eq]
        have hφ_ne : TauCeti.laplaceTransform F θ ≠ 0 := hφ_pos.ne'
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hd_ne : lam + θ ≠ 0 := by positivity
        rw [div_eq_iff hφ_ne] at hlk
        rw [eq_div_iff hd_ne]
        calc TauCeti.laplaceTransform F θ * (lam + θ)
            = TauCeti.laplaceTransform F θ * lam +
                (1 / lam * θ * TauCeti.laplaceTransform F θ) * lam := by
              field_simp
          _ = TauCeti.laplaceTransform F θ * lam +
                (1 - TauCeti.laplaceTransform F θ) * lam := by rw [← hlk]
          _ = lam := by ring
    have hF_law₀ : F = randomFailureLaw lam 1 G₀ := by
      let _ := isProbabilityMeasure_randomFailureLaw hlam zero_lt_one G₀
      refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
      rw [hLST₀ θ hθ, integral_exp_randomFailureLaw hlam zero_lt_one hθ]
    have hF_exp : F = TauCeti.Probability.nnrealExpMeasure lam :=
      hF_law₀.trans (randomFailureLaw_dirac_zero hlam zero_lt_one)
    refine ⟨lam, 1, G₀, hlam, zero_lt_one, hG₀_prob, hF0, h0_lam, hbin_all,
      Or.inl ⟨rfl, hF_exp⟩, hLST₀, hF_law₀,
      fun hU_m hU_i hU_l hV_m hV_i hV_l hUV ↦
        dir_ident_of_randomFailureLaw hΛ_meas hL hΛ_nonneg hΛ_le hCox hW_meas hW_indep hW_law
          hmap hlam zero_lt_one G₀ hF_law₀ hU_m hU_i hU_l hV_m hV_i hV_l hUV⟩
  · have hν_top : ν Set.univ ≠ ∞ := measure_ne_top ν Set.univ
    have hν_real_pos : 0 < ν.real Set.univ := ENNReal.toReal_pos hν_zero hν_top
    let k : ℝ := lam * ν.real Set.univ
    have hk_pos : 0 < k := mul_pos hlam hν_real_pos
    let G : Measure ℝ≥0 := (ν Set.univ)⁻¹ • ν
    have hG_prob : IsProbabilityMeasure G := by
      refine ⟨?_⟩
      dsimp only [G]
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν_zero hν_top]
    have hG0 : G {0} = 0 := by
      dsimp only [G]
      rw [smul_apply, hν.measure_singleton_zero, smul_zero]
    have hν_smul_G : ν = (ν Set.univ) • G := by
      ext s hs
      dsimp only [G]
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hν_zero hν_top, one_mul]
    have hLST : ∀ θ : ℝ, 0 ≤ θ →
        ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂F = kingmanLST lam k G θ := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ with rfl | hθ_pos
      · simp [kingmanLST_zero hlam.ne']
      · have hlk := hlk_eq θ hθ
        have hJ_eq : TauCeti.bernsteinLevyJumpExponent ν θ =
            (k / lam) * ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G := by
          rw [TauCeti.bernsteinLevyJumpExponent_apply]
          conv_lhs => rw [hν_smul_G]
          rw [integral_smul_measure, smul_eq_mul]
          have hkr : (ν Set.univ).toReal = k / lam := by
            dsimp only [k]; rw [Measure.real, mul_div_cancel_left₀ _ hlam.ne']
          rw [hkr]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun z ↦ by ring_nf)
        rw [hJ_eq] at hlk
        have hφ_pos := (hφ_bounds θ hθ_pos).1
        have hφ_eq : ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂F = TauCeti.laplaceTransform F θ := by
          rw [TauCeti.laplaceTransform_apply]
          refine integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
        rw [hφ_eq, kingmanLST_def]
        set Ig : ℝ := ∫ z : ℝ≥0, (1 - Real.exp (-θ * (z : ℝ))) ∂G
        have hIg_nn : 0 ≤ Ig := integral_nonneg fun z ↦ sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) z.coe_nonneg))
        have hφ_ne : TauCeti.laplaceTransform F θ ≠ 0 := hφ_pos.ne'
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have hden_ne : lam + θ + k * Ig ≠ 0 := by positivity
        rw [div_eq_iff hφ_ne] at hlk
        rw [eq_div_iff hden_ne]
        calc TauCeti.laplaceTransform F θ * (lam + θ + k * Ig)
            = TauCeti.laplaceTransform F θ * lam +
                ((1 / lam * θ + k / lam * Ig) * TauCeti.laplaceTransform F θ) * lam := by
              field_simp; ring
          _ = TauCeti.laplaceTransform F θ * lam +
                (1 - TauCeti.laplaceTransform F θ) * lam := by rw [← hlk]
          _ = lam := by ring
    have hF_law : F = randomFailureLaw lam k G := by
      let _ := isProbabilityMeasure_randomFailureLaw hlam hk_pos G
      refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
      rw [hLST θ hθ, integral_exp_randomFailureLaw hlam hk_pos hθ]
    have hU₀_top_zero : P {ω | U₀_ext ω = ∞} = 0 := by
      have hreal_le : ∀ m : ℕ,
          P.real {ω | U₀_ext ω = ∞} ≤ (1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1) + k) := by
        intro m
        let α_m : ℝ := 1 / ((m : ℝ) + 1)
        have hαm : 0 < α_m := by positivity
        have hint_Ioi_m : IntegrableOn
            (fun x : ℝ ↦ Real.exp (-(α_m * x)) * P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω})
            (Set.Ioi 0) volume := by
          refine (hexp_int_Ioi hαm).mono'
            (((Real.continuous_exp.measurable.comp
              (Measurable.neg (measurable_const.mul measurable_id))).mul hsurv_meas)
                |>.aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
          have hpr1 : P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} ≤ 1 := by
            rw [← probReal_univ (μ := P)]
            exact measureReal_mono (Set.subset_univ _)
          exact mul_le_of_le_one_right (Real.exp_pos _).le hpr1
        have hexp_val : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(α_m * x)) = 1 / α_m := by
          let _ := isProbabilityMeasure_expMeasure hαm
          have h1 := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hαm (fun _ ↦ (1 : ℝ))
          simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
          have h2 : (∫ x in Set.Ioi (0 : ℝ), α_m * Real.exp (-(α_m * x))) =
              α_m * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(α_m * x)) := integral_const_mul _ _
          rw [h2] at h1
          rw [eq_div_iff hαm.ne', mul_comm]
          exact h1.symm
        have hle_int : P.real {ω | U₀_ext ω = ∞} * (1 / α_m) ≤ I_surv α_m := by
          rw [← hexp_val, ← integral_const_mul]
          refine setIntegral_mono_on ((hexp_int_Ioi hαm).const_mul _) hint_Ioi_m
            measurableSet_Ioi fun x _ ↦ ?_
          rw [mul_comm (P.real _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine measureReal_mono fun ω hω ↦ ?_
          rw [Set.mem_ofPred_eq] at hω ⊢
          rw [hω]
          exact le_top
        rw [hI_surv_eq hαm] at hle_int
        have hmul := mul_le_mul_of_nonneg_left hle_int hαm.le
        have h1 : α_m * (P.real {ω | U₀_ext ω = ∞} * (1 / α_m)) = P.real {ω | U₀_ext ω = ∞} := by
          have hne : α_m ≠ 0 := hαm.ne'
          field_simp
        rw [h1, mul_one_div] at hmul
        exact hmul
      have hlim0 : Tendsto
          (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1) + k)) atTop (𝓝 0) := by
        have hc0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hd := hc0.div (hc0.add (tendsto_const_nhds (x := k)))
          (by linarith : (0 : ℝ) + k ≠ 0)
        change Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1) + k))
          atTop (𝓝 ((0 : ℝ) / (0 + k))) at hd
        simpa using hd
      have hreal0 : P.real {ω | U₀_ext ω = ∞} = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 hreal_le)
          measureReal_nonneg
      exact (measureReal_eq_zero_iff (μ := P)).mp hreal0
    let U₀ : Ω → ℝ≥0 := fun ω ↦ (U₀_ext ω).toNNReal
    have hU₀_meas : Measurable U₀ := ENNReal.measurable_toNNReal.comp hU₀_ext_meas
    have hU₀_ae_fin : ∀ᵐ ω ∂P, U₀_ext ω ≠ ∞ :=
      ae_iff.mpr (by simpa using hU₀_top_zero)
    have hU₀_path : ∀ᵐ ω ∂P, (∀ t < U₀ ω, Λ (t : ℝ) ω = lam) ∧ Λ (U₀ ω : ℝ) ω = 0 := by
      have hae_not_null : ∀ᵐ ω ∂P, ω ∉ E_null := ae_iff.mpr (by simpa using hE_zero)
      filter_upwards [hU₀_ae_fin, hae_not_null] with ω hfin hnot
      obtain ⟨hbef, hat⟩ := firstOffTimeExt_path_props hΛ'_meas hlam hΛ'_nn hΛ'_le
        hΛ'_bin hΛ'_rc hfin
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rw [← hΛ'_eq_not_null hnot t]; exact hbef t ht
      · rw [← hΛ'_eq_not_null hnot (U₀ ω)]; exact hat
    have hU₀_lap : ∀ α : ℝ, 0 ≤ α →
        ∫ ω, Real.exp (-α * (U₀ ω : ℝ)) ∂P = k / (k + α) := by
      intro α hα
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp [hk_pos.ne']
      · let _ := isProbabilityMeasure_expMeasure hα_pos
        let E_ind : Set (Ω × ℝ) := {p | p.2 ≤ (U₀ p.1 : ℝ)}
        have hm_E : MeasurableSet E_ind :=
          measurableSet_le measurable_snd ((measurable_coe_nnreal_real.comp hU₀_meas).comp
            measurable_fst)
        let f_ind : Ω × ℝ → ℝ := E_ind.indicator fun _ ↦ 1
        have hint_prod : Integrable f_ind (P.prod (expMeasure α)) :=
          (integrable_const (1 : ℝ)).indicator hm_E
        have hord1 : ∫ p, f_ind p ∂(P.prod (expMeasure α)) =
            1 - ∫ ω, Real.exp (-α * (U₀ ω : ℝ)) ∂P := by
          rw [integral_prod _ hint_prod]
          have hinner : ∀ ω : Ω,
              ∫ x : ℝ, f_ind (ω, x) ∂expMeasure α = 1 - Real.exp (-α * (U₀ ω : ℝ)) := by
            intro ω
            have hpt : (fun x : ℝ ↦ f_ind (ω, x)) =
                (Set.Iic (U₀ ω : ℝ)).indicator fun _ ↦ (1 : ℝ) := by
              ext x; by_cases hx : x ≤ (U₀ ω : ℝ) <;> simp [f_ind, E_ind, hx]
            rw [hpt, integral_indicator_const 1 measurableSet_Iic, smul_eq_mul, mul_one]
            have hcompl : Set.Iic (U₀ ω : ℝ) = (Set.Ioi (U₀ ω : ℝ))ᶜ := by
              ext x; simp
            rw [hcompl, measureReal_compl measurableSet_Ioi, probReal_univ,
              TauCeti.Probability.measureReal_Ioi_expMeasure hα_pos (U₀ ω : ℝ),
              ite_eq_left (U₀ ω).coe_nonneg, neg_mul]
          simp_rw [hinner]
          have hint_exp : Integrable (fun ω ↦ Real.exp (-α * (U₀ ω : ℝ))) P := by
            refine (integrable_const (1 : ℝ)).mono'
              ((Real.continuous_exp.measurable.comp
                (measurable_const.mul (measurable_coe_nnreal_real.comp hU₀_meas)))
                  |>.aestronglyMeasurable)
              (ae_of_all _ fun ω ↦ ?_)
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) (U₀ ω).coe_nonneg
          rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul]
        have hord2 : ∫ p, f_ind p ∂(P.prod (expMeasure α)) = α / (α + k) := by
          rw [integral_prod_symm _ hint_prod]
          have hinner_x : ∀ᵐ x ∂expMeasure α,
              ∫ ω, f_ind (ω, x) ∂P = P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} := by
            filter_upwards [TauCeti.Probability.ae_pos_expMeasure α] with x hx
            have hae_ω : (fun ω ↦ f_ind (ω, x)) =ᵐ[P]
                ({ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω} : Set Ω).indicator fun _ ↦ (1 : ℝ) := by
              filter_upwards [hU₀_ae_fin] with ω hfin
              have hu_eq : U₀_ext ω = (U₀ ω : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
              have hiff : x ≤ (U₀ ω : ℝ) ↔ (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω := by
                rw [hu_eq, ENNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe]
              by_cases hle : x ≤ (U₀ ω : ℝ)
              · have hr := hiff.mp hle
                simp [f_ind, E_ind, hle, hr]
              · have hr : ¬ (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω := fun hc ↦ hle (hiff.mpr hc)
                simp [f_ind, E_ind, hle, hr]
            rw [integral_congr_ae hae_ω,
              integral_indicator_const 1 (measurableSet_le measurable_const hU₀_ext_meas),
              smul_eq_mul, mul_one]
          rw [integral_congr_ae hinner_x,
            TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hα_pos]
          have hpull : (∫ x in Set.Ioi (0 : ℝ),
              (α * Real.exp (-(α * x))) • P.real {ω | (Real.toNNReal x : ℝ≥0∞) ≤ U₀_ext ω}) =
              α * I_surv α := by
            dsimp only [I_surv, smul_eq_mul]
            simp_rw [mul_assoc]
            exact integral_const_mul α _
          rw [hpull, hI_surv_eq hα_pos]
          dsimp only [k]
          ring
        have heq_12 : 1 - ∫ ω, Real.exp (-α * (U₀ ω : ℝ)) ∂P = α / (α + k) :=
          hord1.symm.trans hord2
        have hd_ne : k + α ≠ 0 := by positivity
        have hd_ne' : α + k ≠ 0 := by positivity
        have hsub : ∫ ω, Real.exp (-α * (U₀ ω : ℝ)) ∂P = 1 - α / (α + k) := by linarith
        rw [hsub]
        field_simp
        ring
    have hU₀_law_nn : HasLaw U₀ (TauCeti.Probability.nnrealExpMeasure k) P := by
      let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk_pos
      let _ := isProbabilityMeasure_expMeasure hk_pos
      refine ⟨hU₀_meas.aemeasurable, ?_⟩
      refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun α hα ↦ ?_
      have hc : Continuous fun u : ℝ≥0 ↦ Real.exp (-α * (u : ℝ)) := by fun_prop
      rw [integral_map hU₀_meas.aemeasurable hc.aestronglyMeasurable, hU₀_lap α hα]
      rw [TauCeti.Probability.nnrealExpMeasure_def,
        integral_map measurable_real_toNNReal.aemeasurable hc.aestronglyMeasurable]
      have hae_exp : (fun y : ℝ ↦ Real.exp (-α * (Real.toNNReal y : ℝ))) =ᵐ[expMeasure k]
          fun y : ℝ ↦ Real.exp ((-α) * y) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure k] with y hy
        rw [Real.coe_toNNReal y hy.le]
      rw [integral_congr_ae hae_exp]
      have hlt_k : -α < k := by linarith
      have hmgf := TauCeti.Probability.mgf_id_expMeasure hk_pos (t := -α) hlt_k
      rw [mgf] at hmgf
      simpa [sub_neg_eq_add] using hmgf.symm
    have hU₀_law_real : HasLaw (fun ω ↦ (U₀ ω : ℝ)) (expMeasure k) P := by
      let _ := isProbabilityMeasure_expMeasure hk_pos
      have hm := (hasLaw_map (P := TauCeti.Probability.nnrealExpMeasure k) (X := NNReal.toReal)
        measurable_coe_nnreal_real.aemeasurable).fun_comp hU₀_law_nn
      have hmap_coe : (TauCeti.Probability.nnrealExpMeasure k).map NNReal.toReal =
          expMeasure k := by
        rw [TauCeti.Probability.nnrealExpMeasure_def,
          Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
        have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure k] id := by
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure k] with x hx
          exact Real.coe_toNNReal x hx.le
        rw [Measure.map_congr hae, Measure.map_id]
      rwa [hmap_coe] at hm
    have hU₀_mem : IsMemorylessSurvival (fun s : ℝ ↦ P.real {ω | s < (U₀ ω : ℝ)}) := by
      have htail_eq : ∀ s : ℝ, 0 ≤ s →
          P.real {ω | s < (U₀ ω : ℝ)} = Real.exp (-k * s) := by
        intro s hs
        have h1 : P.real {ω | s < (U₀ ω : ℝ)} = (expMeasure k).real (Set.Ioi s) := by
          rw [← hU₀_law_real.map_eq,
            map_measureReal_apply (f := fun ω ↦ (U₀ ω : ℝ))
              (measurable_coe_nnreal_real.comp hU₀_meas) measurableSet_Ioi]
          rfl
        rw [h1, TauCeti.Probability.measureReal_Ioi_expMeasure hk_pos s, ite_eq_left hs, neg_mul]
      rw [isMemorylessSurvival_iff]
      refine ⟨by rw [htail_eq 0 le_rfl]; simp, ?_, ?_, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ h12
        dsimp only
        rw [htail_eq s₂ (Set.mem_Ici.mp hs₂), htail_eq s₁ (Set.mem_Ici.mp hs₁)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · intro s₁ hs₁ s₂ hs₂
        rw [htail_eq (s₁ + s₂) (add_nonneg hs₁ hs₂), htail_eq s₁ hs₁, htail_eq s₂ hs₂,
          mul_add, ← Real.exp_add]
      · refine ⟨1, zero_lt_one, ?_, ?_⟩
        · rw [htail_eq 1 zero_le_one]; exact Real.exp_pos _
        · rw [htail_eq 1 zero_le_one, Real.exp_lt_one_iff]; linarith
    exact ⟨lam, k, G, hlam, hk_pos, hG_prob, hF0, h0_lam, hbin_all,
      Or.inr ⟨hG0, U₀, hU₀_meas, hU₀_path, hU₀_mem, hU₀_law_real, hU₀_law_nn⟩,
      hLST, hF_law,
      fun hU_m hU_i hU_l hV_m hV_i hV_l hUV ↦
        dir_ident_of_randomFailureLaw hΛ_meas hL hΛ_nonneg hΛ_le hCox hW_meas hW_indep hW_law
          hmap hlam hk_pos G hF_law hU_m hU_i hU_l hV_m hV_i hV_l hUV⟩

end NecessitySynthesis

end Papers.arxiv_2409_18362

end

end
