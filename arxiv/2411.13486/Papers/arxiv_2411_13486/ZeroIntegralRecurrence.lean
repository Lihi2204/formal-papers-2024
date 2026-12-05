module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v1), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2411_13486.SpecialFlow
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.MeasureTheory.Measure.Hausdorff
import Papers.arxiv_2411_13486.CylindricalCascade
import Papers.arxiv_2411_13486.CylindricalFlow

/-!
# Recurrence with Zero Orbital Integrals

This module formalizes the continuous-time zero-integral recurrence results from Valery V.
Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals*
(`arXiv:2411.13486v1`). For a finite-measure-preserving ergodic flow $T_t : X \to X$ and an
integrable zero-mean observable $f : X \to \mathbb{R}$ with orbital integral
$\sigma(t, x) = \int_0^t f(T_s x)\,\mathrm{d}s$, we prove the local positive-measure zero-integral
return lemma, topological zero-integral recurrence $T_{t_k} x \to x$ for locally continuous flows,
open-positive metric flows, compact metric spaces (Denisova's theorem), two-sided special flows on
`SpecialPhaseL2 r` (including planar under-graph phase spaces over $S
\subseteq
\mathbb{R}$), and ergodic torus windings on `UnitAddTorus d` (together with the Fourier /
$\mathbb{Q}$-linear-independence characterization of ergodicity), as well as the general
measurable-flow and special-flow set-return theorems $T_{t_k} x \in E$ with $\sigma(t_k, x) = 0$.

## Main declarations

- `exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero`
- `ae_exists_strictMono_tendsto_zero_integral_of_locallyContinuous`
- `ae_exists_strictMono_tendsto_zero_integral_of_isOpenPosMeasure`
- `ae_exists_strictMono_tendsto_zero_integral_of_compact_continuous`
- `exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2`
- `exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2_real`
- `ae_exists_strictMono_tendsto_zero_integral_specialFlowL2`
- `ae_exists_strictMono_tendsto_zero_integral_specialFlowL2_realSubtype`
- `torusWindingFlow`,
  `measurePreserving_torusWindingFlow`
- `isErgodicSemiflow_torusWindingFlow_iff_linearIndependent`
- `ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow`
-
  `ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow_of_linearIndependent`
- `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero`
- `ae_restrict_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero`
-
  `ae_exists_strictMono_tendsto_zero_integral_of_measurable_isOpenPosMeasure`
- `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlow`
- `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlowL2`
- `not_exists_tendsto_atTop_flowOrbitalIntegral_const_one_eq_zero`
- `isErgodicSemiflow_torusWindingFlow_fin_one`
- `not_isErgodicSemiflow_torusWindingFlow_fin_two_const`

## Source correspondence

Corresponds to `arXiv:2411.13486v1` (`main.tex`):

- Abstract, line 39: general ergodic-flow set return with zero orbital integrals
  (`ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero`,
  `ae_restrict_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero`).
- Section 1, lines 76–78 (Russian lines 282–284): Denisova's theorem on compact metric spaces
  (`ae_exists_strictMono_tendsto_zero_integral_of_compact_continuous`).
- Section 1, lines 82–83 and Section 2, lines 140–145 (Russian lines 286–287, 354–361):
  zero-integral set return for special ergodic flows
  (`ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlow`,
  `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlowL2`).
- Section 1, lines 87–88 (Russian lines 292–295): open-positive metric flow corollary
  (`ae_exists_strictMono_tendsto_zero_integral_of_measurable_isOpenPosMeasure`,
  `ae_exists_strictMono_tendsto_zero_integral_of_isOpenPosMeasure`).
- Section 2, lines 97–98, 126–137 (Russian lines 306–307, 338–352): local positive-measure return
  lemma and topological zero-integral recurrence for special ergodic flows and ergodic torus
  windings (`exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero`,
  `exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2`,
  `exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2_real`,
  `ae_exists_strictMono_tendsto_zero_integral_specialFlowL2`,
  `ae_exists_strictMono_tendsto_zero_integral_specialFlowL2_realSubtype`,
  `torusWindingFlow`,
  `isErgodicSemiflow_torusWindingFlow_iff_linearIndependent`,
  `ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow`,
  `ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow_of_linearIndependent`).

## Formalization notes

None (integrability hypotheses `Integrable f μ` and `Integrable r μ` implicit in the paper's
zero-mean and finite-area suspension setup are stated explicitly).
-/

public section

open Filter Function Set TopologicalSpace
open scoped ComplexConjugate ENNReal Interval Topology

/-! ### 1. Unified Metric Zero-Integral Recurrence Engine -/

namespace Papers.arxiv_2411_13486

open MeasureTheory Dynamics

section MetricRecurrenceEngine

private lemma flowOrbitalIntegral_neg_apply {X : Type*} (T : ℝ → X → X) (f : X → ℝ) (t : ℝ)
    (x : X) : flowOrbitalIntegral T (-f) t x = -flowOrbitalIntegral T f t x := by
  rw [flowOrbitalIntegral_def, flowOrbitalIntegral_def]; exact intervalIntegral.integral_neg

private lemma cylindricalFlow_one_iterate_of_locallyIntegrable {X : Type*} {T : ℝ → X → X}
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (f₀ : X → ℝ) {x : X}
    (hloc : LocallyIntegrable (fun s : ℝ ↦ f₀ (T s x)) volume) :
    ∀ (n : ℕ) (r : ℝ),
      (cylindricalFlow T f₀ 1)^[n] (x, r) = (T (n : ℝ) x, r + flowOrbitalIntegral T f₀ (n : ℝ) x)
  | 0, _ => by simp [h0 x]
  | n + 1, r => by
      rw [Function.iterate_succ_apply',
        cylindricalFlow_one_iterate_of_locallyIntegrable h0 hadd f₀ hloc n r,
        cylindricalFlow_apply, ← hadd (n : ℝ) 1 x, add_assoc,
        ← flowOrbitalIntegral_add_all hadd f₀ hloc (n : ℝ) 1, Nat.cast_add, Nat.cast_one]

private lemma nullMeasurableSet_forall_dist_le {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [SFinite μ] {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    (δ r : ℝ) :
    NullMeasurableSet {z : X | ∀ s ∈ Icc (-δ) δ, dist (T s z) z ≤ r} μ := by
  let H : Set (X × ℝ) := {p : X × ℝ | p.2 ∈ Icc (-δ) δ ∧ r < dist (T p.2 p.1) p.1}
  have hH_meas : MeasurableSet H :=
    (measurableSet_Icc.preimage measurable_snd).inter
      (measurableSet_lt measurable_const ((hT_meas.comp measurable_swap).dist measurable_fst))
  have heq : {z : X | ∀ s ∈ Icc (-δ) δ, dist (T s z) z ≤ r} = (Prod.fst '' H)ᶜ := by
    ext z; simp [H, not_lt]
  exact heq ▸ (hH_meas.nullMeasurableSet_fst_image μ).compl

private lemma exists_uniform_slope_and_ball_subset {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hT_meas : Measurable (Function.uncurry T)) {f₀ : X → ℝ} (hf₀_meas : Measurable f₀)
    {E₁ : Set X} (hE₁_meas : MeasurableSet E₁) (hE₁_pos : μ E₁ ≠ 0) (hE₁_f : ∀ z ∈ E₁, 0 < f₀ z)
    (hE₁_deriv : ∀ z ∈ E₁, HasDerivAt (fun t : ℝ ↦ flowOrbitalIntegral T f₀ t z) (f₀ z) 0)
    (hE₁_cont : ∀ z ∈ E₁, ∃ η > 0, ContinuousOn (fun s : ℝ ↦ T s z) (Icc (-η) η))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ (U : Set X) (δ₀ c₀ : ℝ),
      MeasurableSet U ∧ U ⊆ E₁ ∧ μ U ≠ 0 ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < c₀ ∧
      (∀ z ∈ U, c₀ < flowOrbitalIntegral T f₀ δ₀ z ∧
        flowOrbitalIntegral T f₀ (-δ₀) z < -c₀) ∧
      (∀ z ∈ U, ∀ s ∈ Icc (-δ₀) δ₀, dist (T s z) z ≤ 1 / (4 * (N : ℝ))) ∧
      (∀ x ∈ U, ∀ y ∈ U, dist x y < 1 / (2 * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r₀ : ℝ := 1 / (4 * (N : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  let δ : ℕ → ℝ := fun q ↦ 1 / ((q : ℝ) + 2)
  let c : ℕ → ℕ → ℝ := fun m q ↦ (1 / ((m : ℝ) + 1)) * δ q
  let W : ℕ × ℕ → Set X := fun p ↦
    E₁ ∩ {z : X | c p.1 p.2 < flowOrbitalIntegral T f₀ (δ p.2) z ∧
        flowOrbitalIntegral T f₀ (-δ p.2) z < -c p.1 p.2} ∩
      {z : X | ∀ s ∈ Icc (-δ p.2) (δ p.2), dist (T s z) z ≤ r₀}
  have hW_nm : ∀ p : ℕ × ℕ, NullMeasurableSet (W p) μ := fun p ↦
    (hE₁_meas.inter ((measurableSet_lt measurable_const
      (measurable_flowOrbitalIntegral hT_meas hf₀_meas (δ p.2))).inter
      (measurableSet_lt (measurable_flowOrbitalIntegral hT_meas hf₀_meas (-δ p.2))
        measurable_const))).nullMeasurableSet.inter
      (nullMeasurableSet_forall_dist_le μ hT_meas (δ p.2) r₀)
  have hE₁_cov : E₁ ⊆ ⋃ p : ℕ × ℕ, W p := fun z hz ↦ by
    have hfz : 0 < f₀ z := hE₁_f z hz
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hfz)
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * flowOrbitalIntegral T f₀ t z) (𝓝[≠] 0) (𝓝 (f₀ z)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul] using hE₁_deriv z hz
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      (tendsto_order.mp hslope).1 (f₀ z / 2) (half_lt_self hfz)
    obtain ⟨η, hη_pos, hη_cont⟩ := hE₁_cont z hz
    have hcont0 : ContinuousAt (fun s : ℝ ↦ dist (T s z) z) 0 :=
      (hη_cont.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hη_pos) hη_pos)).dist continuousAt_const
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
      (hcont0.eventually (gt_mem_nhds (by simpa [h0 z] using hr₀_pos)))
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (lt_min hδ₁_pos hδ₂_pos)
    have hδq_pos : 0 < δ q := by dsimp [δ]; positivity
    have hδq_lt : δ q < min δ₁ δ₂ :=
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans_le hq.le
    refine mem_iUnion.mpr ⟨(m, q), ⟨hz, ?_, ?_⟩, fun s hs ↦ ?_⟩
    · have h3 := mul_lt_mul_of_pos_right (hm.trans (hδ₁
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hδq_pos]
            exact hδq_lt.trans_le (min_le_left _ _)) hδq_pos.ne')) hδq_pos
      rwa [(show (δ q)⁻¹ * flowOrbitalIntegral T f₀ (δ q) z * δ q =
          flowOrbitalIntegral T f₀ (δ q) z by field_simp [hδq_pos.ne'])] at h3
    · have h3 := mul_lt_mul_of_pos_right (hm.trans (hδ₁
        (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδq_pos]
            exact hδq_lt.trans_le (min_le_left _ _)) (neg_ne_zero.mpr hδq_pos.ne'))) hδq_pos
      rw [(show (-δ q)⁻¹ * flowOrbitalIntegral T f₀ (-δ q) z * δ q =
          -flowOrbitalIntegral T f₀ (-δ q) z by field_simp [hδq_pos.ne'])] at h3
      dsimp [c]; linarith
    · exact (hδ₂ (by rw [Real.dist_eq, sub_zero]
                     exact (abs_le.mpr hs).trans_lt (hδq_lt.trans_le (min_le_right _ _)))).le
  obtain ⟨⟨m, q⟩, hW_pos⟩ : ∃ p : ℕ × ℕ, μ (W p) ≠ 0 := by
    by_contra! hall0; exact hE₁_pos (measure_mono_null hE₁_cov (measure_iUnion_null hall0))
  obtain ⟨W', hW'_sub, hW'_meas, hW'_ae⟩ := (hW_nm (m, q)).exists_measurable_subset_ae_eq
  have hW'_pos : μ W' ≠ 0 := by rwa [measure_congr hW'_ae]
  have : Nonempty X := (nonempty_of_measure_ne_zero hE₁_pos).nonempty
  have hd_cov : W' ⊆ ⋃ k : ℕ, W' ∩ Metric.ball (denseSeq X k) r₀ := fun z hz ↦
    let ⟨k, hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq X) z r₀ hr₀_pos
    mem_iUnion.mpr ⟨k, hz, Metric.mem_ball.mpr hk⟩
  obtain ⟨k, hk_pos⟩ : ∃ k : ℕ, μ (W' ∩ Metric.ball (denseSeq X k) r₀) ≠ 0 := by
    by_contra! hall0; exact hW'_pos (measure_mono_null hd_cov (measure_iUnion_null hall0))
  refine ⟨W' ∩ Metric.ball (denseSeq X k) r₀, δ q, c m q,
    hW'_meas.inter Metric.isOpen_ball.measurableSet, fun z hz ↦ ((hW'_sub hz.1).1).1, hk_pos,
    by dsimp [δ]; positivity, by dsimp [δ]; exact div_lt_one (by positivity) |>.mpr (by linarith),
    by dsimp [c, δ]; positivity, fun z hz ↦ ((hW'_sub hz.1).1).2, fun z hz ↦ (hW'_sub hz.1).2,
    fun x hx y hy ↦ (dist_triangle_right _ _ _).trans_lt <|
      (add_lt_add (Metric.mem_ball.mp hx.2) (Metric.mem_ball.mp hy.2)).trans_eq <| by
        dsimp [r₀]; field_simp [hN_pos.ne']; ring⟩

private lemma exists_zero_orbitalIntegral_near_return {X : Type*} [PseudoMetricSpace X]
    {T : ℝ → X → X} (hadd : ∀ s t x, T (s + t) x = T t (T s x)) {f₀ : X → ℝ}
    {δ₀ c₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt1 : δ₀ < 1) {N : ℕ} (hN : 1 ≤ N)
    {x : X} (hloc : LocallyIntegrable (fun s : ℝ ↦ f₀ (T s x)) volume) {n : ℕ} (hn : N + 2 ≤ n)
    (hdist_xz : dist x (T (n : ℝ) x) < 1 / (2 * (N : ℝ)))
    (hslope_pos : c₀ < flowOrbitalIntegral T f₀ δ₀ (T (n : ℝ) x))
    (hslope_neg : flowOrbitalIntegral T f₀ (-δ₀) (T (n : ℝ) x) < -c₀)
    (hsmall : ∀ s ∈ Icc (-δ₀) δ₀, dist (T s (T (n : ℝ) x)) (T (n : ℝ) x) ≤ 1 / (4 * (N : ℝ)))
    (hbound_n : |flowOrbitalIntegral T f₀ (n : ℝ) x| < c₀) :
    ∃ t : ℝ, (N : ℝ) < t ∧ dist x (T t x) < 1 / (N : ℝ) ∧
      flowOrbitalIntegral T f₀ t x = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Φ : ℝ → ℝ := fun t ↦ flowOrbitalIntegral T f₀ t x
  have hΦ_cont : Continuous Φ := continuous_flowOrbitalIntegral_of_locallyIntegrable hloc
  obtain ⟨hlow_n, hhigh_n⟩ := abs_lt.mp hbound_n
  have hdist_of_mem : ∀ {t : ℝ}, t - (n : ℝ) ∈ Icc (-δ₀) δ₀ → dist x (T t x) < 1 / (N : ℝ) :=
    fun {t} hs_mem ↦ by
      have hTt : T t x = T (t - (n : ℝ)) (T (n : ℝ) x) := by
        rw [← hadd (n : ℝ) (t - (n : ℝ)) x, add_sub_cancel]
      have h34 : 1 / (2 * (N : ℝ)) + 1 / (4 * (N : ℝ)) < 1 / (N : ℝ) := by
        have h1 : 1 / (2 * (N : ℝ)) + 1 / (4 * (N : ℝ)) = 3 / (4 * (N : ℝ)) := by
          field_simp [hN_pos.ne']; ring
        rw [h1, div_lt_div_iff₀ (by positivity) hN_pos]; linarith
      rw [hTt]
      exact (dist_triangle_right _ _ _).trans_lt
        ((add_lt_add_of_lt_of_le hdist_xz (hsmall _ hs_mem)).trans h34)
  rcases le_or_gt (Φ (n : ℝ)) 0 with hΦn_le | hΦn_gt
  · have hΦ_add : 0 < Φ ((n : ℝ) + δ₀) := by
      dsimp [Φ]; rw [flowOrbitalIntegral_add_all hadd f₀ hloc (n : ℝ) δ₀]; linarith
    obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc (by linarith : (n : ℝ) ≤ (n : ℝ) + δ₀)
      hΦ_cont.continuousOn ⟨hΦn_le, hΦ_add.le⟩
    exact ⟨t, (show (N : ℝ) < n by exact_mod_cast (by omega : N < n)).trans_le ht_mem.1,
      hdist_of_mem ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ht0⟩
  · have hΦ_sub : Φ ((n : ℝ) - δ₀) < 0 := by
      dsimp [Φ]; rw [sub_eq_add_neg, flowOrbitalIntegral_add_all hadd f₀ hloc (n : ℝ) (-δ₀)]
      linarith
    obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc (by linarith : (n : ℝ) - δ₀ ≤ (n : ℝ))
      hΦ_cont.continuousOn ⟨hΦ_sub.le, hΦn_gt.le⟩
    exact ⟨t, by linarith [ht_mem.1, show (N : ℝ) + 2 ≤ (n : ℝ) by exact_mod_cast hn],
      hdist_of_mem ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ht0⟩

/-- **Positive-measure local zero-integral return lemma**: on a second-countable pseudometric space
$X$ with measurable open sets, finite measure $\mu$, and a jointly measurable $\mu$-preserving
ergodic flow $T$ whose orbits are $\mu$-almost everywhere continuous near $t = 0$, for any
zero-mean $f \in L^1(\mu)$, measurable $E \subseteq \{x \mid f(x) > 0\}$ with $\mu(E) \ne 0$, and
$N \ge 1$, there is a measurable $B \subseteq E$ with $\mu(B) \ne 0$ whose points admit $t > N$
satisfying $\mathrm{dist}(x, T_t x) < 1 / N$ and $\int_0^t f(T_s x)\,\mathrm{d}s = 0$. -/
theorem exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ)
    (h_loc_cont : ∀ᵐ x ∂μ, ∃ η > 0, ContinuousOn (fun s : ℝ ↦ T s x) (Icc (-η) η))
    {f : X → ℝ} (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0)
    {E : Set X} (hE : MeasurableSet E) (hE_pos_f : ∀ x ∈ E, 0 < f x) (hE_meas_pos : μ E ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ E ∧ μ B ≠ 0 ∧
      ∀ x ∈ B, ∃ t : ℝ, (N : ℝ) < t ∧ dist x (T t x) < 1 / (N : ℝ) ∧
        flowOrbitalIntegral T f t x = 0 := by
  let f₀ : X → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_eq : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μ := hf_int.congr hf₀_eq
  have hf₀_mean : ∫ x, f₀ x ∂μ = 0 := (integral_congr_ae hf₀_eq.symm).trans hf_mean
  have hgood_ae : ∀ᵐ z ∂μ, f z = f₀ z ∧
      (∀ t : ℝ, flowOrbitalIntegral T f t z = flowOrbitalIntegral T f₀ t z) ∧
      LocallyIntegrable (fun s : ℝ ↦ f₀ (T s z)) volume ∧
      HasDerivAt (fun t : ℝ ↦ flowOrbitalIntegral T f₀ t z) (f₀ z) 0 ∧
      (∃ η > 0, ContinuousOn (fun s : ℝ ↦ T s z) (Icc (-η) η)) := by
    filter_upwards [hf₀_eq, ae_flowOrbitalIntegral_congr hT_meas hT_mp hf₀_eq,
      ae_locallyIntegrable_orbit hT_meas hT_mp hf₀_int,
      ae_hasDerivAt_flowOrbitalIntegral_zero h0 hadd hT_meas hT_mp hf₀_int, h_loc_cont]
      with z h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood_ae)
  let E₁ : Set X := E \ Z
  have hE₁_good : ∀ z ∈ E₁, f z = f₀ z ∧
      (∀ t : ℝ, flowOrbitalIntegral T f t z = flowOrbitalIntegral T f₀ t z) ∧
      LocallyIntegrable (fun s : ℝ ↦ f₀ (T s z)) volume ∧
      HasDerivAt (fun t : ℝ ↦ flowOrbitalIntegral T f₀ t z) (f₀ z) 0 ∧
      (∃ η > 0, ContinuousOn (fun s : ℝ ↦ T s z) (Icc (-η) η)) :=
    fun z hz ↦ not_not.mp fun hnot ↦ hz.2 (hZ_sub hnot)
  obtain ⟨U, δ₀, c₀, hU_meas, hU_sub, hU_pos, hδ₀_pos, hδ₀_lt1, hc₀_pos,
    hU_slope, hU_small, hU_diam⟩ :=
    exists_uniform_slope_and_ball_subset h0 hT_meas hf₀_meas (hE.diff hZ_meas)
      (by rwa [measure_sdiff_null hZ_zero]) (fun z hz ↦ (hE₁_good z hz).1 ▸ hE_pos_f z hz.1)
      (fun z hz ↦ (hE₁_good z hz).2.2.2.1) (fun z hz ↦ (hE₁_good z hz).2.2.2.2) hN
  let J : Set ℝ := Ioo (-c₀ / 2) (c₀ / 2)
  have hJ_meas : MeasurableSet J := measurableSet_Ioo
  have hJ_pos : volume J ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hcons := conservative_cylindricalFlow_of_pos h0 hadd hT_meas hT_mp hT_erg hf₀_meas
    hf₀_int hf₀_mean zero_lt_one
  have hrec := hcons.ae_mem_imp_frequently_image_mem (hU_meas.prod hJ_meas).nullMeasurableSet
  obtain ⟨Z_rec, hZr_sub, hZr_meas, hZr_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hrec)
  rw [Measure.prod_apply hZr_meas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hZr_meas)]
    at hZr_zero
  let Z_X : Set X := {x : X | volume (Prod.mk x ⁻¹' Z_rec) ≠ 0}
  have hZX_meas : MeasurableSet Z_X :=
    (measurable_measure_prodMk_left hZr_meas) (measurableSet_singleton 0).compl
  have hZX_zero : μ Z_X = 0 := ae_iff.mp (hZr_zero.mono fun _ hx ↦ hx)
  refine ⟨U \ Z_X, hU_meas.diff hZX_meas, fun x hx ↦ (hU_sub hx.1).1,
    by rwa [measure_sdiff_null hZX_zero], fun x hx ↦ ?_⟩
  obtain ⟨r, hrJ, hxr_notZ⟩ : ∃ r ∈ J, (x, r) ∉ Z_rec := by
    by_contra! hall
    exact hJ_pos (measure_mono_null (show J ⊆ Prod.mk x ⁻¹' Z_rec from hall) (not_not.mp hx.2))
  have hxr_rec : (x, r) ∈ U ×ˢ J →
      ∃ᶠ n : ℕ in atTop, (cylindricalFlow T f₀ 1)^[n] (x, r) ∈ U ×ˢ J :=
    not_not.mp fun hnot ↦ hxr_notZ (hZr_sub hnot)
  obtain ⟨n, hn_ge, hn_mem⟩ := frequently_atTop.mp (hxr_rec ⟨hx.1, hrJ⟩) (N + 2)
  have hloc_x := (hE₁_good x (hU_sub hx.1)).2.2.1
  rw [cylindricalFlow_one_iterate_of_locallyIntegrable h0 hadd f₀ hloc_x n r] at hn_mem
  obtain ⟨t, htN, hdist_t, hzero_t⟩ :=
    exists_zero_orbitalIntegral_near_return hadd hδ₀_pos hδ₀_lt1 hN hloc_x hn_ge
      (hU_diam x hx.1 (T (n : ℝ) x) hn_mem.1) (hU_slope (T (n : ℝ) x) hn_mem.1).1
      (hU_slope (T (n : ℝ) x) hn_mem.1).2 (hU_small (T (n : ℝ) x) hn_mem.1)
      (abs_lt.mpr ⟨by linarith [hrJ.2, hn_mem.2.1], by linarith [hrJ.1, hn_mem.2.2]⟩)
  exact ⟨t, htN, hdist_t, ((hE₁_good x (hU_sub hx.1)).2.1 t).trans hzero_t⟩

private lemma ae_forall_exists_gt_dist_lt_zero_integral_of_pos
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ)
    (h_loc_cont : ∀ᵐ x ∂μ, ∃ η > 0, ContinuousOn (fun s : ℝ ↦ T s x) (Icc (-η) η))
    {f : X → ℝ} (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, 0 < f x → ∀ N : ℕ, 1 ≤ N →
      ∃ t : ℝ, (N : ℝ) < t ∧ dist x (T t x) < 1 / (N : ℝ) ∧ flowOrbitalIntegral T f t x = 0 := by
  let f₀ : X → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_eq : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μ := hf_int.congr hf₀_eq
  have hf₀_mean : ∫ x, f₀ x ∂μ = 0 := (integral_congr_ae hf₀_eq.symm).trans hf_mean
  have hall_N : ∀ N : ℕ, ∀ᵐ x ∂μ, 1 ≤ N → 0 < f₀ x →
      ∃ t : ℝ, (N : ℝ) < t ∧ dist x (T t x) < 1 / (N : ℝ) ∧
        flowOrbitalIntegral T f₀ t x = 0 := fun N ↦ by
    by_cases hN : 1 ≤ N
    · let G : Set (X × ℝ) := {p : X × ℝ | (N : ℝ) < p.2 ∧ dist p.1 (T p.2 p.1) < 1 / (N : ℝ) ∧
          flowOrbitalIntegral T f₀ p.2 p.1 = 0}
      have hG_meas : MeasurableSet G :=
        (measurableSet_lt measurable_const measurable_snd).inter
          ((measurableSet_lt (measurable_fst.dist (hT_meas.comp measurable_swap))
              measurable_const).inter
            (((measurable_flowOrbitalIntegral_uncurry hT_meas hf₀_meas).comp measurable_swap)
              (measurableSet_singleton 0)))
      let Bad : Set X := {x : X | 0 < f₀ x} \ (Prod.fst '' G)
      have hBad_nm : NullMeasurableSet Bad μ :=
        (measurableSet_lt measurable_const hf₀_meas).nullMeasurableSet.diff
          (hG_meas.nullMeasurableSet_fst_image μ)
      have hBad_zero : μ Bad = 0 := by
        by_contra hBad_pos
        obtain ⟨E, hE_sub, hE_meas, hE_ae⟩ := hBad_nm.exists_measurable_subset_ae_eq
        obtain ⟨B, -, hBE, hB_pos, hB_ret⟩ :=
          exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero h0 hadd hT_meas hT_mp
            hT_erg h_loc_cont hf₀_int hf₀_mean hE_meas (fun x hx ↦ (hE_sub hx).1)
            (by rwa [measure_congr hE_ae]) hN
        obtain ⟨x, hxB⟩ := nonempty_of_measure_ne_zero hB_pos
        obtain ⟨t, htN, hdist, hzero⟩ := hB_ret x hxB
        exact (hE_sub (hBE hxB)).2 ⟨(x, t), ⟨htN, hdist, hzero⟩, rfl⟩
      filter_upwards [compl_mem_ae_iff.mpr hBad_zero] with x hx _ hfx
      have hx_img : x ∈ Prod.fst '' G := by by_contra hnot; exact hx ⟨hfx, hnot⟩
      rcases hx_img with ⟨⟨_, t⟩, htG, rfl⟩
      exact ⟨t, htG.1, htG.2.1, htG.2.2⟩
    · exact Eventually.of_forall fun _ h1 ↦ (hN h1).elim
  filter_upwards [hf₀_eq, ae_flowOrbitalIntegral_congr hT_meas hT_mp hf₀_eq,
    ae_all_iff.mpr hall_N] with x hfx hflow hxN hpos N hN
  obtain ⟨t, htN, hdist, hzero⟩ := hxN N hN (hfx ▸ hpos)
  exact ⟨t, htN, hdist, (hflow t).trans hzero⟩

private noncomputable def metricZeroSeqAux {P : ℝ → Prop} {D : ℕ → ℝ → Prop}
    (hx : ∀ N : ℕ, 1 ≤ N → ∃ t : ℝ, (N : ℝ) < t ∧ D N t ∧ P t) : ℕ → ℝ
  | 0 => (hx 1 le_rfl).choose
  | k + 1 => (hx (max (k + 2) (⌊metricZeroSeqAux hx k⌋₊ + 1)) (by omega)).choose

private lemma extract_strictMono_atTop_of_forall_gt {P : ℝ → Prop} {D : ℕ → ℝ → Prop}
    (hx : ∀ N : ℕ, 1 ≤ N → ∃ t : ℝ, (N : ℝ) < t ∧ D N t ∧ P t) :
    ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k : ℕ, P (tk k)) ∧
      (D 1 (tk 0) ∧ ∀ k : ℕ, ∃ M : ℕ, k + 2 ≤ M ∧ D M (tk (k + 1))) := by
  let tk : ℕ → ℝ := metricZeroSeqAux hx
  have htk_mono : StrictMono tk := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : tk k < ((⌊tk k⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (tk k)
    exact (h1.trans_le (Nat.cast_le.mpr (le_max_right _ _))).trans
      (hx (max (k + 2) (⌊metricZeroSeqAux hx k⌋₊ + 1)) (by omega)).choose_spec.1
  have htk_ge : ∀ k : ℕ, (k : ℝ) ≤ tk k := fun
    | 0 => (Nat.cast_le.mpr (Nat.zero_le 1)).trans (hx 1 le_rfl).choose_spec.1.le
    | k + 1 => (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_left _ _))).trans
        (hx (max (k + 2) (⌊metricZeroSeqAux hx k⌋₊ + 1)) (by omega)).choose_spec.1.le
  have htk_P : ∀ k : ℕ, P (tk k) := fun
    | 0 => (hx 1 le_rfl).choose_spec.2.2
    | k + 1 => (hx (max (k + 2) (⌊metricZeroSeqAux hx k⌋₊ + 1)) (by omega)).choose_spec.2.2
  exact ⟨tk, htk_mono, tendsto_atTop_mono htk_ge tendsto_natCast_atTop_atTop, htk_P,
    (hx 1 le_rfl).choose_spec.2.1, fun k ↦ ⟨max (k + 2) (⌊metricZeroSeqAux hx k⌋₊ + 1),
      le_max_left _ _,
      (hx (max (k + 2) (⌊metricZeroSeqAux hx k⌋₊ + 1)) (by omega)).choose_spec.2.1⟩⟩

private lemma extract_strictMono_atTop_tendsto_of_forall_gt_dist_lt {X : Type*}
    [PseudoMetricSpace X] (T : ℝ → X → X) (f : X → ℝ) (x : X)
    (hx : ∀ N : ℕ, 1 ≤ N →
      ∃ t : ℝ, (N : ℝ) < t ∧ dist x (T t x) < 1 / (N : ℝ) ∧ flowOrbitalIntegral T f t x = 0) :
    ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k : ℕ, flowOrbitalIntegral T f (tk k) x = 0) ∧
      Tendsto (fun k ↦ T (tk k) x) atTop (𝓝 x) := by
  obtain ⟨tk, htk_mono, htk_top, htk_P, hD0, hDsucc⟩ := extract_strictMono_atTop_of_forall_gt hx
  have htk_dist : ∀ k : ℕ, dist (T (tk k) x) x < 1 / ((k : ℝ) + 1) := fun
    | 0 => by rw [dist_comm]; simpa using hD0
    | k + 1 => by
      obtain ⟨M, hM_ge, hDM⟩ := hDsucc k
      rw [dist_comm]
      exact hDM.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM_ge))
  refine ⟨tk, htk_mono, htk_top, htk_P, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  exact ⟨K, fun k hk ↦ (htk_dist k).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hk 1)) hK)⟩

/-- **Topological zero-integral recurrence for locally continuous ergodic flows**: on a
second-countable pseudometric space $X$ with measurable open sets, finite measure $\mu$, and a
jointly measurable $\mu$-preserving ergodic flow $T$ whose orbits are $\mu$-almost everywhere
continuous near $t = 0$, for every zero-mean $f \in L^1(\mu)$, $\mu$-almost every $x$ with
$f(x) \ne 0$ admits $t_k \to +\infty$ with $\sigma(t_k, x) = 0$ and $T_{t_k} x \to x$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_of_locallyContinuous
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ)
    (h_loc_cont : ∀ᵐ x ∂μ, ∃ η > 0, ContinuousOn (fun s : ℝ ↦ T s x) (Icc (-η) η))
    {f : X → ℝ} (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, f x ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral T f (tk k) x = 0) ∧
      Tendsto (fun k ↦ T (tk k) x) atTop (𝓝 x) := by
  have hneg_mean : ∫ x, (-f) x ∂μ = 0 := by simp [integral_neg, hf_mean]
  filter_upwards [ae_forall_exists_gt_dist_lt_zero_integral_of_pos h0 hadd hT_meas hT_mp hT_erg
      h_loc_cont hf_int hf_mean,
    ae_forall_exists_gt_dist_lt_zero_integral_of_pos h0 hadd hT_meas hT_mp hT_erg
      h_loc_cont hf_int.neg hneg_mean] with x hx_pos hx_neg hfx_ne
  refine extract_strictMono_atTop_tendsto_of_forall_gt_dist_lt T f x fun N hN ↦ ?_
  rcases lt_or_gt_of_ne hfx_ne with hlt | hgt
  · obtain ⟨t, htN, hdist, hzero⟩ := hx_neg (neg_pos.mpr hlt) N hN
    exact ⟨t, htN, hdist, neg_eq_zero.mp (flowOrbitalIntegral_neg_apply T f t x ▸ hzero)⟩
  · exact hx_pos hgt N hN

end MetricRecurrenceEngine

/-! ### 2. Open-Positive Metric Flows & Denisova's Compact Continuous Theorem -/

section ContinuousMetricFlows

/-- **Open-positive metric zero-integral recurrence**: on a metric Borel space $X$ carrying a
finite measure $\mu$ that gives positive measure to nonempty open sets, for any continuous
$\mu$-preserving ergodic flow $T$ and zero-mean $f \in L^1(\mu)$, $\mu$-almost every $x$ with
$f(x) \ne 0$ admits $t_k \to +\infty$ with $\sigma(t_k, x) = 0$ and $T_{t_k} x \to x$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_of_isOpenPosMeasure
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (T : _root_.Flow ℝ X) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ) {f : X → ℝ} (hf_int : Integrable f μ)
    (hf_mean : ∫ x, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, f x ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral T f (tk k) x = 0) ∧
      Tendsto (fun k ↦ T (tk k) x) atTop (𝓝 x) := by
  have : SecondCountableTopology X :=
    secondCountableTopology_of_isOpenPosMeasure_sigmaFinite (μ := μ)
  exact ae_exists_strictMono_tendsto_zero_integral_of_locallyContinuous
    T.map_zero_apply (fun s t x ↦ add_comm s t ▸ T.map_add t s x) T.cont'.measurable hT_mp hT_erg
    (Eventually.of_forall fun _ ↦ ⟨1, zero_lt_one,
      (T.continuous continuous_id continuous_const).continuousOn⟩) hf_int hf_mean

/-- **Denisova's zero-integral recurrence theorem**: on a compact metric Borel space $X$ with a
finite measure $\mu$, for any continuous $\mu$-preserving ergodic flow $T$ and continuous zero-mean
observable $f : X \to \mathbb{R}$, $\mu$-almost every $x$ with $f(x) \ne 0$ admits $t_k \to +\infty$
such that $\sigma(t_k, x) = 0$ and $T_{t_k} x \to x$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_of_compact_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (T : _root_.Flow ℝ X)
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) (hT_erg : IsErgodicSemiflow T μ)
    {f : X → ℝ} (hf_cont : Continuous f) (hf_mean : ∫ x, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, f x ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral T f (tk k) x = 0) ∧
      Tendsto (fun k ↦ T (tk k) x) atTop (𝓝 x) :=
  ae_exists_strictMono_tendsto_zero_integral_of_locallyContinuous
    T.map_zero_apply (fun s t x ↦ add_comm s t ▸ T.map_add t s x) T.cont'.measurable hT_mp hT_erg
    (Eventually.of_forall fun _ ↦ ⟨1, zero_lt_one,
      (T.continuous continuous_id continuous_const).continuousOn⟩)
    (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) hf_mean

end ContinuousMetricFlows

/-! ### 3. Special Ergodic Flows on `SpecialPhaseL2` & Planar Specialization -/

section SpecialFlowRecurrence

private lemma secondCountableTopology_specialPhaseL2 {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] (r : A → ℝ) :
    SecondCountableTopology (SpecialPhaseL2 r) := by
  have : SecondCountableTopology (WithLp 2 (A × ℝ)) :=
    (⟨rfl⟩ : Topology.IsInducing (@WithLp.ofLp 2 (A × ℝ))).secondCountableTopology
  infer_instance

private lemma opensMeasurableSpace_specialPhaseL2 {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] (r : A → ℝ) :
    OpensMeasurableSpace (SpecialPhaseL2 r) := by
  have : OpensMeasurableSpace (WithLp 2 (A × ℝ)) :=
    ⟨by change @borel (WithLp 2 (A × ℝ))
          (instTopologicalSpaceProd.induced (@WithLp.ofLp 2 (A × ℝ))) ≤ _
        rw [borel_comap]; exact MeasurableSpace.comap_mono OpensMeasurableSpace.borel_le⟩
  infer_instance

private lemma ae_exists_pos_continuousOn_specialFlowL2 {A : Type*} [PseudoMetricSpace A]
    [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ] (P : A ≃ᵐ A)
    (hP : MeasurePreserving P μ μ) {r : A → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ a, 0 < r a)
    (hr_int : Integrable r μ) :
    ∀ᵐ x ∂(specialPhaseL2Measure μ r),
      ∃ η > 0, ContinuousOn (fun s : ℝ ↦ specialFlowL2 P.toEquiv r s x) (Icc (-η) η) := by
  have h_susp : ∀ᵐ p ∂(suspensionMeasure μ r),
      p ∈ specialPhaseSpace r ∧ p.1 ∈ nonExplodingBaseSet P.toEquiv r ∧ 0 < p.2 := by
    by_cases h_pos : 0 < ∫ a, r a ∂μ
    · rw [suspensionMeasure_of_integrable_pos μ hr_int h_pos]
      have hne_zero : μ (nonExplodingBaseSet P.toEquiv r)ᶜ = 0 :=
        ae_iff.mp (ae_mem_nonExplodingBaseSet P hP hr_meas (Eventually.of_forall hr_pos))
      let Z₁ : Set (A × ℝ) := (nonExplodingBaseSet P.toEquiv r)ᶜ ×ˢ univ
      let Z₂ : Set (A × ℝ) := univ ×ˢ ({(0 : ℝ)} : Set ℝ)
      have hZ₁_zero : (μ.prod volume) Z₁ = 0 := by rw [Measure.prod_prod, hne_zero, zero_mul]
      have hZ₂_zero : (μ.prod volume) Z₂ = 0 := by
        rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
      have hnull : (ENNReal.ofReal (∫ a, r a ∂μ)⁻¹ •
          (μ.prod volume).restrict (specialPhaseSpace r))
          ((specialPhaseSpace r \ (Z₁ ∪ Z₂))ᶜ) = 0 := by
        rw [smul_apply, smul_eq_mul, mul_eq_zero]; right
        rw [Measure.restrict_apply' (measurableSet_specialPhaseSpace hr_meas)]
        refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hZ₁_zero hZ₂_zero)
        by_contra hnot; exact hp.1 ⟨hp.2, hnot⟩
      filter_upwards [mem_ae_iff.mpr hnull] with p ⟨hp_sf, hp_not⟩
      exact ⟨hp_sf, not_not.mp fun hna ↦ hp_not (Or.inl ⟨hna, trivial⟩),
        lt_of_le_of_ne ((mem_specialPhaseSpace_iff r p).mp hp_sf).1
          (fun h0 ↦ hp_not (Or.inr ⟨trivial, h0.symm⟩))⟩
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos)]; simp
  filter_upwards [(measurePreserving_ofLp_coe_specialPhaseL2 μ hr_meas).quasiMeasurePreserving.ae
    h_susp] with x ⟨_, ha, hb⟩
  obtain ⟨δ, hδ_pos, hδ_iso⟩ := exists_pos_forall_dist_specialFlowL2_eq P.toEquiv r ha hb
  refine ⟨δ / 2, half_pos hδ_pos, Metric.continuousOn_iff.mpr fun s hs ε hε ↦
    ⟨ε, hε, fun t ht hst ↦ ?_⟩⟩
  rw [hδ_iso ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ← Real.dist_eq]
  exact hst

/-- **Positive-measure local zero-integral return for special ergodic flows on `SpecialPhaseL2`**:
over a second-countable pseudometric base $A$ with measurable open sets, finite measure $\mu$,
ergodic $P : A \simeq^{\mathrm{m}} A$, and positive integrable measurable roof $r$, every
positive-measure measurable $E \subseteq \{x \mid f(x) > 0\}$ for zero-mean $f \in L^1$ contains a
positive-measure measurable $B \subseteq E$ of points returning within distance $< 1 / N$ at some
$t > N$ with $\sigma(t, x) = 0$. -/
theorem exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2
    {A : Type*} [PseudoMetricSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr_meas : Measurable r)
    (hr_pos : ∀ a, 0 < r a) (hr_int : Integrable r μ)
    {f : SpecialPhaseL2 r → ℝ} (hf_int : Integrable f (specialPhaseL2Measure μ r))
    (hf_mean : ∫ x, f x ∂(specialPhaseL2Measure μ r) = 0)
    {E : Set (SpecialPhaseL2 r)} (hE : MeasurableSet E) (hE_pos_f : ∀ x ∈ E, 0 < f x)
    (hE_meas_pos : specialPhaseL2Measure μ r E ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∃ B : Set (SpecialPhaseL2 r), MeasurableSet B ∧ B ⊆ E ∧ specialPhaseL2Measure μ r B ≠ 0 ∧
      ∀ x ∈ B, ∃ t : ℝ, (N : ℝ) < t ∧ dist x (specialFlowL2 P.toEquiv r t x) < 1 / (N : ℝ) ∧
        flowOrbitalIntegral (specialFlowL2 P.toEquiv r) f t x = 0 := by
  have : SecondCountableTopology (SpecialPhaseL2 r) := secondCountableTopology_specialPhaseL2 r
  have : OpensMeasurableSpace (SpecialPhaseL2 r) := opensMeasurableSpace_specialPhaseL2 r
  exact exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero
    (specialFlowL2_zero P.toEquiv r) (specialFlowL2_add P.toEquiv r)
    (measurable_specialFlowL2_uncurry P hr_meas)
    (measurePreserving_specialFlowL2 P hP.toMeasurePreserving hr_meas)
    (isErgodicSemiflow_specialFlowL2 P hP hr_meas hr_pos)
    (ae_exists_pos_continuousOn_specialFlowL2 P hP.toMeasurePreserving hr_meas hr_pos hr_int)
    hf_int hf_mean hE hE_pos_f hE_meas_pos hN

/-- **Planar Euclidean positive-measure local zero-integral return**: specialization of
`exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2` to planar
under-graph phase spaces over a base subset $S \subseteq \mathbb{R}$. -/
theorem exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2_real
    {S : Set ℝ} {μ : Measure ↥S} [IsFiniteMeasure μ] (P : ↥S ≃ᵐ ↥S) (hP : Ergodic P μ)
    {r : ↥S → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ a, 0 < r a) (hr_int : Integrable r μ)
    {f : SpecialPhaseL2 r → ℝ} (hf_int : Integrable f (specialPhaseL2Measure μ r))
    (hf_mean : ∫ x, f x ∂(specialPhaseL2Measure μ r) = 0)
    {E : Set (SpecialPhaseL2 r)} (hE : MeasurableSet E) (hE_pos_f : ∀ x ∈ E, 0 < f x)
    (hE_meas_pos : specialPhaseL2Measure μ r E ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∃ B : Set (SpecialPhaseL2 r), MeasurableSet B ∧ B ⊆ E ∧ specialPhaseL2Measure μ r B ≠ 0 ∧
      ∀ x ∈ B, ∃ t : ℝ, (N : ℝ) < t ∧ dist x (specialFlowL2 P.toEquiv r t x) < 1 / (N : ℝ) ∧
        flowOrbitalIntegral (specialFlowL2 P.toEquiv r) f t x = 0 :=
  exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2
    P hP hr_meas hr_pos hr_int hf_int hf_mean hE hE_pos_f hE_meas_pos hN

/-- **Topological zero-integral recurrence for special ergodic flows on `SpecialPhaseL2`**: over a
second-countable pseudometric base space $A$ with measurable open sets, finite measure $\mu$,
ergodic $P : A \simeq^{\mathrm{m}} A$, and positive integrable measurable roof $r : A \to
\mathbb{R}$, for any zero-mean $f \in L^1$, almost every $x$ with $f(x) \ne 0$ admits
$t_k \to +\infty$ with $\sigma(t_k, x) = 0$ and $\mathrm{specialFlowL2}\,P\,r\,t_k\,x \to x$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_specialFlowL2
    {A : Type*} [PseudoMetricSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr_meas : Measurable r)
    (hr_pos : ∀ a, 0 < r a) (hr_int : Integrable r μ)
    {f : SpecialPhaseL2 r → ℝ} (hf_int : Integrable f (specialPhaseL2Measure μ r))
    (hf_mean : ∫ x, f x ∂(specialPhaseL2Measure μ r) = 0) :
    ∀ᵐ x ∂(specialPhaseL2Measure μ r), f x ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (specialFlowL2 P.toEquiv r) f (tk k) x = 0) ∧
        Tendsto (fun k ↦ specialFlowL2 P.toEquiv r (tk k) x) atTop (𝓝 x) := by
  have : SecondCountableTopology (SpecialPhaseL2 r) := secondCountableTopology_specialPhaseL2 r
  have : OpensMeasurableSpace (SpecialPhaseL2 r) := opensMeasurableSpace_specialPhaseL2 r
  exact ae_exists_strictMono_tendsto_zero_integral_of_locallyContinuous
    (specialFlowL2_zero P.toEquiv r) (specialFlowL2_add P.toEquiv r)
    (measurable_specialFlowL2_uncurry P hr_meas)
    (measurePreserving_specialFlowL2 P hP.toMeasurePreserving hr_meas)
    (isErgodicSemiflow_specialFlowL2 P hP hr_meas hr_pos)
    (ae_exists_pos_continuousOn_specialFlowL2 P hP.toMeasurePreserving hr_meas hr_pos hr_int)
    hf_int hf_mean

/-- **Planar Euclidean topological zero-integral recurrence for special ergodic flows**: over a
base subset $S \subseteq \mathbb{R}$ equipped with the planar Euclidean metric on
`SpecialPhaseL2 r`, for any zero-mean $f \in L^1$, almost every $x$ with
$f(x) \ne 0$
admits $t_k \to +\infty$ with $\sigma(t_k, x) = 0$ and $\mathrm{specialFlowL2}\,P\,r\,t_k\,x \to x$.
-/
theorem ae_exists_strictMono_tendsto_zero_integral_specialFlowL2_realSubtype
    {S : Set ℝ} {μ : Measure ↥S} [IsFiniteMeasure μ] (P : ↥S ≃ᵐ ↥S) (hP : Ergodic P μ)
    {r : ↥S → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ a, 0 < r a) (hr_int : Integrable r μ)
    {f : SpecialPhaseL2 r → ℝ} (hf_int : Integrable f (specialPhaseL2Measure μ r))
    (hf_mean : ∫ x, f x ∂(specialPhaseL2Measure μ r) = 0) :
    ∀ᵐ x ∂(specialPhaseL2Measure μ r), f x ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (specialFlowL2 P.toEquiv r) f (tk k) x = 0) ∧
        Tendsto (fun k ↦ specialFlowL2 P.toEquiv r (tk k) x) atTop (𝓝 x) :=
  ae_exists_strictMono_tendsto_zero_integral_specialFlowL2
    P hP hr_meas hr_pos hr_int hf_int hf_mean

end SpecialFlowRecurrence

/-! ### 4. Ergodic Winding of a Torus `UnitAddTorus d` -/

section TorusWindingFlow

/-- The **linear winding flow** $(t, z) \mapsto z + (t \omega_i \bmod 1)_{i \in d}$ on the unit
additive torus `UnitAddTorus d` driven by frequency vector $\omega : d \to \mathbb{R}$. -/
noncomputable def torusWindingFlow {d : Type*} (ω : d → ℝ) : _root_.Flow ℝ (UnitAddTorus d) where
  toFun t z := z + fun i ↦ ((t * ω i : ℝ) : UnitAddCircle)
  cont' := continuous_snd.add <| continuous_pi fun _ ↦
    (QuotientAddGroup.continuous_mk : Continuous fun x : ℝ ↦ (x : UnitAddCircle)).comp
      (continuous_fst.mul continuous_const)
  map_add' t₁ t₂ z := by
    ext i; simp [show (t₁ + t₂) * ω i = t₂ * ω i + t₁ * ω i by ring, QuotientAddGroup.mk_add,
      add_assoc]
  map_zero' z := by ext i; simp

/-- Definitional expansion of `torusWindingFlow`. -/
lemma torusWindingFlow_def {d : Type*} (ω : d → ℝ) (t : ℝ) (z : UnitAddTorus d) :
    torusWindingFlow ω t z = z + fun i ↦ ((t * ω i : ℝ) : UnitAddCircle) := by rfl

/-- Coordinatewise evaluation of `torusWindingFlow`. -/
@[simp, grind =]
lemma torusWindingFlow_apply {d : Type*} (ω : d → ℝ) (t : ℝ) (z : UnitAddTorus d) (i : d) :
    torusWindingFlow ω t z i = z i + ((t * ω i : ℝ) : UnitAddCircle) := by rfl

/-- The linear winding flow `torusWindingFlow ω t` preserves Haar probability `volume` on
`UnitAddTorus d` for every $t \in \mathbb{R}$. -/
theorem measurePreserving_torusWindingFlow {d : Type*} [Fintype d] (ω : d → ℝ) (t : ℝ) :
    MeasurePreserving (torusWindingFlow ω t) volume volume :=
  volume_preserving_pi (α' := fun _ : d ↦ UnitAddCircle) (β' := fun _ : d ↦ UnitAddCircle)
    fun i ↦ measurePreserving_add_right volume ((t * ω i : ℝ) : UnitAddCircle)

private lemma mFourier_torusWindingFlow {d : Type*} [Fintype d] (ω : d → ℝ) (n : d → ℤ)
    (t : ℝ) (z : UnitAddTorus d) :
    UnitAddTorus.mFourier n (torusWindingFlow ω t z) =
      Complex.exp (2 * Real.pi * Complex.I * (t * ∑ i : d, (n i : ℝ) * ω i)) *
        UnitAddTorus.mFourier n z := by
  have hcoord : ∀ i : d, fourier (n i) (torusWindingFlow ω t z i) =
      Complex.exp (2 * Real.pi * Complex.I * ((t * (n i : ℝ) * ω i : ℝ) : ℂ)) *
        fourier (n i) (z i) := fun i ↦ by
    rw [torusWindingFlow_apply, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      ← fourier_apply, ← fourier_apply, fourier_coe_apply, mul_comm (fourier (n i) (z i))]
    congr 2; push_cast; ring
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, hcoord, Finset.prod_mul_distrib,
    ← Complex.exp_sum]
  congr 2; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma ae_eq_zero_of_forall_mFourierCoeff_eq_zero {d : Type*} [Fintype d]
    {h : UnitAddTorus d → ℂ} (hh_meas : Measurable h) {C : ℝ} (hh_bound : ∀ z, ‖h z‖ ≤ C)
    (hcoeff : ∀ n : d → ℤ, UnitAddTorus.mFourierCoeff h n = 0) :
    h =ᵐ[volume] 0 := by
  set μ₀ : Measure (UnitAddTorus d) := Measure.pi fun _ : d ↦ AddCircle.haarAddCircle
  have hvol : (volume : Measure (UnitAddTorus d)) = μ₀ :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hmem : MemLp h 2 μ₀ :=
    MemLp.of_bound hh_meas.aestronglyMeasurable C (Eventually.of_forall hh_bound)
  let h₂ : Lp ℂ 2 μ₀ := hmem.toLp h
  have hcoe : (h₂ : UnitAddTorus d → ℂ) =ᵐ[μ₀] h := hmem.coeFn_toLp
  have hcoeff₂ : ∀ n : d → ℤ, UnitAddTorus.mFourierCoeff h₂ n = 0 := fun n ↦
    (integral_congr_ae (hcoe.mono fun _ hz ↦ congrArg _ hz)).trans (hcoeff n)
  have hsum := UnitAddTorus.hasSum_sq_mFourierCoeff h₂
  simp only [hcoeff₂, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsum
  have hint_h : ∫ z, ‖h z‖ ^ 2 ∂μ₀ = 0 :=
    (integral_congr_ae (hcoe.mono fun _ hz ↦ congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hz)).symm.trans
      (hsum.unique hasSum_zero)
  have hint_int : Integrable (fun z ↦ ‖h z‖ ^ 2) μ₀ :=
    Integrable.of_bound (hh_meas.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hh_bound z) 2)
  rw [hvol]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_int).mp hint_h]
    with z hz using norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- **Fourier / Diophantine characterization of ergodicity of linear torus winding flows**: on the
unit additive torus `UnitAddTorus d` (`[Fintype d]`), `torusWindingFlow ω` is ergodic with respect
to Haar `volume` if and only if the frequencies $\omega : d \to \mathbb{R}$ are linearly
independent over $\mathbb{Q}$. -/
theorem isErgodicSemiflow_torusWindingFlow_iff_linearIndependent {d : Type*} [Fintype d]
    (ω : d → ℝ) :
    IsErgodicSemiflow (torusWindingFlow ω) volume ↔ LinearIndependent ℚ ω := by
  constructor
  · intro h_erg
    by_contra h_not_lin
    obtain ⟨g, hg_sum, i₀, hgi₀⟩ := Fintype.not_linearIndependent_iff.mp h_not_lin
    classical
    let n : d → ℤ := fun i ↦ (g i).num * (∏ j ∈ Finset.univ.erase i, (g j).den : ℕ)
    have hn_cast : ∀ i : d, (n i : ℝ) = ((∏ j : d, (g j).den : ℕ) : ℝ) * (g i : ℝ) := fun i ↦ by
      have hD_eq : (∏ j : d, (g j).den) = (g i).den * ∏ j ∈ Finset.univ.erase i, (g j).den :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ (g j).den) (Finset.mem_univ i)).symm
      have hq : (n i : ℚ) = ((∏ j : d, (g j).den : ℕ) : ℚ) * g i := by
        dsimp [n]; rw [hD_eq]; push_cast
        rw [← Rat.mul_den_eq_num (g i)]; ring
      exact_mod_cast hq
    have hsum_zero : ∑ i : d, (n i : ℝ) * ω i = 0 := by
      have hsum_g : ∑ i : d, (g i : ℝ) * ω i = 0 := by simpa [Rat.smul_def] using hg_sum
      have hmul : ∑ i : d, (n i : ℝ) * ω i =
          ((∏ j : d, (g j).den : ℕ) : ℝ) * ∑ i : d, (g i : ℝ) * ω i := by
        simp_rw [hn_cast]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, hsum_g, mul_zero]
    have hni₀_ne : n i₀ ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hgi₀)
      (Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ Rat.den_pos (g j)).ne')
    have hinv_mF : ∀ (t : ℝ) (z : UnitAddTorus d),
        UnitAddTorus.mFourier n (torusWindingFlow ω t z) = UnitAddTorus.mFourier n z :=
      fun t z ↦ by simp [mFourier_torusWindingFlow, hsum_zero]
    let U_pos : Set (UnitAddTorus d) := {z | 0 < (UnitAddTorus.mFourier n z).re}
    let U_neg : Set (UnitAddTorus d) := {z | (UnitAddTorus.mFourier n z).re < 0}
    have hU_pos_open : IsOpen U_pos :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (UnitAddTorus.mFourier n).continuous)
    have hU_neg_open : IsOpen U_neg :=
      isOpen_lt (Complex.continuous_re.comp (UnitAddTorus.mFourier n).continuous) continuous_const
    have h0_mem : (0 : UnitAddTorus d) ∈ U_pos := by
      change 0 < (∏ i : d, fourier (n i) 0).re; simp
    let z₀ : UnitAddTorus d :=
      Function.update 0 i₀ ((1 / (2 * (n i₀ : ℝ)) : ℝ) : UnitAddCircle)
    have hz₀_val : UnitAddTorus.mFourier n z₀ = -1 := by
      change (∏ i : d, fourier (n i) (z₀ i)) = -1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        Finset.prod_eq_one fun i hi ↦ by
          simp [z₀, Function.update_of_ne (Finset.ne_of_mem_erase hi)],
        mul_one]
      simp only [z₀, Function.update_self, fourier_coe_apply]
      have hni₀_c : ((n i₀ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hni₀_ne
      rw [show 2 * ↑Real.pi * Complex.I * ↑(n i₀) * ↑(1 / (2 * (n i₀ : ℝ))) / ↑(1 : ℝ) =
        ↑Real.pi * Complex.I by push_cast; field_simp [hni₀_c], Complex.exp_pi_mul_I]
    have hz₀_mem : z₀ ∈ U_neg := by
      change (UnitAddTorus.mFourier n z₀).re < 0; rw [hz₀_val]; norm_num
    have hU_pos_inv : ∀ t : ℝ, 0 ≤ t → torusWindingFlow ω t ⁻¹' U_pos = U_pos := fun t _ ↦ by
      ext z; simp [U_pos, hinv_mF t z]
    have hpos_ne : volume U_pos ≠ 0 := hU_pos_open.measure_ne_zero volume ⟨0, h0_mem⟩
    have hneg_ne : volume U_neg ≠ 0 := hU_neg_open.measure_ne_zero volume ⟨z₀, hz₀_mem⟩
    have hcompl_ne : volume U_posᶜ ≠ 0 := fun h0 ↦ hneg_ne (measure_mono_null
      (fun z (hz : (UnitAddTorus.mFourier n z).re < 0) ↦
        show ¬ 0 < (UnitAddTorus.mFourier n z).re from not_lt.mpr hz.le) h0)
    exact ((isErgodicSemiflow_iff.mp h_erg) hU_pos_open.measurableSet hU_pos_inv).elim
      hpos_ne hcompl_ne
  · intro h_lin
    rw [isErgodicSemiflow_iff]
    intro A hA_meas hA_inv
    have hA_inv_all : ∀ t : ℝ, torusWindingFlow ω t ⁻¹' A = A := fun t ↦ by
      rcases le_total 0 t with ht | ht
      · exact hA_inv t ht
      · ext z
        have hfb : torusWindingFlow ω (-t) (torusWindingFlow ω t z) = z := by
          rw [← (torusWindingFlow ω).map_add (-t) t z, neg_add_cancel,
            (torusWindingFlow ω).map_zero_apply]
        simpa [mem_preimage, hfb] using
          (Set.ext_iff.mp (hA_inv (-t) (neg_nonneg.mpr ht)) (torusWindingFlow ω t z)).symm
    let g : UnitAddTorus d → ℂ := A.indicator 1
    have hg_meas : Measurable g := measurable_const.indicator hA_meas
    let c : ℂ := ∫ z : UnitAddTorus d, g z
    let h : UnitAddTorus d → ℂ := fun z ↦ g z - c
    have hh_meas : Measurable h := hg_meas.sub measurable_const
    have hg_le1 : ∀ z, ‖g z‖ ≤ 1 := fun z ↦ by by_cases hz : z ∈ A <;> simp [g, hz]
    have hc_le1 : ‖c‖ ≤ 1 :=
      (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall hg_le1)).trans (by simp)
    have hh_bound : ∀ z, ‖h z‖ ≤ 2 := fun z ↦
      (norm_sub_le (g z) c).trans (by linarith [hg_le1 z])
    have hcoeff_zero : ∀ n : d → ℤ, UnitAddTorus.mFourierCoeff h n = 0 := fun n ↦ by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul, h]
        rw [integral_sub (Integrable.of_bound hg_meas.aestronglyMeasurable 1
          (Eventually.of_forall hg_le1)) (integrable_const c), integral_const, probReal_univ,
          one_smul, sub_self]
      · have hS_ne : ∑ i : d, ((-n) i : ℝ) * ω i ≠ 0 := fun hS0 ↦ hn0 <| funext fun i ↦
          neg_eq_zero.mp <| Int.cast_eq_zero.mp <|
            Fintype.linearIndependent_iff.mp h_lin (fun j ↦ ((-n j : ℤ) : ℚ))
              (by simpa [Rat.smul_def] using hS0) i
        set S : ℝ := ∑ i : d, ((-n) i : ℝ) * ω i
        set t : ℝ := 1 / (2 * S)
        have hmp_t := measurePreserving_torusWindingFlow ω t
        have hh_inv_t : ∀ z, h (torusWindingFlow ω t z) = h z := fun z ↦ by
          have hmem : torusWindingFlow ω t z ∈ A ↔ z ∈ A := Set.ext_iff.mp (hA_inv_all t) z
          by_cases hz : z ∈ A <;> simp [h, g, hz, hmem.mpr, mt hmem.mp]
        let F : UnitAddTorus d → ℂ := fun z ↦ UnitAddTorus.mFourier (-n) z • h z
        have hF_meas : Measurable F :=
          ((UnitAddTorus.mFourier (-n)).continuous.measurable).smul hh_meas
        have hshift_eq : ∫ z, F z = ∫ z, F (torusWindingFlow ω t z) := by
          symm; rw [← integral_map hmp_t.measurable.aemeasurable
            (hmp_t.map_eq ▸ hF_meas.aestronglyMeasurable), hmp_t.map_eq]
        have hexp_neg1 : Complex.exp (2 * Real.pi * Complex.I * (t * S)) = -1 := by
          have hts : t * S = 1 / 2 := by dsimp [t]; field_simp [hS_ne]
          have harg : 2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = ↑Real.pi * Complex.I := by
            push_cast; ring
          rw [← Complex.ofReal_mul t S, hts, harg, Complex.exp_pi_mul_I]
        have hF_neg : ∀ z, F (torusWindingFlow ω t z) = -F z := fun z ↦ by
          dsimp [F]
          rw [hh_inv_t z, mFourier_torusWindingFlow ω (-n) t z, hexp_neg1, neg_one_mul, neg_mul]
        simp_rw [hF_neg] at hshift_eq; rw [integral_neg] at hshift_eq
        have h2 : (2 : ℂ) • ∫ z, F z = 0 :=
          (two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.mpr hshift_eq)
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hh_ae := ae_eq_zero_of_forall_mFourierCoeff_eq_zero hh_meas hh_bound hcoeff_zero
    by_contra hboth; push Not at hboth; obtain ⟨hA_ne, hAc_ne⟩ := hboth
    obtain ⟨z₁, hz₁A, hz₁0 : g z₁ - c = 0⟩ :=
      (nonempty_iff_ne_empty (s := A ∩ {z | h z = 0})).mpr fun hemp ↦ hA_ne <|
        measure_mono_null (show A ⊆ {z | ¬ h z = 0} from fun z hz h0 ↦
          Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, h0⟩) (ae_iff.mp hh_ae)
    obtain ⟨z₂, hz₂Ac, hz₂0 : g z₂ - c = 0⟩ :=
      (nonempty_iff_ne_empty (s := Aᶜ ∩ {z | h z = 0})).mpr fun hemp ↦ hAc_ne <|
        measure_mono_null (show Aᶜ ⊆ {z | ¬ h z = 0} from fun z hz h0 ↦
          Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, h0⟩) (ae_iff.mp hh_ae)
    dsimp [g] at hz₁0 hz₂0
    rw [indicator_of_mem hz₁A, Pi.one_apply, sub_eq_zero] at hz₁0
    rw [indicator_of_notMem hz₂Ac, zero_sub, neg_eq_zero] at hz₂0
    exact one_ne_zero (hz₁0.trans hz₂0)

/-- **Topological zero-integral recurrence for ergodic linear torus winding flows**: on
`UnitAddTorus d` (`[Fintype d]`), if `torusWindingFlow ω` is ergodic with respect to Haar `volume`
and $f \in L^1(\mathrm{volume})$ satisfies $\int f\,\mathrm{d}\mathrm{volume} = 0$, then for
almost every $z$ with $f(z) \ne 0$ there exists $t_k \to +\infty$ with $\sigma(t_k, z) = 0$ and
$\mathrm{torusWindingFlow}\,\omega\,t_k\,z \to z$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow {d : Type*} [Fintype d]
    {ω : d → ℝ} (h_erg : IsErgodicSemiflow (torusWindingFlow ω) volume)
    {f : UnitAddTorus d → ℝ} (hf_int : Integrable f volume) (hf_mean : ∫ z, f z = 0) :
    ∀ᵐ z ∂volume, f z ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral (torusWindingFlow ω) f (tk k) z = 0) ∧
      Tendsto (fun k ↦ torusWindingFlow ω (tk k) z) atTop (𝓝 z) :=
  ae_exists_strictMono_tendsto_zero_integral_of_isOpenPosMeasure
    (torusWindingFlow ω) (measurePreserving_torusWindingFlow ω) h_erg hf_int hf_mean

/-- **Topological zero-integral recurrence for $\mathbb{Q}$-linearly independent torus windings**:
on `UnitAddTorus d` (`[Fintype d]`), if $\omega : d \to \mathbb{R}$ is $\mathbb{Q}$-linearly
independent and $f \in L^1(\mathrm{volume})$ has $\int f\,\mathrm{d}\mathrm{volume} = 0$, then for
almost every $z$ with $f(z) \ne 0$ there exists $t_k \to +\infty$ with $\sigma(t_k, z) = 0$ and
$\mathrm{torusWindingFlow}\,\omega\,t_k\,z \to z$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow_of_linearIndependent
    {d : Type*} [Fintype d] {ω : d → ℝ} (h_lin : LinearIndependent ℚ ω)
    {f : UnitAddTorus d → ℝ} (hf_int : Integrable f volume) (hf_mean : ∫ z, f z = 0) :
    ∀ᵐ z ∂volume, f z ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral (torusWindingFlow ω) f (tk k) z = 0) ∧
      Tendsto (fun k ↦ torusWindingFlow ω (tk k) z) atTop (𝓝 z) :=
  ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow
    ((isErgodicSemiflow_torusWindingFlow_iff_linearIndependent ω).mpr h_lin) hf_int hf_mean

end TorusWindingFlow

/-! ### 5. Measurable-Flow Set Return, Open-Positive Corollary & Special-Flow Set Return -/

section MeasurableSetReturn

private lemma volume_le_ofReal_inv_mul_image_of_lower_slope {Φ : ℝ → ℝ} {s : Set ℝ} {α : ℝ}
    (hα : 0 < α) (hslope : ∀ u ∈ s, ∀ v ∈ s, u < v → α * (v - u) ≤ Φ v - Φ u) :
    ENNReal.ofReal α * volume s ≤ volume (Φ '' s) := by
  classical
  have hinj : InjOn Φ s := fun u hu v hv huv ↦ by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · linarith [hslope u hu v hv hlt, mul_pos hα (sub_pos.mpr hlt)]
    · rfl
    · linarith [hslope v hv u hu hgt, mul_pos hα (sub_pos.mpr hgt)]
  let ψ : ℝ → ℝ := fun y ↦ if h : ∃ u ∈ s, Φ u = y then h.choose else 0
  have hψ_eq : ∀ {u : ℝ}, u ∈ s → ψ (Φ u) = u := fun {u} hu ↦
    have hex : ∃ w ∈ s, Φ w = Φ u := ⟨u, hu, rfl⟩
    (dite_eq_left hex).trans (hinj hex.choose_spec.1 hu hex.choose_spec.2)
  have himg : ψ '' (Φ '' s) = s := by
    ext u
    exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [hψ_eq hv],
      fun hu ↦ ⟨Φ u, mem_image_of_mem Φ hu, hψ_eq hu⟩⟩
  have hlip : LipschitzOnWith (Real.toNNReal α⁻¹) ψ (Φ '' s) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hψ_eq hu, hψ_eq hv, Real.coe_toNNReal _ (inv_nonneg.mpr hα.le), Real.dist_eq, Real.dist_eq]
    refine (le_inv_mul_iff₀ hα).mpr ?_
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have h1 := hslope u hu v hv hlt
      rwa [abs_sub_comm u v, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm (Φ u) (Φ v),
        abs_of_pos (lt_of_lt_of_le (mul_pos hα (sub_pos.mpr hlt)) h1)]
    · simp
    · have h1 := hslope v hv u hu hgt
      rwa [abs_of_pos (sub_pos.mpr hgt),
        abs_of_pos (lt_of_lt_of_le (mul_pos hα (sub_pos.mpr hgt)) h1)]
  have hH := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [himg, hausdorffMeasure_real, ENNReal.rpow_one,
    show (α⁻¹.toNNReal : ℝ≥0∞) = ENNReal.ofReal α⁻¹ from rfl] at hH
  calc ENNReal.ofReal α * volume s
      ≤ ENNReal.ofReal α * (ENNReal.ofReal α⁻¹ * volume (Φ '' s)) := by gcongr
    _ = (ENNReal.ofReal α * ENNReal.ofReal α⁻¹) * volume (Φ '' s) := (mul_assoc _ _ _).symm
    _ = volume (Φ '' s) := by
        rw [← ENNReal.ofReal_mul hα.le, mul_inv_cancel₀ hα.ne', ENNReal.ofReal_one, one_mul]

private lemma exists_generic_orbit_for_set_return {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) (hT_erg : IsErgodicSemiflow T μ)
    {f₀ : X → ℝ} (hf₀_int : Integrable f₀ μ) (hf₀_mean : ∫ x, f₀ x ∂μ = 0)
    {B' : Set X} (hB'_meas : MeasurableSet B') :
    ∃ x : X, LocallyIntegrable (fun s : ℝ ↦ f₀ (T s x)) volume ∧
      Tendsto (fun R : ℝ ↦ R⁻¹ * volume.real ({s : ℝ | T s x ∈ B'} ∩ Ico 0 R))
        atTop (𝓝 (μ.real B')) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ s ∈ Icc 0 R,
        |flowOrbitalIntegral T f₀ s x| ≤ ε * R) := by
  have hind_int : Integrable (B'.indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB'_meas
  have hae_B := hT_erg.ae_tendsto_flowBirkhoffAverage_integral h0
    (fun s t _ _ z ↦ hadd s t z) hT_meas (fun t _ ↦ hT_mp t) hind_int
  rw [integral_indicator_one hB'_meas] at hae_B
  have hae_f := hT_erg.ae_tendsto_flowBirkhoffAverage_integral h0
    (fun s t _ _ z ↦ hadd s t z) hT_meas (fun t _ ↦ hT_mp t) hf₀_int
  rw [hf₀_mean] at hae_f
  obtain ⟨x, hloc, hB_lim, hf_lim, hrem_lim⟩ :=
    ((ae_locallyIntegrable_orbit hT_meas hT_mp hf₀_int).and <| hae_B.and <| hae_f.and <|
      ae_tendsto_inv_mul_flowNormIntegral_one_iterate hT_meas (fun t _ ↦ hT_mp t) hf₀_int).exists
  refine ⟨x, hloc, ?_, fun ε hε ↦ ?_⟩
  · refine hB_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    dsimp only; rw [flowBirkhoffAverage_def, smul_eq_mul]; congr 1
    rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le hR.le]
    let Sx : Set ℝ := {s : ℝ | T s x ∈ B'}
    have hind_eq : (fun s : ℝ ↦ B'.indicator (1 : X → ℝ) (T s x)) = Sx.indicator (1 : ℝ → ℝ) := by
      ext s; by_cases hs : T s x ∈ B' <;> simp [Sx, hs]
    have hSx_meas : MeasurableSet Sx :=
      (hT_meas.comp (measurable_id.prodMk measurable_const)) hB'_meas
    rw [hind_eq, ← integral_indicator measurableSet_Ioc, indicator_indicator,
      integral_indicator_one (measurableSet_Ioc.inter hSx_meas), inter_comm]
    change (volume (Sx ∩ Ioc 0 R)).toReal = (volume (Sx ∩ Ico 0 R)).toReal
    refine congrArg ENNReal.toReal (le_antisymm ?_ ?_)
    · exact ((measure_mono (μ := volume)
        (show Sx ∩ Ioc 0 R ⊆ (Sx ∩ Ico 0 R) ∪ {R} from fun s ⟨hsx, h0s, hsR⟩ ↦
          (lt_or_eq_of_le hsR).elim (fun h ↦ Or.inl ⟨hsx, h0s.le, h⟩) Or.inr)).trans
        (measure_union_le _ _)).trans_eq (by rw [Real.volume_singleton, add_zero])
    · exact ((measure_mono (μ := volume)
        (show Sx ∩ Ico 0 R ⊆ (Sx ∩ Ioc 0 R) ∪ {0} from fun s ⟨hsx, h0s, hsR⟩ ↦
          (eq_or_lt_of_le h0s).elim (fun h ↦ Or.inr h.symm)
            (fun h ↦ Or.inl ⟨hsx, h, hsR.le⟩))).trans (measure_union_le _ _)).trans_eq
        (by rw [Real.volume_singleton, add_zero])
  · have hf_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * |flowOrbitalIntegral T f₀ (n : ℝ) x|)
        atTop (𝓝 0) := by
      have h1 := (hf_lim.comp tendsto_natCast_atTop_atTop).abs; rw [abs_zero] at h1
      refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      simp [flowBirkhoffAverage_def, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hf_nat.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hrem_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
    let N₀ : ℕ := max (max N₁ N₂) 1
    let g_rem : ℕ → ℝ := fun k ↦ ∫ u in (0 : ℝ)..1, ‖f₀ (T u ((T 1)^[k] x))‖
    let term : ℕ → ℝ := fun k ↦ |flowOrbitalIntegral T f₀ (k : ℝ) x| + g_rem k
    have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ add_nonneg (abs_nonneg _)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)
    let C₀ : ℝ := ∑ k ∈ Finset.range N₀, term k
    have hpt_n : ∀ n : ℕ, term n ≤ C₀ + (ε / 2) * (n : ℝ) := fun n ↦ by
      by_cases hn : n < N₀
      · have hle : term n ≤ C₀ :=
          Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_range.mpr hn)
        linarith [show 0 ≤ (ε / 2) * (n : ℝ) by positivity]
      · have hn_ge : N₀ ≤ n := not_lt.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn_ge)
        have hb1 := mul_lt_mul_of_pos_left
          (hN₁ n (((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn_ge)) hn_pos
        have hb2 := mul_lt_mul_of_pos_left
          (hN₂ n (((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn_ge)) hn_pos
        rw [mul_inv_cancel_left₀ hn_pos.ne', mul_comm] at hb1 hb2
        dsimp [term]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N₀) ↦ hterm_nn k]
    refine ⟨max 1 (2 * C₀ / ε), le_max_left _ _, fun R hR s hs ↦ ?_⟩
    have hloc_on : LocallyIntegrableOn (fun t ↦ f₀ (T t x)) (Ici 0) volume :=
      hloc.locallyIntegrableOn _
    have hdisc := flowOrbitalIntegral_eq_birkhoffSum_add_rem h0 (fun a b _ _ z ↦ hadd a b z)
      f₀ hs.1 x hloc_on
    have hbirk := flowOrbitalIntegral_nat_eq_birkhoffSum h0 (fun a b _ _ z ↦ hadd a b z) f₀ x
      (fun B hB ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hB).mpr
        (hloc.integrableOn_isCompact isCompact_Icc)) ⌊s⌋₊
    rw [← hbirk] at hdisc
    have habs_s : |flowOrbitalIntegral T f₀ s x| ≤ term ⌊s⌋₊ := by
      rw [hdisc]; refine (abs_add_le _ _).trans ?_; dsimp [term, g_rem]; gcongr
      exact Real.norm_eq_abs _ ▸ norm_rem_le_flowNormIntegral_one_iterate h0
        (fun a b _ _ z ↦ hadd a b z) hloc_on hs.1
    have hfl_le : (⌊s⌋₊ : ℝ) ≤ R := (Nat.floor_le hs.1).trans hs.2
    have hCR : C₀ ≤ (ε / 2) * R := by linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hR)]
    linarith [habs_s.trans (hpt_n ⌊s⌋₊),
      mul_le_mul_of_nonneg_left hfl_le (show 0 ≤ ε / 2 by positivity)]

private lemma biUnion_Ico_mul_eq {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ n : ℕ, (⋃ m ∈ Finset.range n, Ico ((m : ℝ) * δ₀) (((m + 1 : ℕ) : ℝ) * δ₀)) =
      Ico 0 ((n : ℝ) * δ₀)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.range_add_one, Finset.set_biUnion_insert, biUnion_Ico_mul_eq hδ₀ n, union_comm]
      exact Ico_union_Ico_eq_Ico (by positivity) (by push_cast; linarith)

private lemma exists_residue_sum_volume_Ico_ge {Sx : Set ℝ} (hSx_meas : MeasurableSet Sx)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) {M : ℕ} (hM_pos : 0 < M) (K : ℕ) :
    ∃ r < M,
      volume.real (Sx ∩ Ico 0 (((K * M : ℕ) : ℝ) * δ₀)) / (M : ℝ) ≤
        ∑ k ∈ Finset.range K,
          volume.real (Sx ∩ Ico (((k * M + r : ℕ) : ℝ) * δ₀) (((k * M + r + 1 : ℕ) : ℝ) * δ₀)) := by
  let J : ℕ → Set ℝ := fun m ↦ Ico ((m : ℝ) * δ₀) (((m + 1 : ℕ) : ℝ) * δ₀)
  have hJ_lt : ∀ {a b : ℕ}, a < b → Disjoint (J a) (J b) := fun {a b} hlt ↦
    disjoint_left.mpr fun _ hs₁ hs₂ ↦ by
      have hab1 : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hs₁.2, hs₂.1, mul_le_mul_of_nonneg_right hab1 hδ₀_pos.le]
  have hJ_disj : PairwiseDisjoint (univ : Set ℕ) J := fun i _ j _ hij ↦
    (lt_or_gt_of_ne hij).elim hJ_lt fun hgt ↦ (hJ_lt hgt).symm
  have htot : volume.real (Sx ∩ Ico 0 (((K * M : ℕ) : ℝ) * δ₀)) =
      ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range K, volume.real (Sx ∩ J (k * M + r)) := by
    have hunion : Sx ∩ Ico 0 (((K * M : ℕ) : ℝ) * δ₀) =
        ⋃ m ∈ Finset.range (K * M), (Sx ∩ J m) := by
      rw [← biUnion_Ico_mul_eq hδ₀_pos (K * M), inter_iUnion₂]
    have hfin : ∀ m : ℕ, volume (Sx ∩ J m) ≠ ⊤ := fun _ ↦
      ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono inter_subset_right)
    rw [hunion, measureReal_def, measure_biUnion_finset
      (fun i _ j _ hij ↦ (hJ_disj trivial trivial hij).mono inter_subset_right inter_subset_right)
      (fun m _ ↦ hSx_meas.inter measurableSet_Ico), ENNReal.toReal_sum (fun m _ ↦ hfin m)]
    simp_rw [← measureReal_def, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun m ↦ (m % M, m / M)) (fun rk ↦ rk.2 * M + rk.1) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.mod_lt m hM_pos,
        Nat.div_lt_of_lt_mul (by simpa [mul_comm] using Finset.mem_range.mp hm)⟩
    · intro rk hrk; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrk
      exact Finset.mem_range.mpr ((Nat.add_lt_add_left hrk.1 _).trans_le
        (by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M hrk.2))
    · intro m _; dsimp only; rw [mul_comm (m / M) M]; exact Nat.div_add_mod m M
    · intro ⟨r, k⟩ hrk; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrk
      ext <;> dsimp only
      · rw [mul_comm k M, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk.1]
      · rw [mul_comm k M, Nat.mul_add_div hM_pos, Nat.div_eq_zero_iff.mpr (Or.inr hrk.1), add_zero]
    · intro m _; dsimp only; congr 2; rw [mul_comm (m / M) M, Nat.div_add_mod]
  by_contra! hall_lt
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hM_pos.ne')
    fun r hr ↦ hall_lt r (Finset.mem_range.mp hr)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hM_pos).ne'] at hsum_lt
  linarith [htot]

private lemma exists_uniform_lower_slope_subset {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) {f₀ : X → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_int : Integrable f₀ μ) {B : Set X} (hB_meas : MeasurableSet B) (hB_pos : μ B ≠ 0)
    (hB_f : ∀ y ∈ B, 0 < f₀ y) :
    ∃ (B' : Set X) (α δ₀ : ℝ),
      MeasurableSet B' ∧ B' ⊆ B ∧ μ B' ≠ 0 ∧ 0 < α ∧ 0 < δ₀ ∧
      ∀ y ∈ B', ∀ u ∈ Ioo 0 δ₀, α * u ≤ flowOrbitalIntegral T f₀ u y := by
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp
    ((ae_locallyIntegrable_orbit hT_meas hT_mp hf₀_int).and
      (ae_hasDerivAt_flowOrbitalIntegral_zero h0 hadd hT_meas hT_mp hf₀_int)))
  let B₁ : Set X := B \ Z
  have hB₁_meas : MeasurableSet B₁ := hB_meas.diff hZ_meas
  have hB₁_pos : μ B₁ ≠ 0 := by rwa [measure_sdiff_null hZ_zero]
  have hB₁_reg : ∀ y ∈ B₁, LocallyIntegrable (fun s : ℝ ↦ f₀ (T s y)) volume ∧
      HasDerivAt (fun t : ℝ ↦ flowOrbitalIntegral T f₀ t y) (f₀ y) 0 :=
    fun y hy ↦ not_not.mp fun hnot ↦ hy.2 (hZ_sub hnot)
  let Bm : ℕ × ℕ → Set X := fun pq ↦
    {y ∈ B₁ | ∀ q : ℚ, (0 : ℝ) < (q : ℝ) → (q : ℝ) < 1 / ((pq.2 : ℝ) + 1) →
      (1 / ((pq.1 : ℝ) + 1)) * (q : ℝ) ≤ flowOrbitalIntegral T f₀ (q : ℝ) y}
  have hBm_meas : ∀ pq : ℕ × ℕ, MeasurableSet (Bm pq) := fun pq ↦ by
    rw [(show Bm pq = B₁ ∩ ⋂ (q : ℚ) (_ : (0 : ℝ) < q) (_ : (q : ℝ) < 1 / ((pq.2 : ℝ) + 1)),
        {y : X | (1 / ((pq.1 : ℝ) + 1)) * (q : ℝ) ≤ flowOrbitalIntegral T f₀ (q : ℝ) y} by
      ext y; simp [Bm])]
    exact hB₁_meas.inter (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const
        (measurable_flowOrbitalIntegral hT_meas hf₀_meas q))
  have hB₁_cov : B₁ ⊆ ⋃ pq : ℕ × ℕ, Bm pq := fun y hy ↦ by
    have hfy : 0 < f₀ y := hB_f y hy.1
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hfy)
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * flowOrbitalIntegral T f₀ t y) (𝓝[≠] 0) (𝓝 (f₀ y)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul] using (hB₁_reg y hy).2
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      (tendsto_order.mp hslope).1 (f₀ y / 2) (half_lt_self hfy)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ₁_pos
    refine mem_iUnion.mpr ⟨(m, k), hy, fun q hq0 hq_lt ↦ ?_⟩
    have hq_dist : dist (q : ℝ) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hq_lt.trans hk
    have h2 := mul_lt_mul_of_pos_right (hm.trans (hδ₁ hq_dist hq0.ne')) hq0
    rw [(show (q : ℝ)⁻¹ * flowOrbitalIntegral T f₀ (q : ℝ) y * (q : ℝ) =
        flowOrbitalIntegral T f₀ (q : ℝ) y by field_simp [hq0.ne'])] at h2
    exact h2.le
  obtain ⟨⟨m₀, k₀⟩, hB'_pos⟩ : ∃ pq : ℕ × ℕ, μ (Bm pq) ≠ 0 := by
    by_contra! hall0; exact hB₁_pos (measure_mono_null hB₁_cov (measure_iUnion_null hall0))
  refine ⟨Bm (m₀, k₀), 1 / ((m₀ : ℝ) + 1), 1 / ((k₀ : ℝ) + 1), hBm_meas (m₀, k₀),
    fun y hy ↦ hy.1.1, hB'_pos, by positivity, by positivity, fun y hy u hu ↦ ?_⟩
  by_contra! hlt
  have hcont : Continuous (fun v : ℝ ↦ flowOrbitalIntegral T f₀ v y -
      (1 / ((m₀ : ℝ) + 1)) * v) :=
    (continuous_flowOrbitalIntegral_of_locallyIntegrable (hB₁_reg y hy.1).1).sub
      (continuous_const.mul continuous_id)
  have hopen : IsOpen ({v : ℝ | flowOrbitalIntegral T f₀ v y - (1 / ((m₀ : ℝ) + 1)) * v < 0} ∩
      Ioo 0 (1 / ((k₀ : ℝ) + 1))) :=
    (isOpen_lt hcont (continuous_const (y := (0 : ℝ)))).inter isOpen_Ioo
  obtain ⟨q, hq_neg, hq_in⟩ := Rat.denseRange_cast.mem_nhds
    (hopen.mem_nhds ⟨sub_neg.mpr hlt, hu⟩)
  exact (not_lt_of_ge (hy.2 q hq_in.1 hq_in.2)) (sub_neg.mp hq_neg)

private lemma ae_forall_exists_gt_mem_and_flowOrbitalIntegral_eq_zero_of_pos
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ) {f₀ : X → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_int : Integrable f₀ μ) (hf₀_mean : ∫ x, f₀ x ∂μ = 0)
    {E : Set X} (hE : MeasurableSet E) (N : ℕ) :
    ∀ᵐ x ∂μ, x ∈ E → 0 < f₀ x →
      ∃ t : ℝ, (N : ℝ) < t ∧ T t x ∈ E ∧ flowOrbitalIntegral T f₀ t x = 0 := by
  let G : Set (X × ℝ) := {p : X × ℝ | p.1 ∈ E ∧ (N : ℝ) < p.2 ∧ T p.2 p.1 ∈ E ∧
      flowOrbitalIntegral T f₀ p.2 p.1 = 0}
  have hG_meas : MeasurableSet G := (measurable_fst hE).inter <|
    (measurableSet_lt measurable_const measurable_snd).inter <|
      ((hT_meas.comp measurable_swap) hE).inter <|
        ((measurable_flowOrbitalIntegral_uncurry hT_meas hf₀_meas).comp measurable_swap)
          (measurableSet_singleton 0)
  let Bad : Set X := (E ∩ {x : X | 0 < f₀ x}) \ (Prod.fst '' G)
  have hBad_nm : NullMeasurableSet Bad μ :=
    (hE.inter (measurableSet_lt measurable_const hf₀_meas)).nullMeasurableSet.diff
      (hG_meas.nullMeasurableSet_fst_image μ)
  suffices hBad_zero : μ Bad = 0 by
    filter_upwards [compl_mem_ae_iff.mpr hBad_zero] with x hx hxE hfx
    obtain ⟨⟨_, t⟩, htG, rfl⟩ : x ∈ Prod.fst '' G := by by_contra hnot; exact hx ⟨⟨hxE, hfx⟩, hnot⟩
    exact ⟨t, htG.2.1, htG.2.2.1, htG.2.2.2⟩
  by_contra hBad_pos
  obtain ⟨B, hB_sub, hB_meas, hB_ae⟩ := hBad_nm.exists_measurable_subset_ae_eq
  obtain ⟨B', α, δ₀, hB'_meas, hB'B, hB'_pos, hα_pos, hδ₀_pos, hB'_slope⟩ :=
    exists_uniform_lower_slope_subset h0 hadd hT_meas hT_mp hf₀_meas hf₀_int hB_meas
      (by rwa [measure_congr hB_ae]) (fun y hy ↦ (hB_sub hy).1.2)
  have hB'_no_zero : ∀ y ∈ B', ∀ t : ℝ, (N : ℝ) < t → T t y ∈ B' →
      flowOrbitalIntegral T f₀ t y ≠ 0 := fun y hy t ht hty hzero ↦
    (hB_sub (hB'B hy)).2 ⟨(y, t), ⟨(hB_sub (hB'B hy)).1.1, ht, (hB_sub (hB'B hty)).1.1, hzero⟩, rfl⟩
  set p : ℝ := μ.real B'
  have hp_pos : 0 < p := ENNReal.toReal_pos hB'_pos (measure_ne_top μ B')
  obtain ⟨x, hloc_x, hdens_x, hsub_x⟩ :=
    exists_generic_orbit_for_set_return h0 hadd hT_meas hT_mp hT_erg hf₀_int hf₀_mean hB'_meas
  let Sx : Set ℝ := {s : ℝ | T s x ∈ B'}
  have hSx_meas : MeasurableSet Sx :=
    (hT_meas.comp (measurable_id.prodMk measurable_const)) hB'_meas
  let Φ : ℝ → ℝ := fun s ↦ flowOrbitalIntegral T f₀ s x
  have hΦ_cont : Continuous Φ := continuous_flowOrbitalIntegral_of_locallyIntegrable hloc_x
  let M : ℕ := ⌈((N : ℝ) + 1) / δ₀⌉₊ + 2
  have hM_pos : 0 < M := by omega
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hgap_gt_N : (N : ℝ) < ((M - 1 : ℕ) : ℝ) * δ₀ := by
    have hM1 : ((M - 1 : ℕ) : ℝ) = (⌈((N : ℝ) + 1) / δ₀⌉₊ : ℝ) + 1 := by
      rw [show M - 1 = ⌈((N : ℝ) + 1) / δ₀⌉₊ + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (((N : ℝ) + 1) / δ₀)) hδ₀_pos.le
    rw [div_mul_cancel₀ _ hδ₀_pos.ne'] at hmul; rw [hM1]; nlinarith
  set ε : ℝ := α * p / (8 * (M : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hdens_x.eventually (lt_mem_nhds (half_lt_self hp_pos)))
  obtain ⟨R₀, hR₀_ge1, hR₀⟩ := hsub_x ε hε_pos
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (max R₁ R₀ / ((M : ℝ) * δ₀))
  set R : ℝ := ((K * M : ℕ) : ℝ) * δ₀
  have hR_gt_max : max R₁ R₀ < R := by
    rw [show R = (K : ℝ) * ((M : ℝ) * δ₀) by dsimp [R]; push_cast; ring]
    exact (div_lt_iff₀ (by positivity)).mp hK_gt
  have hR_ge_R₀ : R₀ ≤ R := (le_max_right _ _).trans hR_gt_max.le
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hR_ge_R₀)
  have hdens_R : (p / 2) * R ≤ volume.real (Sx ∩ Ico 0 R) := by
    have hm := mul_lt_mul_of_pos_left (hR₁ R ((le_max_left _ _).trans hR_gt_max.le)) hR_pos
    rw [mul_inv_cancel_left₀ hR_pos.ne', mul_comm R (p / 2)] at hm; exact hm.le
  let J : ℕ → Set ℝ := fun m ↦ Ico ((m : ℝ) * δ₀) (((m + 1 : ℕ) : ℝ) * δ₀)
  obtain ⟨r, hr_lt, hr_ge⟩ := exists_residue_sum_volume_Ico_ge hSx_meas hδ₀_pos hM_pos K
  let s_piece : ℕ → Set ℝ := fun k ↦ Sx ∩ J (k * M + r)
  have hs_sub_R : ∀ k ∈ Finset.range K, s_piece k ⊆ Icc 0 R := fun k hk u hu ↦ by
    have hkm_le : k * M + r + 1 ≤ K * M :=
      (show k * M + r + 1 ≤ (k + 1) * M by rw [Nat.add_one_mul]; omega).trans
        (Nat.mul_le_mul_right M (Finset.mem_range.mp hk))
    exact ⟨le_trans (by positivity) hu.2.1,
      hu.2.2.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm_le) hδ₀_pos.le)⟩
  have himg_sub : ∀ k ∈ Finset.range K, Φ '' s_piece k ⊆ Icc (-(ε * R)) (ε * R) := by
    rintro k hk _ ⟨u, hu, rfl⟩; exact abs_le.mp (hR₀ R hR_ge_R₀ u (hs_sub_R k hk hu))
  have himg_nm : ∀ k : ℕ, NullMeasurableSet (Φ '' s_piece k) volume := fun k ↦ by
    let Hk : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ s_piece k ∧ Φ q.2 = q.1}
    have hHk_meas : MeasurableSet Hk :=
      ((hSx_meas.inter measurableSet_Ico).preimage measurable_snd).inter
        (measurableSet_eq_fun (hΦ_cont.measurable.comp measurable_snd) measurable_fst)
    exact (show Φ '' s_piece k = Prod.fst '' Hk by ext y; simp [Hk, eq_comm]) ▸
      hHk_meas.nullMeasurableSet_fst_image volume
  have himg_lt : ∀ {j k : ℕ}, j < k → Disjoint (Φ '' s_piece j) (Φ '' s_piece k) :=
    fun {j k} hlt ↦ disjoint_left.mpr fun _ ⟨u, hu, hu_eq⟩ ⟨v, hv, hv_eq⟩ ↦ by
      have hgap_nat : M - 1 + (j * M + r + 1) ≤ k * M + r :=
        (show M - 1 + (j * M + r + 1) = (j + 1) * M + r by rw [Nat.add_one_mul]; omega).trans_le
          (Nat.add_le_add_right (Nat.mul_le_mul_right M hlt) r)
      have h1 : (((M - 1 : ℕ) : ℝ) + ((j * M + r + 1 : ℕ) : ℝ)) * δ₀ ≤
          ((k * M + r : ℕ) : ℝ) * δ₀ := by
        rw [← Nat.cast_add]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgap_nat) hδ₀_pos.le
      rw [add_mul] at h1
      have ht_gt_N : (N : ℝ) < v - u := hgap_gt_N.trans (by linarith [hu.2.2, hv.2.1])
      have hTvu_B' : T (v - u) (T u x) ∈ B' := by
        rw [← hadd u (v - u) x, add_sub_cancel]; exact hv.1
      have horb_zero : flowOrbitalIntegral T f₀ (v - u) (T u x) = 0 := by
        have hadd_orb := flowOrbitalIntegral_add_all hadd f₀ hloc_x u (v - u)
        rw [add_sub_cancel] at hadd_orb; dsimp [Φ] at hu_eq hv_eq; linarith
      exact hB'_no_zero (T u x) hu.1 (v - u) ht_gt_N hTvu_B' horb_zero
  have himg_disj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k ↦ Φ '' s_piece k) :=
    fun j _ k _ hjk ↦ (lt_or_gt_of_ne hjk).elim himg_lt fun hgt ↦ (himg_lt hgt).symm
  have hpiece_le : ∀ k ∈ Finset.range K,
      α * volume.real (s_piece k) ≤ volume.real (Φ '' s_piece k) := fun k hk ↦ by
    have hslope_k : ∀ u ∈ s_piece k, ∀ v ∈ s_piece k, u < v → α * (v - u) ≤ Φ v - Φ u :=
      fun u hu v hv huv ↦ by
        have htop : (((k * M + r + 1 : ℕ) : ℝ) * δ₀) - (((k * M + r : ℕ) : ℝ) * δ₀) = δ₀ := by
          push_cast; ring
        have hadd_orb := flowOrbitalIntegral_add_all hadd f₀ hloc_x u (v - u)
        rw [add_sub_cancel] at hadd_orb; dsimp [Φ]
        linarith [hB'_slope (T u x) hu.1 (v - u) ⟨sub_pos.mpr huv, by linarith [hu.2.1, hv.2.2]⟩]
    have htr := ENNReal.toReal_mono
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (himg_sub k hk)))
      (volume_le_ofReal_inv_mul_image_of_lower_slope hα_pos hslope_k)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le, ← measureReal_def,
      ← measureReal_def] at htr
  have hsum_upper : ∑ k ∈ Finset.range K, volume.real (Φ '' s_piece k) ≤ 2 * ε * R := by
    have hfin_k : ∀ k ∈ Finset.range K, volume (Φ '' s_piece k) ≠ ⊤ := fun k hk ↦
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (himg_sub k hk))
    have h_enn : ∑ k ∈ Finset.range K, volume (Φ '' s_piece k) ≤
        volume (Icc (-(ε * R)) (ε * R)) := by
      rw [← measure_biUnion_finset₀ himg_disj.aedisjoint (fun k _ ↦ himg_nm k)]
      exact measure_mono (iUnion₂_subset himg_sub)
    have hdiff_nn : 0 ≤ ε * R - -(ε * R) := by linarith [mul_pos hε_pos hR_pos]
    exact ((ENNReal.toReal_sum hfin_k).symm.trans_le
      (ENNReal.toReal_mono measure_Icc_lt_top.ne h_enn)).trans_eq
      (by rw [Real.volume_Icc, ENNReal.toReal_ofReal hdiff_nn]; ring)
  have hsum_lower : (α * p / (2 * (M : ℝ))) * R ≤
      ∑ k ∈ Finset.range K, volume.real (Φ '' s_piece k) := by
    calc (α * p / (2 * (M : ℝ))) * R
        = α * (((p / 2) * R) / (M : ℝ)) := by ring
      _ ≤ α * ∑ k ∈ Finset.range K, volume.real (s_piece k) := mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right hdens_R hM_real_pos.le).trans hr_ge) hα_pos.le
      _ ≤ ∑ k ∈ Finset.range K, volume.real (Φ '' s_piece k) :=
          (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hpiece_le)
  set q_pos : ℝ := (α * p / (M : ℝ)) * R
  have hq_pos : 0 < q_pos := by positivity
  linarith [hsum_lower.trans hsum_upper,
    show (α * p / (2 * (M : ℝ))) * R = q_pos / 2 by dsimp [q_pos]; ring,
    show 2 * ε * R = q_pos / 4 by dsimp [ε, q_pos]; ring]

/-- **General ergodic-flow zero-integral set return**: on a finite measure space $(X, \mu)$ with a
jointly measurable $\mu$-preserving ergodic flow $T$, zero-mean $f \in L^1(\mu)$, and measurable
$E \subseteq X$, $\mu$-almost every $x \in E$ with $f(x) \ne 0$ admits $t_k \to +\infty$ such that
$\int_0^{t_k} f(T_s x)\,\mathrm{d}s = 0$ and $T_{t_k} x \in E$ for all $k \in \mathbb{N}$. -/
theorem ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ) {f : X → ℝ} (hf_int : Integrable f μ)
    (hf_mean : ∫ x, f x ∂μ = 0) {E : Set X} (hE : MeasurableSet E) :
    ∀ᵐ x ∂μ, x ∈ E → f x ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral T f (tk k) x = 0) ∧ ∀ k, T (tk k) x ∈ E := by
  rcases eq_zero_or_neZero μ with rfl | hμ_ne
  · simp
  · have hμu_ne0 : μ univ ≠ 0 := NeZero.ne (μ univ)
    have hμu_netop : μ univ ≠ ⊤ := measure_ne_top μ univ
    let c : ℝ≥0∞ := (μ univ)⁻¹
    have hc_ne0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hμu_netop
    have hc_netop : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hμu_ne0
    let μ' : Measure X := c • μ
    have : IsProbabilityMeasure μ' :=
      ⟨by simp [μ', c, ENNReal.inv_mul_cancel hμu_ne0 hμu_netop]⟩
    have hT_mp' : ∀ t : ℝ, MeasurePreserving (T t) μ' μ' := fun t ↦ (hT_mp t).smul_measure c
    have hT_erg' : IsErgodicSemiflow T μ' := isErgodicSemiflow_iff.mpr fun A hA hinv ↦
      ((isErgodicSemiflow_iff.mp hT_erg) hA hinv).imp (by simp [μ', ·]) (by simp [μ', ·])
    let f₀ : X → ℝ := hf_int.aestronglyMeasurable.mk f
    have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hf₀_eq : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
    have hf₀_int' : Integrable f₀ μ' := (hf_int.congr hf₀_eq).smul_measure hc_netop
    have hf₀_mean' : ∫ x, f₀ x ∂μ' = 0 := by
      rw [integral_smul_measure, (integral_congr_ae hf₀_eq.symm).trans hf_mean, smul_zero]
    have hneg_mean' : ∫ x, (-f₀) x ∂μ' = 0 := by simp [integral_neg, hf₀_mean']
    have hall_pos' : ∀ᵐ x ∂μ', ∀ N : ℕ, x ∈ E → 0 < f₀ x →
        ∃ t : ℝ, (N : ℝ) < t ∧ T t x ∈ E ∧ flowOrbitalIntegral T f₀ t x = 0 :=
      ae_all_iff.mpr fun N ↦ ae_forall_exists_gt_mem_and_flowOrbitalIntegral_eq_zero_of_pos
        h0 hadd hT_meas hT_mp' hT_erg' hf₀_meas hf₀_int' hf₀_mean' hE N
    have hall_neg' : ∀ᵐ x ∂μ', ∀ N : ℕ, x ∈ E → 0 < (-f₀) x →
        ∃ t : ℝ, (N : ℝ) < t ∧ T t x ∈ E ∧ flowOrbitalIntegral T (-f₀) t x = 0 :=
      ae_all_iff.mpr fun N ↦ ae_forall_exists_gt_mem_and_flowOrbitalIntegral_eq_zero_of_pos
        h0 hadd hT_meas hT_mp' hT_erg' hf₀_meas.neg hf₀_int'.neg hneg_mean' hE N
    rw [Measure.ae_ennreal_smul_measure_eq hc_ne0 μ] at hall_pos' hall_neg'
    filter_upwards [hf₀_eq, ae_flowOrbitalIntegral_congr hT_meas hT_mp hf₀_eq,
      hall_pos', hall_neg'] with x hfx hflow hx_pos hx_neg hxE hfx_ne
    rw [hfx] at hfx_ne
    have hx_all : ∀ N : ℕ, 1 ≤ N → ∃ t : ℝ, (N : ℝ) < t ∧ T t x ∈ E ∧
        flowOrbitalIntegral T f t x = 0 := fun N _ ↦ by
      rcases lt_or_gt_of_ne hfx_ne with hlt | hgt
      · obtain ⟨t, htN, htE, hzero⟩ := hx_neg N hxE (neg_pos.mpr hlt)
        exact ⟨t, htN, htE,
          (hflow t).trans (neg_eq_zero.mp (flowOrbitalIntegral_neg_apply T f₀ t x ▸ hzero))⟩
      · obtain ⟨t, htN, htE, hzero⟩ := hx_pos N hxE hgt
        exact ⟨t, htN, htE, (hflow t).trans hzero⟩
    obtain ⟨tk, htk_mono, htk_top, htk_zero, hE0, hEsucc⟩ :=
      extract_strictMono_atTop_of_forall_gt hx_all
    exact ⟨tk, htk_mono, htk_top, htk_zero, fun | 0 => hE0 | k + 1 => (hEsucc k).choose_spec.2⟩

/-- Restricted-measure formulation of
`ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero`: for any measurable
$E \subseteq X$, $\mu|_E$-almost every $x$ with $f(x) \ne 0$ admits $t_k \to +\infty$ with
$\sigma(t_k, x) = 0$ and $T_{t_k} x \in E$. -/
theorem ae_restrict_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ) {f : X → ℝ} (hf_int : Integrable f μ)
    (hf_mean : ∫ x, f x ∂μ = 0) {E : Set X} (hE : MeasurableSet E) :
    ∀ᵐ x ∂(μ.restrict E), f x ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral T f (tk k) x = 0) ∧ ∀ k, T (tk k) x ∈ E :=
  (ae_restrict_iff' hE).mpr <| ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero
    h0 hadd hT_meas hT_mp hT_erg hf_int hf_mean hE

/-- **Measurable open-positive metric zero-integral recurrence**: on a pseudometric space $X$ with
measurable open sets carrying a finite measure $\mu$ that gives positive measure to nonempty open
sets, for any jointly measurable $\mu$-preserving ergodic flow $T$ and zero-mean $f \in L^1(\mu)$,
$\mu$-almost every $x$ with $f(x) \ne 0$ admits $t_k \to +\infty$ with $\sigma(t_k, x) = 0$ and
$T_{t_k} x \to x$. -/
theorem ae_exists_strictMono_tendsto_zero_integral_of_measurable_isOpenPosMeasure
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ) {f : X → ℝ} (hf_int : Integrable f μ)
    (hf_mean : ∫ x, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, f x ≠ 0 → ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      (∀ k, flowOrbitalIntegral T f (tk k) x = 0) ∧
      Tendsto (fun k ↦ T (tk k) x) atTop (𝓝 x) := by
  have : SecondCountableTopology X :=
    secondCountableTopology_of_isOpenPosMeasure_sigmaFinite (μ := μ)
  have hae : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis X, x ∈ U → f x ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral T f (tk k) x = 0) ∧ ∀ k, T (tk k) x ∈ U :=
    (ae_ball_iff (countable_countableBasis X)).mpr fun U hU ↦
      ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero h0 hadd hT_meas hT_mp hT_erg
        hf_int hf_mean (isOpen_of_mem_countableBasis hU).measurableSet
  filter_upwards [hae] with x hx hfx
  refine extract_strictMono_atTop_tendsto_of_forall_gt_dist_lt T f x fun N hN ↦ ?_
  obtain ⟨U, hUB, hxU, hU_sub⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
    (Metric.ball_mem_nhds x (one_div_pos.mpr (Nat.cast_pos.mpr hN)))
  obtain ⟨tk, -, htk_top, htk_zero, htk_mem⟩ := hx U hUB hxU hfx
  obtain ⟨j, hj⟩ := eventually_atTop.mp (htk_top.eventually (eventually_gt_atTop (N : ℝ)))
  exact ⟨tk j, hj j le_rfl, dist_comm x _ ▸ Metric.mem_ball.mp (hU_sub (htk_mem j)), htk_zero j⟩

end MeasurableSetReturn


section SpecialFlowSetReturn

/-- **Zero-integral set return for special ergodic flows on `specialPhaseSpace`**: for an ergodic
automorphism $P : A \simeq^{\mathrm{m}} A$ of a finite measure space $(A, \mu)$, positive
integrable measurable roof $r : A \to \mathbb{R}$, zero-mean $f \in L^1(\mu^r)$, and measurable
$E \subseteq A \times \mathbb{R}$, almost every $x \in E$ with $f(x) \ne 0$ admits $t_k \to +\infty$
with $\sigma(t_k, x) = 0$ and $\mathrm{specialFlow}\,P\,r\,t_k\,x \in E$. -/
theorem ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlow
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr_meas : Measurable r)
    (hr_pos : ∀ a, 0 < r a) (hr_int : Integrable r μ)
    {f : A × ℝ → ℝ} (hf_int : Integrable f (suspensionMeasure μ r))
    (hf_mean : ∫ x, f x ∂(suspensionMeasure μ r) = 0)
    {E : Set (A × ℝ)} (hE : MeasurableSet E) :
    ∀ᵐ x ∂(suspensionMeasure μ r), x ∈ E → f x ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (specialFlow P.toEquiv r) f (tk k) x = 0) ∧
        ∀ k, specialFlow P.toEquiv r (tk k) x ∈ E := by
  have : IsFiniteMeasure (suspensionMeasure μ r) := by
    by_cases h_pos : 0 < ∫ a, r a ∂μ
    · have : IsProbabilityMeasure (suspensionMeasure μ r) :=
        isProbabilityMeasure_suspensionMeasure μ hr_meas hr_int h_pos fun a ↦ (hr_pos a).le
      infer_instance
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos)]; infer_instance
  exact ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero
    (specialFlow_zero P.toEquiv r) (specialFlow_add P.toEquiv r)
    (measurable_specialFlow_uncurry P hr_meas)
    (measurePreserving_specialFlow_suspensionMeasure P hP.toMeasurePreserving hr_meas)
    (isErgodicSemiflow_specialFlow_suspensionMeasure P hP hr_meas hr_pos) hf_int hf_mean hE

/-- **Zero-integral set return for special ergodic flows on `SpecialPhaseL2`**: for an ergodic
automorphism $P : A \simeq^{\mathrm{m}} A$ of a finite measure space $(A, \mu)$, positive
measurable roof $r : A \to \mathbb{R}$, zero-mean $f \in L^1$ on
`SpecialPhaseL2 r`, and
measurable $E \subseteq \mathrm{SpecialPhaseL2}\,r$, almost every $x \in E$ with $f(x) \ne 0$
admits $t_k \to +\infty$ with $\sigma(t_k, x) = 0$ and $\mathrm{specialFlowL2}\,P\,r\,t_k\,x \in E$.
-/
theorem ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlowL2
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr_meas : Measurable r)
    (hr_pos : ∀ a, 0 < r a)
    {f : SpecialPhaseL2 r → ℝ} (hf_int : Integrable f (specialPhaseL2Measure μ r))
    (hf_mean : ∫ x, f x ∂(specialPhaseL2Measure μ r) = 0)
    {E : Set (SpecialPhaseL2 r)} (hE : MeasurableSet E) :
    ∀ᵐ x ∂(specialPhaseL2Measure μ r), x ∈ E → f x ≠ 0 →
      ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
        (∀ k, flowOrbitalIntegral (specialFlowL2 P.toEquiv r) f (tk k) x = 0) ∧
        ∀ k, specialFlowL2 P.toEquiv r (tk k) x ∈ E :=
  ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero
    (specialFlowL2_zero P.toEquiv r) (specialFlowL2_add P.toEquiv r)
    (measurable_specialFlowL2_uncurry P hr_meas)
    (measurePreserving_specialFlowL2 P hP.toMeasurePreserving hr_meas)
    (isErgodicSemiflow_specialFlowL2 P hP hr_meas hr_pos) hf_int hf_mean hE

end SpecialFlowSetReturn

/-! ### 6. Hypothesis Sharpness & Concrete Torus Winding Witnesses -/

section Witnesses

/-- **Sharpness of the zero-mean hypothesis**: for the constant observable $f \equiv 1$ along any
map family $T : \mathbb{R} \to X \to X$ and any point $x \in X$, no sequence $t_k \to +\infty$ can
have vanishing orbital integrals $\int_0^{t_k} 1\,\mathrm{d}s = 0$. -/
theorem not_exists_tendsto_atTop_flowOrbitalIntegral_const_one_eq_zero {X : Type*}
    (T : ℝ → X → X) (x : X) :
    ¬ ∃ tk : ℕ → ℝ, Tendsto tk atTop atTop ∧
        ∀ k, flowOrbitalIntegral T (fun _ ↦ (1 : ℝ)) (tk k) x = 0 := by
  rintro ⟨tk, htk_top, htk_zero⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htk_top.eventually (eventually_gt_atTop (1 : ℝ)))
  linarith [hk k le_rfl, show tk k = 0 by simpa [flowOrbitalIntegral_def] using htk_zero k]

/-- Positive witness: on the one-dimensional unit torus `UnitAddTorus (Fin 1)`, the unit-frequency
winding flow `torusWindingFlow (fun _ ↦ 1)` is ergodic with respect to Haar `volume`. -/
theorem isErgodicSemiflow_torusWindingFlow_fin_one :
    IsErgodicSemiflow (torusWindingFlow (fun _ : Fin 1 ↦ (1 : ℝ))) volume := by
  rw [isErgodicSemiflow_torusWindingFlow_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro g hg i; fin_cases i; simpa [Rat.smul_def] using hg

/-- Negative witness: on the two-dimensional unit torus `UnitAddTorus (Fin 2)`, the resonant
equal-frequency winding flow `torusWindingFlow (fun _ ↦ 1)` is **not** ergodic with respect to
Haar `volume`. -/
theorem not_isErgodicSemiflow_torusWindingFlow_fin_two_const :
    ¬ IsErgodicSemiflow (torusWindingFlow (fun _ : Fin 2 ↦ (1 : ℝ))) volume := by
  rw [isErgodicSemiflow_torusWindingFlow_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro hlin
  exact absurd (hlin ![1, -1] (by simp [Fin.sum_univ_two, Rat.smul_def]) 0) (by norm_num)

end Witnesses

end Papers.arxiv_2411_13486

end
