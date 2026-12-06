/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01857.WassersteinEulerLocal

/-!
# Finite-Difference Approximation of the Wasserstein Euler Method (§3.3)

This module formalizes Section 3.3 (`L698–727`) of Karris, Nikitopoulos, Kevrekidis, Lee, and
Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
Systems*, `arXiv:2408.01857` (2025-11-16), covering the finite-difference tangent approximation
via an evolution oracle `oracle h t σ ≈ μ_{t+h}`, the associated approximate Euler sequence
(`eqn:wp-euler-approx-fd`), and the pointwise one-step truncation error corollary (`cor:ptwise`).

## Main declarations

* `Papers.arxiv_2408_01857.eulerApproxFDVF`,
  `Papers.arxiv_2408_01857.eulerApproxFDVF_def`,
  `Papers.arxiv_2408_01857.eulerApproxFDVF_apply`,
  `Papers.arxiv_2408_01857.eulerApproxFDVF_memLp_of_ac`
* `Papers.arxiv_2408_01857.eulerApproxFDSeq`,
  `Papers.arxiv_2408_01857.eulerApproxFDSeq_def`,
  `Papers.arxiv_2408_01857.eulerApproxFDSeq_zero`,
  `Papers.arxiv_2408_01857.eulerApproxFDSeq_succ`,
  `Papers.arxiv_2408_01857.coe_eulerApproxFDSeq_succ`
* `Papers.arxiv_2408_01857.cor_ptwise_abs_of_tendsto`,
  `Papers.arxiv_2408_01857.cor_ptwise_pos_of_tendsto`,
  `Papers.arxiv_2408_01857.cor_ptwise_pos`,
  `Papers.arxiv_2408_01857.cor_ptwise_abs`,
  `Papers.arxiv_2408_01857.cor_ptwise_exact_oracle_tendsto`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L698–727`, §3.3):
  `cor:ptwise`, `eqn:ptwiseapproxs`, and `eqn:wp-euler-approx-fd`.

## Formalization Notes

* `cor:ptwise` (`L705`): the one-sided `H ≥ 0` (`H → 0⁺`) bound matches literal `H`; two-sided
  `H → 0` (`H ≠ 0`) requires `|H|` (`cor_ptwise_abs`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01857

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

section FiniteDifferenceEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Finite-difference oracle tangent vector field** (`cor:ptwise`, L701):
given an evolution oracle `oracle h t σ ≈ μ_{t+h}`, sets
`v_t^h(x) = h⁻¹ • (brenierMap σ (oracle h t σ) x - x)`. -/
@[nolint defsWithUnderscore]
def eulerApproxFDVF
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h t : ℝ) (σ : TauCeti.WassersteinSpace 2 E) : E → E :=
  fun x ↦ h⁻¹ • (brenierMap σ (oracle h t σ) x - x)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `eulerApproxFDVF`. -/
theorem eulerApproxFDVF_def
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h t : ℝ) (σ : TauCeti.WassersteinSpace 2 E) :
    eulerApproxFDVF oracle h t σ = fun x ↦ h⁻¹ • (brenierMap σ (oracle h t σ) x - x) := by
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Evaluation of `eulerApproxFDVF` at `x : E`. -/
@[simp]
theorem eulerApproxFDVF_apply
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h t : ℝ) (σ : TauCeti.WassersteinSpace 2 E) (x : E) :
    eulerApproxFDVF oracle h t σ x = h⁻¹ • (brenierMap σ (oracle h t σ) x - x) := by
  rfl

/-- When `σ ≪ ρ` for an additive Haar measure `ρ`, `eulerApproxFDVF oracle h t σ ∈ L²(σ; E)`. -/
theorem eulerApproxFDVF_memLp_of_ac {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h t : ℝ) (σ : TauCeti.WassersteinSpace 2 E)
    (hσ : ((σ : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    MemLp (eulerApproxFDVF oracle h t σ) 2 ((σ : ProbabilityMeasure E) : Measure E) :=
  ((brenierMap_memLp_of_ac σ (oracle h t σ) hσ).sub σ.hasFiniteMoment.memLp_id).const_smul h⁻¹

/-- **Oracle finite-difference Wasserstein Euler scheme (`eqn:wp-euler-approx-fd`, L723–725)**:
`μ_{(0)} = μ₀` and `μ_{(n+1)} = (id + H • v_{nH}^h)_# μ_{(n)}`. -/
@[nolint defsWithUnderscore]
def eulerApproxFDSeq
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h H : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) : ℕ → TauCeti.WassersteinSpace 2 E :=
  wassersteinEulerSeq (eulerApproxFDVF oracle h) H μ₀

/-- Definitional unfolding of `eulerApproxFDSeq`. -/
theorem eulerApproxFDSeq_def
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h H : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) :
    eulerApproxFDSeq oracle h H μ₀ = wassersteinEulerSeq (eulerApproxFDVF oracle h) H μ₀ := by
  rfl

/-- Base step `μ_{(0)} = μ₀` of `eulerApproxFDSeq`. -/
@[simp]
theorem eulerApproxFDSeq_zero
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h H : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) :
    eulerApproxFDSeq oracle h H μ₀ 0 = μ₀ := by
  rw [eulerApproxFDSeq_def, wassersteinEulerSeq_zero]

/-- Recursive step of `eulerApproxFDSeq`. -/
@[simp]
theorem eulerApproxFDSeq_succ
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h H : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) (n : ℕ) :
    eulerApproxFDSeq oracle h H μ₀ (n + 1) =
      MeasureTheory.tangentPushforward (eulerApproxFDSeq oracle h H μ₀ n)
        (eulerApproxFDVF oracle h ((n : ℝ) * H) (eulerApproxFDSeq oracle h H μ₀ n)) H := by
  rw [eulerApproxFDSeq_def, wassersteinEulerSeq_succ]

/-- Underlying Borel measure of `eulerApproxFDSeq oracle h H μ₀ (n + 1)` when `μ_{(n)} ≪ ρ`. -/
theorem coe_eulerApproxFDSeq_succ {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h H : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 E) (n : ℕ)
    (hac : ((eulerApproxFDSeq oracle h H μ₀ n : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ((eulerApproxFDSeq oracle h H μ₀ (n + 1) : ProbabilityMeasure E) : Measure E) =
      ((eulerApproxFDSeq oracle h H μ₀ n : ProbabilityMeasure E) : Measure E).map
        (fun x ↦ x + H • eulerApproxFDVF oracle h ((n : ℝ) * H)
          (eulerApproxFDSeq oracle h H μ₀ n) x) :=
  coe_wassersteinEulerSeq_succ (eulerApproxFDVF oracle h) H μ₀ n
    (eulerApproxFDVF_memLp_of_ac oracle h ((n : ℝ) * H) (eulerApproxFDSeq oracle h H μ₀ n) hac)

private lemma dist_pushforward_fd_le {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (μ : ℝ → TauCeti.WassersteinSpace 2 E) (v : ℝ → E → E) (t : ℝ)
    (hμt : ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ)
    (hv_mem : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E))
    (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
    (h H : ℝ) :
    dist (μ (t + H))
        (MeasureTheory.tangentPushforward (μ t) (eulerApproxFDVF oracle h t (μ t)) H) ≤
      |H| * (eLpNorm (fun x ↦ v t x - eulerApproxFDVF oracle h t (μ t) x) 2
          ((μ t : ProbabilityMeasure E) : Measure E)).toReal +
        dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) := by
  let vth : E → E := eulerApproxFDVF oracle h t (μ t)
  have hvth_mem : MemLp vth 2 ((μ t : ProbabilityMeasure E) : Measure E) :=
    eulerApproxFDVF_memLp_of_ac oracle h t (μ t) hμt
  let T : E → E := fun x ↦ x + H • v t x
  let S : E → E := fun x ↦ x + H • vth x
  have hT_mem : MemLp T 2 ((μ t : ProbabilityMeasure E) : Measure E) :=
    (μ t).hasFiniteMoment.memLp_id.add (hv_mem.const_smul H)
  have hS_mem : MemLp S 2 ((μ t : ProbabilityMeasure E) : Measure E) :=
    (μ t).hasFiniteMoment.memLp_id.add (hvth_mem.const_smul H)
  have hmap_T : ((MeasureTheory.tangentPushforward (μ t) (v t) H : ProbabilityMeasure E) :
      Measure E) = ((μ t : ProbabilityMeasure E) : Measure E).map T := by
    rw [MeasureTheory.tangentPushforward_of_memLp _ _ hv_mem,
      MeasureTheory.coe_wassersteinPushforwardLinear]
  have hmap_S : ((MeasureTheory.tangentPushforward (μ t) vth H : ProbabilityMeasure E) :
      Measure E) = ((μ t : ProbabilityMeasure E) : Measure E).map S := by
    rw [MeasureTheory.tangentPushforward_of_memLp _ _ hvth_mem,
      MeasureTheory.coe_wassersteinPushforwardLinear]
  have hdiff := dist_map_le_toReal_eLpNorm_sub hT_mem hS_mem hmap_T hmap_S
  have hsub_eq : (fun x ↦ T x - S x) = H • (fun x ↦ v t x - vth x) := by
    ext x; simp only [T, S, Pi.smul_apply, smul_sub]; abel
  rw [hsub_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg H)] at hdiff
  calc dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) vth H)
      ≤ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) +
          dist (MeasureTheory.tangentPushforward (μ t) (v t) H)
            (MeasureTheory.tangentPushforward (μ t) vth H) := dist_triangle _ _ _
    _ ≤ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) +
          |H| * (eLpNorm (fun x ↦ v t x - vth x) 2
            ((μ t : ProbabilityMeasure E) : Measure E)).toReal :=
        add_le_add le_rfl hdiff
    _ = |H| * (eLpNorm (fun x ↦ v t x - vth x) 2
          ((μ t : ProbabilityMeasure E) : Measure E)).toReal +
        dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) := add_comm _ _

/-- Pointwise two-sided version of `cor:ptwise` (`L705`) at a single differentiability time `t`.
-/
theorem cor_ptwise_abs_of_tendsto {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (μ : ℝ → TauCeti.WassersteinSpace 2 E) (v : ℝ → E → E) (t : ℝ)
    (hμt : ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ)
    (hv_mem : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E))
    (htan : Tendsto (fun H ↦ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) /
      |H|) (𝓝[≠] 0) (𝓝 0)) :
    let err : ℝ → ℝ := fun H ↦ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H)
    (err =o[𝓝[≠] 0] id) ∧
    (∀ (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
      (h H : ℝ),
      dist (μ (t + H))
          (MeasureTheory.tangentPushforward (μ t) (eulerApproxFDVF oracle h t (μ t)) H) ≤
        |H| * (eLpNorm (fun x ↦ v t x - eulerApproxFDVF oracle h t (μ t) x) 2
            ((μ t : ProbabilityMeasure E) : Measure E)).toReal +
          err H) := by
  intro err
  refine ⟨?_, fun oracle h H ↦ dist_pushforward_fd_le μ v t hμt hv_mem oracle h H⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlt : ∀ᶠ H in 𝓝[≠] 0, err H / |H| < c := htan.eventually (gt_mem_nhds hc)
  filter_upwards [hlt, eventually_mem_nhdsWithin] with H hHc hH0
  have hH_abs : 0 < |H| := abs_pos.2 hH0
  have herr_nn : 0 ≤ err H := dist_nonneg
  rw [Real.norm_of_nonneg herr_nn, id_eq, Real.norm_eq_abs]
  exact (div_lt_iff₀ hH_abs).1 hHc |>.le

/-- Pointwise forward (`H ≥ 0`, `H → 0⁺`) version of `cor:ptwise` (`eqn:ptwiseapproxs`, L705)
at a single differentiability time `t`, matching the literal `H ‖v_t - v_t^h‖ + o(H)` form. -/
theorem cor_ptwise_pos_of_tendsto {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (μ : ℝ → TauCeti.WassersteinSpace 2 E) (v : ℝ → E → E) (t : ℝ)
    (hμt : ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ)
    (hv_mem : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E))
    (htan : Tendsto (fun H ↦ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H) /
      |H|) (𝓝[≠] 0) (𝓝 0)) :
    let err : ℝ → ℝ := fun H ↦ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H)
    (err =o[𝓝[>] 0] id) ∧
    Tendsto (fun H ↦ err H / H) (𝓝[>] 0) (𝓝 0) ∧
    (∀ (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
      (h H : ℝ), 0 ≤ H →
      dist (μ (t + H))
          (MeasureTheory.tangentPushforward (μ t) (eulerApproxFDVF oracle h t (μ t)) H) ≤
        H * (eLpNorm (fun x ↦ v t x - eulerApproxFDVF oracle h t (μ t) x) 2
            ((μ t : ProbabilityMeasure E) : Measure E)).toReal +
          err H) := by
  intro err
  have hsub_le : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have h_abs := cor_ptwise_abs_of_tendsto μ v t hμt hv_mem htan
  refine ⟨h_abs.1.mono hsub_le, ?_, fun oracle h H hH ↦ ?_⟩
  · refine (htan.mono_left hsub_le).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with H hH
    rw [abs_of_pos hH]
  · simpa only [abs_of_nonneg hH] using h_abs.2 oracle h H

/-- **Finite-difference local truncation error (`cor:ptwise`, `eqn:ptwiseapproxs`, L698–708)** for
forward steps `H ≥ 0` as `H → 0⁺`: for a.e. `t ∈ I`,
`W₂(μ_{t+H}, (id + H v_t^h)_# μ_t) ≤ H ‖v_t - v_t^h‖_{L²(μ_t)} + o(H)`,
and when `E_h(t, μ_t) = μ_{t+h}` near `0`, `‖v_t - v_t^h‖_{L²(μ_t)} → 0` as `h → 0`. -/
theorem cor_ptwise_pos
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (hac : ∀ t ∈ I, ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∀ᵐ t ∂volume.restrict I,
      let err : ℝ → ℝ :=
        fun H ↦ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H)
      (err =o[𝓝[>] 0] id) ∧
      Tendsto (fun H ↦ err H / H) (𝓝[>] 0) (𝓝 0) ∧
      (∀ (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
        (h H : ℝ), 0 ≤ H →
        dist (μ (t + H))
            (MeasureTheory.tangentPushforward (μ t) (eulerApproxFDVF oracle h t (μ t)) H) ≤
          H * (eLpNorm (fun x ↦ v t x - eulerApproxFDVF oracle h t (μ t) x) 2
              ((μ t : ProbabilityMeasure E) : Measure E)).toReal +
            err H) ∧
      (∀ oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E,
        (∀ᶠ h in 𝓝[≠] 0, oracle h t (μ t) = μ (t + h)) →
        Tendsto (fun h ↦ (eLpNorm (fun x ↦ v t x - eulerApproxFDVF oracle h t (μ t) x) 2
            ((μ t : ProbabilityMeasure E) : Measure E)).toReal)
          (𝓝[≠] 0) (𝓝 0)) := by
  have hmem := (tangentField_iff_memTangentSpace hI_open hI_conv hI_ne hμ hc).1 hspeed
  have hpush := tangentField_firstOrder_pushforward hI_open hI_conv hI_ne hμ hc hspeed
  have hbren := tangentField_firstOrder_brenier hI_open hI_conv hI_ne hμ hc hspeed hac
  filter_upwards [ae_restrict_mem hI_open.measurableSet, hmem, hpush, hbren]
    with t htI ⟨hv_mem, _⟩ ht_push ht_bren
  obtain ⟨hlo, hdiv, hbd⟩ := cor_ptwise_pos_of_tendsto μ v t (hac t htI) hv_mem ht_push
  refine ⟨hlo, hdiv, hbd, fun oracle horacle ↦ ?_⟩
  have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
  have hbren_rev : Tendsto (fun h ↦ eLpNorm
      (fun x ↦ v t x - h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x)) 2
      ((μ t : ProbabilityMeasure E) : Measure E)) (𝓝[≠] 0) (𝓝 0) := by
    refine ht_bren.congr fun h ↦ ?_
    rw [← eLpNorm_neg]
    congr 1; ext x; simp [neg_sub]
  refine (htoReal.comp hbren_rev).congr' ?_
  filter_upwards [horacle] with h hh
  simp only [Function.comp_apply, eulerApproxFDVF_apply, hh]

/-- **Two-sided finite-difference local truncation error (`cor:ptwise`, L698–708)** as `H → 0`
(`H ≠ 0`), using `|H|` on the `L²` approximation error so the inequality holds for both signs
of `H`. -/
theorem cor_ptwise_abs
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (hac : ∀ t ∈ I, ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∀ᵐ t ∂volume.restrict I,
      let err : ℝ → ℝ :=
        fun H ↦ dist (μ (t + H)) (MeasureTheory.tangentPushforward (μ t) (v t) H)
      (err =o[𝓝[≠] 0] id) ∧
      Tendsto (fun H ↦ err H / |H|) (𝓝[≠] 0) (𝓝 0) ∧
      (∀ (oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E)
        (h H : ℝ),
        dist (μ (t + H))
            (MeasureTheory.tangentPushforward (μ t) (eulerApproxFDVF oracle h t (μ t)) H) ≤
          |H| * (eLpNorm (fun x ↦ v t x - eulerApproxFDVF oracle h t (μ t) x) 2
              ((μ t : ProbabilityMeasure E) : Measure E)).toReal +
            err H) := by
  have hmem := (tangentField_iff_memTangentSpace hI_open hI_conv hI_ne hμ hc).1 hspeed
  have hpush := tangentField_firstOrder_pushforward hI_open hI_conv hI_ne hμ hc hspeed
  filter_upwards [ae_restrict_mem hI_open.measurableSet, hmem, hpush]
    with t htI ⟨hv_mem, _⟩ ht_push
  obtain ⟨hlo, hbd⟩ := cor_ptwise_abs_of_tendsto μ v t (hac t htI) hv_mem ht_push
  exact ⟨hlo, ht_push, hbd⟩

/-- **`L²` convergence of the finite-difference tangent approximation under an exact oracle**
(`cor:ptwise`, L707): when `E_h(t, μ_t) = μ_{t+h}` for `h > 0` near `0`, `‖v_t - v_t^h‖_{L²(μ_t)}
→ 0` as `h → 0⁺` (both in `eLpNorm` and in `Lp E 2 (μ_t)`). -/
theorem cor_ptwise_exact_oracle_tendsto
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤ TauCeti.metricDerivative μ t)
    (hac : ∀ t ∈ I, ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∀ᵐ t ∂volume.restrict I,
      ∃ (hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E)) (htI : t ∈ I),
        ∀ oracle : ℝ → ℝ → TauCeti.WassersteinSpace 2 E → TauCeti.WassersteinSpace 2 E,
          (∀ᶠ h in 𝓝[>] 0, oracle h t (μ t) = μ (t + h)) →
          Tendsto (fun h ↦ eLpNorm (fun x ↦ v t x - eulerApproxFDVF oracle h t (μ t) x) 2
              ((μ t : ProbabilityMeasure E) : Measure E))
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun h ↦
            (eulerApproxFDVF_memLp_of_ac oracle h t (μ t) (hac t htI)).toLp
              (eulerApproxFDVF oracle h t (μ t)))
            (𝓝[>] 0) (𝓝 (hv.toLp (v t))) := by
  have hbren := tangentField_firstOrder_brenier_Lp hI_open hI_conv hI_ne hμ hc hspeed hac
  have heLp := tangentField_firstOrder_brenier hI_open hI_conv hI_ne hμ hc hspeed hac
  filter_upwards [hbren, heLp] with t ⟨hv, htI, hLp⟩ ht_eLp
  refine ⟨hv, htI, fun oracle horacle ↦ ⟨?_, ?_⟩⟩
  · have hsub_le : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    refine (ht_eLp.mono_left hsub_le).congr' ?_
    filter_upwards [horacle] with h hh
    rw [← eLpNorm_neg]
    congr 1; ext x
    simp [eulerApproxFDVF_apply, hh, neg_sub]
  · have hsub_le : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    refine (hLp.mono_left hsub_le).congr' ?_
    filter_upwards [horacle] with h hh
    apply Lp.ext
    refine ((((brenierMap_memLp_of_ac (μ t) (μ (t + h)) (hac t htI)).sub
        (μ t).hasFiniteMoment.memLp_id).const_smul h⁻¹).coeFn_toLp.trans ?_).trans
      ((eulerApproxFDVF_memLp_of_ac oracle h t (μ t) (hac t htI)).coeFn_toLp.symm)
    exact ae_of_all _ fun x ↦ by simp [eulerApproxFDVF_apply, hh]

end FiniteDifferenceEuler

end Papers.arxiv_2408_01857
