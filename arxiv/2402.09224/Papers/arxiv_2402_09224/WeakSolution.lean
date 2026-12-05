module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Petraszczuk, "Prescribing
   singularities of weak solutions of a nonlinear elliptic system in the plane",
   arXiv:2402.09224, https://arxiv.org/abs/2402.09224, DOI:
   https://doi.org/10.1007/s00209-025-03851-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09224.CapacityCutoff

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit

/-!
# Weak `W^{1,2}` Solutions for Finite Approximations and Infinite-Pole Limit

This file proves that every finite-pole approximation `prescribedSingularityApprox a p N`, Frehse's
1973 map `frehseMap`, and the infinite-pole map `prescribedSingularitySol a p` belong to
`W^{1,2}(B(0, r), ℝ²)` and solve Frehse's nonlinear elliptic system `Δ u = F(u, Du)` weakly on
`B(0, r)`.

Using the smooth capacity cutoffs `multiPoleCutoff p N k` from `CapacityCutoff.lean`, we remove
the finite pole set `P^N` inside `B(0, r)` and pass to the limit `k → ∞` via Cauchy–Schwarz and
dominated convergence to obtain `IsWeakFrehseSolution` for `u^N` and `frehseMap`. Applying
`TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub` and dominated convergence as `N → ∞` then
proves Lemma 3.1 and Lemma 3.2 of `arXiv:2402.09224` for `prescribedSingularitySol a p`.

## Main declarations

* `Papers.«arxiv-2402.09224».hasWeakFDerivOn_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».isWeakFrehseSolution_prescribedSingularityApprox`: weak `W^{1,2}`
  differentiability and weak solution property for every finite approximation `u^N`.
* `Papers.«arxiv-2402.09224».isWeakFrehseSolution_frehseMap`: weak `W^{1,2}(B(0, e⁻¹), ℝ²)`
  solution property for Frehse's 1973 map.
* `Papers.«arxiv-2402.09224».hasWeakFDerivOn_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».isWeakFrehseSolution_prescribedSingularitySol`: weak `W^{1,2}`
  differentiability and weak Frehse solution property for the limit map `prescribedSingularitySol`
  (**Lemma 3.1** and **Lemma 3.2**), plus geometric-weight specialization
  `isWeakFrehseSolution_prescribedSingularitySol_geometric`.

## Source correspondence

* `\label{First lemma}` (`main.tex`, lines 198–201) and `\label{Second lemma}` (`main.tex`,
  lines 284–290): `Papers.«arxiv-2402.09224».hasWeakFDerivOn_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».isWeakFrehseSolution_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».isWeakFrehseSolution_prescribedSingularitySol_geometric`.
* Finite-`N` capacity cutoff step `\label{helper 1}` (`main.tex`, lines 297–361):
  `Papers.«arxiv-2402.09224».isWeakFrehseSolution_prescribedSingularityApprox`.

## Formalization notes

* Line 349 of `main.tex` omits the minus sign from integrating by parts in Equation (3.11) and
  Equation (3.10); `IsWeakFrehseSolution` carries the corrected sign.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2402_09224

private lemma memLp_approx_and_fderiv_of_ball {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} (hN : 0 < N) (hr0 : 0 < r)
    (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    MemLp (prescribedSingularityApprox a p N) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) ∧
      MemLp (fderiv ℝ (prescribedSingularityApprox a p N)) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
  let PN : Set (EuclideanSpace ℝ (Fin 2)) := ((Finset.range N).image p : Finset _)
  have hnull : volume PN = 0 := ((Finset.range N).image p).finite_toSet.measure_zero volume
  have hae_not : ∀ᵐ x ∂volume.restrict B, x ∉ PN := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    by_contra hnot
    exact hx fun _ ↦ hnot
  have hu_cont : ContinuousOn (prescribedSingularityApprox a p N) (B \ PN) :=
    (contDiffOn_prescribedSingularityApprox hN hr ha hp).continuousOn
  have hfd_cont : ContinuousOn (fderiv ℝ (prescribedSingularityApprox a p N)) (B \ PN) :=
    (contDiffOn_prescribedSingularityApprox hN hr ha hp).continuousOn_fderiv_of_isOpen
      (Metric.isOpen_ball.sdiff ((Finset.range N).image p).finite_toSet.isClosed) (by simp)
  have hae_diff : (B : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] B \ PN := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun _ hx ↦ by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩) hnull,
      by rw [Set.sdiff_eq_empty.2 Set.sdiff_subset, measure_empty]⟩
  have hu_meas : AEStronglyMeasurable (prescribedSingularityApprox a p N) (volume.restrict B) := by
    have h := (hu_cont.aestronglyMeasurable (μ := volume)
      (Metric.isOpen_ball.sdiff ((Finset.range N).image p).finite_toSet.isClosed).measurableSet)
    rwa [← Measure.restrict_congr_set hae_diff] at h
  have hfd_meas : AEStronglyMeasurable
      (fderiv ℝ (prescribedSingularityApprox a p N)) (volume.restrict B) := by
    have h := (hfd_cont.aestronglyMeasurable (μ := volume)
      (Metric.isOpen_ball.sdiff ((Finset.range N).image p).finite_toSet.isClosed).measurableSet)
    rwa [← Measure.restrict_congr_set hae_diff] at h
  have hu_top : MemLp (prescribedSingularityApprox a p N) ∞ (volume.restrict B) :=
    memLp_top_of_bound hu_meas 1 (Filter.Eventually.of_forall fun x ↦ by simp)
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B, measure_ball_lt_top]⟩
  refine ⟨hu_top.mono_exponent le_top, (memLp_two_iff_integrable_sq_norm hfd_meas).2 ?_⟩
  let dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) *
      (∑ i ∈ Finset.range N, a i ^ (1 / 2 : ℝ)) *
      ∑ i ∈ Finset.range N, a i ^ (1 / 3 : ℝ) *
        (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹
  have hdom_int : Integrable dom (volume.restrict B) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun i hi ↦ ?_
    obtain ⟨hint, _⟩ := integrableOn_inv_norm_sq_mul_log_rpow_ball (p i)
      (by positivity : 0 < 2 * r) hr (by norm_num : (1 : ℝ) < 7 / 6)
    refine (hint.mono_set fun x hx ↦ ?_).const_mul _
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
      _ < r + r := add_lt_add (by simpa using hx) (by simpa using hp i (Finset.mem_range.1 hi))
      _ = 2 * r := by ring
  refine hdom_int.mono' (hfd_meas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_not] with x hxB hxPN
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_hilbertSchmidtNorm_plane (fderiv ℝ (prescribedSingularityApprox a p N) x)) 2
  exact h1.trans (sq_hilbertSchmidtNorm_fderiv_approx_le_sum hN hr0 hr ha hp ⟨hxB, hxPN⟩)

private lemma tendsto_integral_mul_sq_zero_of_tendsto_sq_integral_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg : Integrable (fun x ↦ ‖g x‖ ^ 2) volume)
    (hf_int : ∀ k, Integrable (fun x ↦ ‖f k x‖ ^ 2) volume)
    (hf_prod : ∀ k, Integrable (fun x ↦ f k x • g x) volume)
    (hf_lim : Filter.Tendsto (fun k ↦ ∫ x, ‖f k x‖ ^ 2) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ ∫ x, f k x • g x) Filter.atTop (𝓝 0) := by
  have hnorm_lim : Filter.Tendsto (fun k ↦ ‖∫ x, f k x • g x‖) Filter.atTop (𝓝 0) := by
    let C : ℝ := √(∫ x, ‖g x‖ ^ 2)
    have hcs : ∀ k, ‖∫ x, f k x • g x‖ ≤ √(∫ x, ‖f k x‖ ^ 2) * C := fun k ↦ by
      have h_inner_le : ∀ ε : ℝ, 0 < ε →
          ∫ x, ‖f k x‖ * ‖g x‖ ≤
            ((ε / 2) * ∫ x, ‖g x‖ ^ 2) + (2 * ε)⁻¹ * ∫ x, ‖f k x‖ ^ 2 := by
        intro ε hε
        have hpt : ∀ x, ‖f k x‖ * ‖g x‖ ≤
            (ε / 2) * ‖g x‖ ^ 2 + (2 * ε)⁻¹ * ‖f k x‖ ^ 2 := fun x ↦ by
          have hsq : 0 ≤ (√ε * ‖g x‖ - (√ε)⁻¹ * ‖f k x‖) ^ 2 := sq_nonneg _
          have hsq_r : √ε * √ε = ε := Real.mul_self_sqrt hε.le
          have hinv_sq : (√ε)⁻¹ * (√ε)⁻¹ = ε⁻¹ := by
            rw [← mul_inv, hsq_r]
          have hc : √ε * (√ε)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hε)
          have hid : (√ε * ‖g x‖ - (√ε)⁻¹ * ‖f k x‖) ^ 2 =
              ε * ‖g x‖ ^ 2 - 2 * (‖f k x‖ * ‖g x‖) + ε⁻¹ * ‖f k x‖ ^ 2 := by
            calc (√ε * ‖g x‖ - (√ε)⁻¹ * ‖f k x‖) ^ 2
                = (√ε * √ε) * ‖g x‖ ^ 2 - 2 * (√ε * (√ε)⁻¹) * (‖f k x‖ * ‖g x‖) +
                    ((√ε)⁻¹ * (√ε)⁻¹) * ‖f k x‖ ^ 2 := by ring
              _ = ε * ‖g x‖ ^ 2 - 2 * (‖f k x‖ * ‖g x‖) + ε⁻¹ * ‖f k x‖ ^ 2 := by
                    rw [hsq_r, hc, hinv_sq, mul_one]
          have h2inv : (2 * ε)⁻¹ = ε⁻¹ / 2 := by ring
          nlinarith
        have hfg_int : Integrable (fun x ↦ ‖f k x‖ * ‖g x‖) volume := by
          simpa only [norm_smul] using (hf_prod k).norm
        have hrhs_int : Integrable (fun x ↦ (ε / 2) * ‖g x‖ ^ 2 + (2 * ε)⁻¹ * ‖f k x‖ ^ 2)
            volume := (hg.const_mul _).add ((hf_int k).const_mul _)
        refine (integral_mono hfg_int hrhs_int hpt).trans_eq ?_
        rw [integral_add (hg.const_mul _) ((hf_int k).const_mul _), integral_const_mul,
          integral_const_mul]
      have hprod_le : ∫ x, ‖f k x‖ * ‖g x‖ ≤ √(∫ x, ‖f k x‖ ^ 2) * C := by
        let A : ℝ := ∫ x, ‖f k x‖ ^ 2
        let B : ℝ := ∫ x, ‖g x‖ ^ 2
        have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
        have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
        by_cases hB0 : B = 0
        · have h0 : ∀ ε : ℝ, 0 < ε → ∫ x, ‖f k x‖ * ‖g x‖ ≤ (2 * ε)⁻¹ * A := fun ε hε ↦ by
            have h := h_inner_le ε hε
            change ∫ x, ‖f k x‖ * ‖g x‖ ≤ (ε / 2) * B + (2 * ε)⁻¹ * A at h
            rwa [hB0, mul_zero, zero_add] at h
          have hle0 : ∫ x, ‖f k x‖ * ‖g x‖ ≤ 0 := by
            by_contra hlt
            push Not at hlt
            let I : ℝ := ∫ x, ‖f k x‖ * ‖g x‖
            have hI : 0 < I := hlt
            let ε : ℝ := A / I + 1
            have hε : 0 < ε := by positivity
            have hlt2 := h0 ε hε
            have hA_lt : A < 2 * ε * I := by
              have hε_gt : A / I < ε := by simp [ε]
              have h1 : A < ε * I := (div_lt_iff₀ hI).1 hε_gt
              nlinarith
            have hmul : (2 * ε)⁻¹ * A < I := by
              rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
              linarith
            exact hmul.not_ge hlt2
          have hC0 : C = 0 := by
            change √B = 0
            rw [hB0, Real.sqrt_zero]
          rw [hC0, mul_zero]
          exact hle0
        · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
          by_cases hA0 : A = 0
          · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
            have h0 := h_inner_le (δ / B) (div_pos hδ hB_pos)
            change ∫ x, ‖f k x‖ * ‖g x‖ ≤ (δ / B / 2) * B + (2 * (δ / B))⁻¹ * A at h0
            have hid : (δ / B / 2) * B = δ / 2 := by field_simp [hB_pos.ne']
            rw [hA0, mul_zero, add_zero, hid] at h0
            change ∫ x, ‖f k x‖ * ‖g x‖ ≤ √A * C + δ
            rw [hA0, Real.sqrt_zero, zero_mul, zero_add]
            linarith
          · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
            let ε := √(A / B)
            have hε : 0 < ε := Real.sqrt_pos.2 (div_pos hA_pos hB_pos)
            have h0 := h_inner_le ε hε
            have heq1 : (ε / 2) * B + (2 * ε)⁻¹ * A = √A * √B := by
              rw [show ε = √A / √B from Real.sqrt_div hA B]
              field_simp [(Real.sqrt_pos.2 hA_pos).ne', (Real.sqrt_pos.2 hB_pos).ne']
              rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
              ring
            exact h0.trans_eq heq1
      calc ‖∫ x, f k x • g x‖
          ≤ ∫ x, ‖f k x • g x‖ := norm_integral_le_integral_norm _
        _ = ∫ x, ‖f k x‖ * ‖g x‖ := by simp_rw [norm_smul]
        _ ≤ √(∫ x, ‖f k x‖ ^ 2) * C := hprod_le
    have hsqrt_lim : Filter.Tendsto (fun k ↦ √(∫ x, ‖f k x‖ ^ 2) * C) Filter.atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hf_lim).mul_const C
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hcs hsqrt_lim
  exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim

private lemma gradient_mul_eq {η φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hη : DifferentiableAt ℝ η x) (hφ : DifferentiableAt ℝ φ x) :
    ∇ (fun y ↦ η y * φ y) x = η x • ∇ φ x + φ x • ∇ η x := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, map_add, map_smul, map_smul, toDual_gradient, toDual_gradient]
  have hm := hη.hasFDerivAt.mul hφ.hasFDerivAt
  exact hm.fderiv

private lemma integrable_sq_testFunction_smul_approx {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hloc_u : LocallyIntegrableOn (prescribedSingularityApprox a p N) Ω volume)
    (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ ‖(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
      prescribedSingularityApprox a p N x‖ ^ 2) volume := by
  obtain ⟨C, hC⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hm : AEStronglyMeasurable
      (fun x ↦ ‖(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
        prescribedSingularityApprox a p N x‖ ^ 2) volume := by
    have hψ := ψ.integrable_smul hloc_u
    exact (hψ.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  have hdom : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ C ^ 2)
      (tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) volume :=
    integrableOn_const (C := C ^ 2) ψ.hasCompactSupport.isCompact.measure_lt_top.ne
  have hts : IntegrableOn
      (fun x ↦ ‖(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
        prescribedSingularityApprox a p N x‖ ^ 2)
      (tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) volume := by
    refine hdom.mono' hm.restrict (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
      norm_prescribedSingularityApprox, mul_one]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hC x) 2
  exact hts.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]

private lemma hasWeakFDerivOn_prescribedSingularityApprox_aux {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} (hN : 0 < N)
    (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hfd_lp : MemLp (fderiv ℝ (prescribedSingularityApprox a p N)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)))
    (hloc_u : LocallyIntegrableOn (prescribedSingularityApprox a p N)
      (⟨Metric.ball 0 r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) volume)
    (hloc_fd : LocallyIntegrableOn (fderiv ℝ (prescribedSingularityApprox a p N))
      (⟨Metric.ball 0 r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) volume) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    HasWeakFDerivOn volume Ω (prescribedSingularityApprox a p N)
      (fderiv ℝ (prescribedSingularityApprox a p N)) := by
  intro Ω
  let PN : Set (EuclideanSpace ℝ (Fin 2)) := ((Finset.range N).image p : Finset _)
  let Ω' : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin 2))) \ PN,
      Ω.isOpen.sdiff ((Finset.range N).image p).finite_toSet.isClosed⟩
  have hcs : ContDiffOn ℝ ∞ (prescribedSingularityApprox a p N) Ω' :=
    contDiffOn_prescribedSingularityApprox hN hr ha hp
  have hw_Ω' : HasWeakFDerivOn volume Ω' (prescribedSingularityApprox a p N)
      (fderiv ℝ (prescribedSingularityApprox a p N)) :=
    hasWeakFDerivOn_of_differentiableOn (hloc_fd.mono_set Set.sdiff_subset) fun x hx ↦
      (hcs.differentiableOn (by simp)).differentiableAt (Ω'.isOpen.mem_nhds hx)
  have hmk : ∀ k (φ : 𝓓(Ω, ℝ)),
      ∃ χφ : 𝓓(Ω', ℝ), (χφ : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun x ↦ multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    intro k φ
    have hdisj : tsupport (fun x ↦ multiPoleCutoff p N k x • ContinuousLinearMap.id ℝ ℝ) ∩
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω' := by
      rintro x ⟨hx_sup, hxΩ⟩
      refine ⟨hxΩ, fun hmem ↦ ?_⟩
      have hsub : tsupport (fun x ↦ multiPoleCutoff p N k x • ContinuousLinearMap.id ℝ ℝ) ⊆
          tsupport (multiPoleCutoff p N k) := by
        simpa using tsupport_smul_subset_left (multiPoleCutoff p N k)
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ContinuousLinearMap.id ℝ ℝ)
      exact Set.disjoint_left.1 (tsupport_multiPoleCutoff_disjoint p N k) (hsub hx_sup) hmem
    obtain ⟨χφ, hχφ⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
      (n := (⊤ : ℕ∞)) (((contDiff_multiPoleCutoff p N k).of_le (by simp)).smul contDiff_const)
      hdisj φ
    refine ⟨χφ, ?_⟩
    funext x
    rw [hχφ]
    simp [smul_eq_mul]
  have hint_sq_one_sub : ∀ k, Integrable (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) volume := by
    intro k
    have hcont : Continuous (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) :=
      ((continuous_const.sub (contDiff_multiPoleCutoff p N k).continuous).norm).pow 2
    have heq_supp : Function.support (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) ⊆
        ⋃ i ∈ Finset.range N, Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ))) := by
      intro x hx
      by_contra hnot
      rw [Set.mem_iUnion₂] at hnot
      push Not at hnot
      have hprod1 : multiPoleCutoff p N k x = 1 := by
        rw [multiPoleCutoff_def]
        exact Finset.prod_eq_one fun i hi ↦
          logCapacityCutoff_eq_one_of_notMem_ball k fun hb ↦
            hnot i hi (Metric.ball_subset_closedBall hb)
      simp [hprod1] at hx
    have hcomp : IsCompact
        (⋃ i ∈ Finset.range N, Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))) :=
      (Finset.range N).isCompact_biUnion fun i _ ↦ isCompact_closedBall _ _
    exact (hcont.continuousOn.integrableOn_compact hcomp).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ by
        by_contra hne
        exact hx (heq_supp (Function.mem_support.2 hne))
  have hint_sq_fderiv : ∀ k,
      Integrable (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2) volume := by
    intro k
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2) :=
      (((contDiff_multiPoleCutoff p N k).continuous_fderiv (by simp)).norm).pow 2
    have hcomp : IsCompact
        (⋃ i ∈ Finset.range N, Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))) :=
      (Finset.range N).isCompact_biUnion fun i _ ↦ isCompact_closedBall _ _
    refine (hcont.continuousOn.integrableOn_compact hcomp).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ ?_
    rw [Set.mem_iUnion₂] at hx
    push Not at hx
    have hev : multiPoleCutoff p N k =ᶠ[𝓝 x] fun _ ↦ 1 := by
      have heach : ∀ i ∈ Finset.range N, logCapacityCutoff (p i) k =ᶠ[𝓝 x] fun _ ↦ 1 :=
        fun i hi ↦ logCapacityCutoff_eventuallyEq_one_of_notMem_closedBall k (hx i hi)
      have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, logCapacityCutoff (p i) k y = 1 :=
        (eventually_all_finset _).2 heach
      refine hall.mono fun y hy ↦ ?_
      rw [multiPoleCutoff_def]
      exact Finset.prod_eq_one fun i hi ↦ hy i hi
    simp [hev.fderiv_eq, fderiv_const_apply]
  have hloc_fd_v : ∀ v : EuclideanSpace ℝ (Fin 2),
      LocallyIntegrableOn (fun x ↦ fderiv ℝ (prescribedSingularityApprox a p N) x v) Ω volume :=
    fun v ↦ ContinuousLinearMap.locallyIntegrableOn_comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v) hloc_fd
  have hint_fd_prod : ∀ {v : EuclideanSpace ℝ (Fin 2)} {ψ : 𝓓(Ω, ℝ)},
      Integrable (fun x ↦ ‖(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
        (fderiv ℝ (prescribedSingularityApprox a p N) x v)‖ ^ 2) volume := by
    intro v ψ
    obtain ⟨C, hC⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
    have hm : AEStronglyMeasurable
        (fun x ↦ ‖(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          (fderiv ℝ (prescribedSingularityApprox a p N) x v)‖ ^ 2) volume :=
      ((ψ.integrable_smul (hloc_fd_v v)).aestronglyMeasurable.norm.aemeasurable.pow_const
        2).aestronglyMeasurable
    have hint_fd_Ω : IntegrableOn
        (fun x ↦ C ^ 2 * ‖v‖ ^ 2 * ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2)
        Ω volume :=
      (hfd_lp.integrable_norm_pow (by norm_num)).const_mul _
    have hts : IntegrableOn
        (fun x ↦ ‖(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          (fderiv ℝ (prescribedSingularityApprox a p N) x v)‖ ^ 2)
        (tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) volume := by
      refine (hint_fd_Ω.mono_set ψ.tsupport_subset).mono'
        hm.restrict (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
      have h1 : |(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x| ≤ C := by
        simpa [Real.norm_eq_abs] using hC x
      have h2 : ‖fderiv ℝ (prescribedSingularityApprox a p N) x v‖ ≤
          ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ * ‖v‖ :=
        (fderiv ℝ (prescribedSingularityApprox a p N) x).le_opNorm v
      calc |(ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x| ^ 2 *
              ‖fderiv ℝ (prescribedSingularityApprox a p N) x v‖ ^ 2
          ≤ C ^ 2 * (‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ * ‖v‖) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2)
              (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) (sq_nonneg _)
        _ = C ^ 2 * ‖v‖ ^ 2 * ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2 := by ring
    exact hts.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hasWeakFDerivOn_iff]
  intro v
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hloc_u, hloc_fd_v v, fun φ ↦ ?_⟩
  have h_lhs_lim : Filter.Tendsto (fun k ↦
      ∫ x, lineDeriv ℝ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y)
        x v • prescribedSingularityApprox a p N x) Filter.atTop
      (𝓝 (∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x v •
        prescribedSingularityApprox a p N x)) := by
    let dφ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ v φ
    have hdφ_sq := integrable_sq_testFunction_smul_approx hloc_u dφ
    have hφ_sq := integrable_sq_testFunction_smul_approx hloc_u φ
    have hdφ_coe : (dφ : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x v :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
    have hterm1 : Filter.Tendsto (fun k ↦ ∫ x, (1 - multiPoleCutoff p N k x) •
        ((dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          prescribedSingularityApprox a p N x)) Filter.atTop (𝓝 0) := by
      refine tendsto_integral_mul_sq_zero_of_tendsto_sq_integral_zero hdφ_sq hint_sq_one_sub
        (fun k ↦ ?_) (tendsto_lintegral_one_sub_multiPoleCutoff p N)
      obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
        ((contDiff_const (c := (1 : ℝ))).sub (contDiff_multiPoleCutoff p N k)).contDiffOn dφ
      refine (ψ.integrable_smul hloc_u).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [hψ, smul_smul, smul_eq_mul]
    have hterm2 : Filter.Tendsto (fun k ↦ ∫ x, fderiv ℝ (multiPoleCutoff p N k) x v •
        ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          prescribedSingularityApprox a p N x)) Filter.atTop (𝓝 0) := by
      have hint_dfv : ∀ k, Integrable (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x v‖ ^ 2)
          volume := by
        intro k
        have hm : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x v‖ ^ 2)
            volume :=
          ((((contDiff_multiPoleCutoff p N k).continuous_fderiv (by simp)).clm_apply
            continuous_const).norm.pow 2).aestronglyMeasurable
        refine ((hint_sq_fderiv k).const_mul (‖v‖ ^ 2)).mono' hm
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := (fderiv ℝ (multiPoleCutoff p N k) x).le_opNorm v
        calc ‖fderiv ℝ (multiPoleCutoff p N k) x v‖ ^ 2
            ≤ (‖fderiv ℝ (multiPoleCutoff p N k) x‖ * ‖v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = ‖v‖ ^ 2 * ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2 := by ring
      have hlim_dfv : Filter.Tendsto
          (fun k ↦ ∫ x, ‖fderiv ℝ (multiPoleCutoff p N k) x v‖ ^ 2) Filter.atTop (𝓝 0) := by
        have hle : ∀ k, ∫ x, ‖fderiv ℝ (multiPoleCutoff p N k) x v‖ ^ 2 ≤
            ‖v‖ ^ 2 * ∫ x, ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2 := fun k ↦ by
          rw [← integral_const_mul]
          refine integral_mono (hint_dfv k) ((hint_sq_fderiv k).const_mul _) fun x ↦ ?_
          have h1 := (fderiv ℝ (multiPoleCutoff p N k) x).le_opNorm v
          calc ‖fderiv ℝ (multiPoleCutoff p N k) x v‖ ^ 2
              ≤ (‖fderiv ℝ (multiPoleCutoff p N k) x‖ * ‖v‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = ‖v‖ ^ 2 * ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2 := by ring
        have h0 : Filter.Tendsto
            (fun k ↦ ‖v‖ ^ 2 * ∫ x, ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2)
            Filter.atTop (𝓝 0) := by
          simpa using (tendsto_lintegral_fderiv_multiPoleCutoff p N).const_mul (‖v‖ ^ 2)
        exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle h0
      refine tendsto_integral_mul_sq_zero_of_tendsto_sq_integral_zero hφ_sq hint_dfv
        (fun k ↦ ?_) hlim_dfv
      obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
        ((((contDiff_multiPoleCutoff p N k).fderiv_right (by simp)).clm_apply
          (contDiff_const (c := v))).contDiffOn) φ
      refine (ψ.integrable_smul hloc_u).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [hψ, smul_smul, smul_eq_mul]
    have hid_k : ∀ k,
        ∫ x, lineDeriv ℝ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y)
          x v • prescribedSingularityApprox a p N x =
          (∫ x, (dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            prescribedSingularityApprox a p N x) -
          (∫ x, (1 - multiPoleCutoff p N k x) •
            ((dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              prescribedSingularityApprox a p N x)) +
          (∫ x, fderiv ℝ (multiPoleCutoff p N k) x v •
            ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              prescribedSingularityApprox a p N x)) := by
      intro k
      have hint0 : Integrable (fun x ↦ (dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          prescribedSingularityApprox a p N x) volume := dφ.integrable_smul hloc_u
      have hint1 : Integrable (fun x ↦ (1 - multiPoleCutoff p N k x) •
          ((dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            prescribedSingularityApprox a p N x)) volume := by
        obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
          ((contDiff_const (c := (1 : ℝ))).sub (contDiff_multiPoleCutoff p N k)).contDiffOn dφ
        refine (ψ.integrable_smul hloc_u).congr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [hψ, smul_smul, smul_eq_mul]
      have hint2 : Integrable (fun x ↦ fderiv ℝ (multiPoleCutoff p N k) x v •
          ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            prescribedSingularityApprox a p N x)) volume := by
        obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
          ((((contDiff_multiPoleCutoff p N k).fderiv_right (by simp)).clm_apply
            (contDiff_const (c := v))).contDiffOn) φ
        refine (ψ.integrable_smul hloc_u).congr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [hψ, smul_smul, smul_eq_mul]
      calc ∫ x, lineDeriv ℝ
              (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) x v •
                prescribedSingularityApprox a p N x
          = ∫ x, (((dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              prescribedSingularityApprox a p N x) -
              (1 - multiPoleCutoff p N k x) • ((dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
                prescribedSingularityApprox a p N x)) +
              fderiv ℝ (multiPoleCutoff p N k) x v •
                ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
                  prescribedSingularityApprox a p N x) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have hld := TestFunction.lineDeriv_fun_smul_of_differentiableOn
              ((contDiff_multiPoleCutoff p N k).contDiffOn.differentiableOn (by simp)) φ x v
            have hld' : lineDeriv ℝ
                (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) x v =
                multiPoleCutoff p N k x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x v +
                  fderiv ℝ (multiPoleCutoff p N k) x v * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
              simpa [smul_eq_mul] using hld
            rw [hld', hdφ_coe]
            simp only [add_smul, smul_smul]
            congr 1
            rw [← sub_smul]
            congr 1
            ring
        _ = (∫ x, (dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              prescribedSingularityApprox a p N x -
              (1 - multiPoleCutoff p N k x) • ((dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
                prescribedSingularityApprox a p N x)) +
            ∫ x, fderiv ℝ (multiPoleCutoff p N k) x v •
              ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
                prescribedSingularityApprox a p N x) :=
            integral_add (hint0.sub hint1) hint2
        _ = (∫ x, (dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              prescribedSingularityApprox a p N x) -
            (∫ x, (1 - multiPoleCutoff p N k x) •
              ((dφ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
                prescribedSingularityApprox a p N x)) +
            ∫ x, fderiv ℝ (multiPoleCutoff p N k) x v •
              ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
                prescribedSingularityApprox a p N x) := by
            rw [integral_sub hint0 hint1]
    have hlim_comb := ((tendsto_const_nhds.sub hterm1).add hterm2).congr fun k ↦ (hid_k k).symm
    simpa [hdφ_coe] using hlim_comb
  have h_rhs_lim : Filter.Tendsto (fun k ↦
      -∫ x, (multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) •
        fderiv ℝ (prescribedSingularityApprox a p N) x v) Filter.atTop
      (𝓝 (-∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
        fderiv ℝ (prescribedSingularityApprox a p N) x v)) := by
    have hint_main : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
        fderiv ℝ (prescribedSingularityApprox a p N) x v) volume :=
      φ.integrable_smul (hloc_fd_v v)
    have hterm : Filter.Tendsto (fun k ↦ ∫ x, (1 - multiPoleCutoff p N k x) •
        ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          fderiv ℝ (prescribedSingularityApprox a p N) x v)) Filter.atTop (𝓝 0) := by
      refine tendsto_integral_mul_sq_zero_of_tendsto_sq_integral_zero hint_fd_prod
        hint_sq_one_sub (fun k ↦ ?_) (tendsto_lintegral_one_sub_multiPoleCutoff p N)
      obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
        ((contDiff_const (c := (1 : ℝ))).sub (contDiff_multiPoleCutoff p N k)).contDiffOn φ
      refine (ψ.integrable_smul (hloc_fd_v v)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [hψ, smul_smul, smul_eq_mul]
    have hid_k : ∀ k,
        -∫ x, (multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) •
            fderiv ℝ (prescribedSingularityApprox a p N) x v =
          -(∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            fderiv ℝ (prescribedSingularityApprox a p N) x v) +
          (∫ x, (1 - multiPoleCutoff p N k x) •
            ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              fderiv ℝ (prescribedSingularityApprox a p N) x v)) := by
      intro k
      have hint1 : Integrable (fun x ↦ (1 - multiPoleCutoff p N k x) •
          ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            fderiv ℝ (prescribedSingularityApprox a p N) x v)) volume := by
        obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
          ((contDiff_const (c := (1 : ℝ))).sub (contDiff_multiPoleCutoff p N k)).contDiffOn φ
        refine (ψ.integrable_smul (hloc_fd_v v)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [hψ, smul_smul, smul_eq_mul]
      calc -∫ x, (multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) •
              fderiv ℝ (prescribedSingularityApprox a p N) x v
          = ∫ x, -((multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) •
              fderiv ℝ (prescribedSingularityApprox a p N) x v) := (integral_neg _).symm
        _ = ∫ x, (-((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              fderiv ℝ (prescribedSingularityApprox a p N) x v)) +
              (1 - multiPoleCutoff p N k x) • ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
                fderiv ℝ (prescribedSingularityApprox a p N) x v) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            simp only [smul_smul, ← neg_smul, ← add_smul]
            congr 1
            ring
        _ = (∫ x, -((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              fderiv ℝ (prescribedSingularityApprox a p N) x v)) +
            ∫ x, (1 - multiPoleCutoff p N k x) • ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              fderiv ℝ (prescribedSingularityApprox a p N) x v) :=
            integral_add hint_main.neg hint1
        _ = -(∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              fderiv ℝ (prescribedSingularityApprox a p N) x v) +
            ∫ x, (1 - multiPoleCutoff p N k x) • ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
              fderiv ℝ (prescribedSingularityApprox a p N) x v) := by
            rw [integral_neg]
    have hlim_comb := (tendsto_const_nhds.add hterm).congr fun k ↦ (hid_k k).symm
    simpa using hlim_comb
  have heq_k : ∀ k,
      ∫ x, lineDeriv ℝ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y)
        x v • prescribedSingularityApprox a p N x =
      -∫ x, (multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) •
        fderiv ℝ (prescribedSingularityApprox a p N) x v := by
    intro k
    obtain ⟨χφ, hχφ⟩ := hmk k φ
    have hweak_k := (hw_Ω'.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul χφ
    simpa only [hχφ] using hweak_k
  exact tendsto_nhds_unique h_lhs_lim (h_rhs_lim.congr fun k ↦ (heq_k k).symm)

/-- Every finite-pole approximation `prescribedSingularityApprox a p N` satisfies
`IsWeakFrehseSolution` on `B(0, r)` (with weak Fréchet derivative `fderiv ℝ u^N`) whenever `0 < r`,
`2 * r < 1`, `∀ i < N, 0 < a i`, and `∀ i < N, p i ∈ B(0, r)`. -/
theorem isWeakFrehseSolution_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1)
    (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    IsWeakFrehseSolution Ω (prescribedSingularityApprox a p N)
      (fderiv ℝ (prescribedSingularityApprox a p N)) := by
  intro Ω
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have hzero : prescribedSingularityApprox a p 0 = fun _ ↦ WithLp.toLp 2 ![0, 1] := by
      funext y; ext i; fin_cases i <;> simp
    have hfderiv_zero : fderiv ℝ (prescribedSingularityApprox a p 0) = 0 := by
      funext x
      rw [hzero, fderiv_const_apply]
      rfl
    rw [hfderiv_zero]
    have heq : prescribedSingularityApprox a p 0 = fun _ ↦ WithLp.toLp 2 ![0, 1] := hzero
    rw [heq]
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by simp [Ω, measure_ball_lt_top]⟩
    exact isWeakFrehseSolution_const Ω _
  have hN : 0 < N := Nat.pos_of_ne_zero hN_ne
  obtain ⟨hu_lp, hfd_lp⟩ := memLp_approx_and_fderiv_of_ball hN hr0 hr ha hp
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simp [Ω, measure_ball_lt_top]⟩
  have hloc_u : LocallyIntegrableOn (prescribedSingularityApprox a p N) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hu_lp.integrable (by norm_num)).locallyIntegrable
  have hloc_fd : LocallyIntegrableOn (fderiv ℝ (prescribedSingularityApprox a p N)) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hfd_lp.integrable (by norm_num)).locallyIntegrable
  have hweak := hasWeakFDerivOn_prescribedSingularityApprox_aux hN hr ha hp hfd_lp
    hloc_u hloc_fd
  let PN : Set (EuclideanSpace ℝ (Fin 2)) := ((Finset.range N).image p : Finset _)
  let Ω' : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin 2))) \ PN,
      Ω.isOpen.sdiff ((Finset.range N).image p).finite_toSet.isClosed⟩
  have hcs : ContDiffOn ℝ ∞ (prescribedSingularityApprox a p N) Ω' :=
    contDiffOn_prescribedSingularityApprox hN hr ha hp
  have hmk : ∀ k (φ : 𝓓(Ω, ℝ)),
      ∃ χφ : 𝓓(Ω', ℝ), (χφ : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun x ↦ multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    intro k φ
    have hdisj : tsupport (fun x ↦ multiPoleCutoff p N k x • ContinuousLinearMap.id ℝ ℝ) ∩
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω' := by
      rintro x ⟨hx_sup, hxΩ⟩
      refine ⟨hxΩ, fun hmem ↦ ?_⟩
      have hsub : tsupport (fun x ↦ multiPoleCutoff p N k x • ContinuousLinearMap.id ℝ ℝ) ⊆
          tsupport (multiPoleCutoff p N k) := by
        simpa using tsupport_smul_subset_left (multiPoleCutoff p N k)
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ContinuousLinearMap.id ℝ ℝ)
      exact Set.disjoint_left.1 (tsupport_multiPoleCutoff_disjoint p N k) (hsub hx_sup) hmem
    obtain ⟨χφ, hχφ⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
      (n := (⊤ : ℕ∞)) (((contDiff_multiPoleCutoff p N k).of_le (by simp)).smul contDiff_const)
      hdisj φ
    refine ⟨χφ, ?_⟩
    funext x
    rw [hχφ]
    simp [smul_eq_mul]
  have hint_sq_one_sub : ∀ k, Integrable (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) volume := by
    intro k
    have hcont : Continuous (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) :=
      ((continuous_const.sub (contDiff_multiPoleCutoff p N k).continuous).norm).pow 2
    have heq_supp : Function.support (fun x ↦ ‖1 - multiPoleCutoff p N k x‖ ^ 2) ⊆
        ⋃ i ∈ Finset.range N, Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ))) := by
      intro x hx
      by_contra hnot
      rw [Set.mem_iUnion₂] at hnot
      push Not at hnot
      have hprod1 : multiPoleCutoff p N k x = 1 := by
        rw [multiPoleCutoff_def]
        exact Finset.prod_eq_one fun i hi ↦
          logCapacityCutoff_eq_one_of_notMem_ball k fun hb ↦
            hnot i hi (Metric.ball_subset_closedBall hb)
      simp [hprod1] at hx
    have hcomp : IsCompact
        (⋃ i ∈ Finset.range N, Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))) :=
      (Finset.range N).isCompact_biUnion fun i _ ↦ isCompact_closedBall _ _
    exact (hcont.continuousOn.integrableOn_compact hcomp).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ by
        by_contra hne
        exact hx (heq_supp (Function.mem_support.2 hne))
  have hint_sq_fderiv : ∀ k,
      Integrable (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2) volume := by
    intro k
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (multiPoleCutoff p N k) x‖ ^ 2) :=
      (((contDiff_multiPoleCutoff p N k).continuous_fderiv (by simp)).norm).pow 2
    have hcomp : IsCompact
        (⋃ i ∈ Finset.range N, Metric.closedBall (p i) (Real.exp (-Real.exp (k : ℝ)))) :=
      (Finset.range N).isCompact_biUnion fun i _ ↦ isCompact_closedBall _ _
    refine (hcont.continuousOn.integrableOn_compact hcomp).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ ?_
    rw [Set.mem_iUnion₂] at hx
    push Not at hx
    have hev : multiPoleCutoff p N k =ᶠ[𝓝 x] fun _ ↦ 1 := by
      have heach : ∀ i ∈ Finset.range N, logCapacityCutoff (p i) k =ᶠ[𝓝 x] fun _ ↦ 1 :=
        fun i hi ↦ logCapacityCutoff_eventuallyEq_one_of_notMem_closedBall k (hx i hi)
      have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, logCapacityCutoff (p i) k y = 1 :=
        (eventually_all_finset _).2 heach
      refine hall.mono fun y hy ↦ ?_
      rw [multiPoleCutoff_def]
      exact Finset.prod_eq_one fun i hi ↦ hy i hi
    simp [hev.fderiv_eq, fderiv_const_apply]
  refine (isWeakFrehseSolution_iff).2 ⟨hweak, hu_lp, hfd_lp, fun φ ↦ ?_⟩
  let F_N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    frehseNonlinearity (prescribedSingularityApprox a p N x)
      (fderiv ℝ (prescribedSingularityApprox a p N) x)
  have hae_set : (Ω : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
      (Ω' : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ae_eq_set]
    have hnull : volume PN = 0 := ((Finset.range N).image p).finite_toSet.measure_zero volume
    exact ⟨measure_mono_null (fun _ hx ↦ by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩) hnull,
      by
        have hsub : (Ω' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
          Set.sdiff_subset
        rw [Set.sdiff_eq_empty.2 hsub, measure_empty]⟩
  have hae_not : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), x ∉ PN := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
    have hnull : volume PN = 0 := ((Finset.range N).image p).finite_toSet.measure_zero volume
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    by_contra hnot
    exact hx fun _ ↦ hnot
  have hF_dom : Integrable (fun x ↦ 4 * ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2)
      (volume.restrict Ω) :=
    (hfd_lp.integrable_norm_pow (by norm_num)).const_mul 4
  have hF_meas : AEStronglyMeasurable F_N (volume.restrict Ω) := by
    have hF_cont : ContinuousOn F_N Ω' :=
      continuous_frehseNonlinearity.comp_continuousOn
        (hcs.continuousOn.prodMk (hcs.continuousOn_fderiv_of_isOpen Ω'.isOpen (by simp)))
    have h := hF_cont.aestronglyMeasurable (μ := volume) Ω'.isOpen.measurableSet
    rwa [← Measure.restrict_congr_set hae_set] at h
  have hF_int : Integrable F_N (volume.restrict Ω) := by
    refine hF_dom.mono' hF_meas (Filter.Eventually.of_forall fun x ↦ ?_)
    calc ‖F_N x‖ ≤ 2 * (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2 :=
          norm_frehseNonlinearity_le_two_mul _ _
      _ ≤ 2 * (2 * ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2) := by
          gcongr
          exact sq_hilbertSchmidtNorm_le_two_mul_sq_norm _
      _ = 4 * ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2 := by ring
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hrhs_lim : Filter.Tendsto (fun k ↦ -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) • F_N x) Filter.atTop
      (𝓝 (-∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_N x)) := by
    refine Filter.Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Cφ * ‖F_N x‖)
      (fun k ↦ ((contDiff_multiPoleCutoff p N k).continuous.mul
        φ.continuous).aestronglyMeasurable.smul hF_meas)
      (hF_int.norm.const_mul Cφ) (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hm := multiPoleCutoff_mem_Icc p N k x
      have h1 : |multiPoleCutoff p N k x| ≤ 1 := by
        rw [abs_of_nonneg hm.1]
        exact hm.2
      have h2 : |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) x| ≤ Cφ := by
        simpa [Real.norm_eq_abs] using hCφ x
      calc |multiPoleCutoff p N k x| * |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) x| * ‖F_N x‖
          ≤ 1 * Cφ * ‖F_N x‖ := by gcongr
        _ = Cφ * ‖F_N x‖ := by ring
    · filter_upwards [hae_not] with x hxPN
      have hlim_eta : Filter.Tendsto (fun k ↦ multiPoleCutoff p N k x) Filter.atTop (𝓝 1) := by
        have heach : ∀ i ∈ Finset.range N,
            Filter.Tendsto (fun k ↦ logCapacityCutoff (p i) k x) Filter.atTop (𝓝 1) := by
          intro i hi
          have hne : x ≠ p i := fun hxeq ↦
            hxPN (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, hxeq.symm⟩))
          have hdist : 0 < ‖x - p i‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
          have h_exp : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-Real.exp (k : ℝ)))
              Filter.atTop (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_order.1 h_exp).2 ‖x - p i‖ hdist] with k hk
          exact (logCapacityCutoff_eq_one_of_notMem_ball k
            (by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hk.le)).symm
        simpa only [multiPoleCutoff_def, Finset.prod_const_one] using
          tendsto_finsetProd (Finset.range N) heach
      have hlim_mul : Filter.Tendsto (fun k ↦
          multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) Filter.atTop
          (𝓝 ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) := by
        simpa using hlim_eta.mul_const ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      exact (hlim_mul.smul_const (F_N x)).congr fun k ↦ rfl
  classical
  have hint_fd_global : Integrable ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator
      (fun x ↦ ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2)) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 (hfd_lp.integrable_norm_pow (by norm_num))
  let Du_Ω : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator
      (fderiv ℝ (prescribedSingularityApprox a p N))
  let Du_grad_φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ Du_Ω x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
  have hgrad_φ_contDiff : ContDiff ℝ ∞ (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    φ.contDiff.gradient_right (by simp)
  have hm_d : AEStronglyMeasurable Du_Ω volume := by
    have h0 : IntegrableOn (fderiv ℝ (prescribedSingularityApprox a p N)) Ω volume :=
      hfd_lp.integrable (by norm_num)
    exact ((integrable_indicator_iff Ω.isOpen.measurableSet).2 h0).aestronglyMeasurable
  have hDu_grad_φ_sq : Integrable (fun x ↦ ‖Du_grad_φ x‖ ^ 2) volume := by
    obtain ⟨Cg, hCg⟩ := hgrad_φ_contDiff.continuous.bounded_above_of_compact_support
      φ.hasCompactSupport.gradient
    have hm : AEStronglyMeasurable (fun x ↦ ‖Du_grad_φ x‖ ^ 2) volume := by
      have hm_app : AEStronglyMeasurable Du_grad_φ volume :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hm_d.prodMk hgrad_φ_contDiff.continuous.aestronglyMeasurable)
      exact (hm_app.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    refine (hint_fd_global.const_mul (Cg ^ 2)).mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · simp only [Du_grad_φ, Du_Ω, Set.indicator_of_mem hx]
      have h1 := (fderiv ℝ (prescribedSingularityApprox a p N) x).le_opNorm
        (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      have h2 := hCg x
      calc ‖fderiv ℝ (prescribedSingularityApprox a p N) x
              (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)‖ ^ 2
          ≤ (‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ *
              ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 *
              ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2 := by ring
        _ ≤ Cg ^ 2 * ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2 := by gcongr
    · simp [Du_grad_φ, Du_Ω, Set.indicator_of_notMem hx]
  let φ_Du : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • Du_Ω x
  have hφ_Du_sq : Integrable (fun x ↦ ‖φ_Du x‖ ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun x ↦ ‖φ_Du x‖ ^ 2) volume :=
      ((φ.continuous.aestronglyMeasurable.smul hm_d).norm.aemeasurable.pow_const
        2).aestronglyMeasurable
    refine (hint_fd_global.const_mul (Cφ ^ 2)).mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · simp only [φ_Du, Du_Ω, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs, mul_pow]
      gcongr
      simpa [Real.norm_eq_abs] using hCφ x
    · simp [φ_Du, Du_Ω, Set.indicator_of_notMem hx]
  have hgrad_η_sq : ∀ k, Integrable (fun x ↦ ‖∇ (multiPoleCutoff p N k) x‖ ^ 2) volume := by
    intro k
    refine (hint_sq_fderiv k).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hnorm : ‖∇ (multiPoleCutoff p N k) x‖ = ‖fderiv ℝ (multiPoleCutoff p N k) x‖ := by
      simpa [toDual_gradient] using
        ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map (∇ (multiPoleCutoff p N k) x)).symm
    rw [← hnorm]
  have hgrad_η_lim : Filter.Tendsto (fun k ↦ ∫ x, ‖∇ (multiPoleCutoff p N k) x‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    refine (tendsto_lintegral_fderiv_multiPoleCutoff p N).congr fun k ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hnorm : ‖∇ (multiPoleCutoff p N k) x‖ = ‖fderiv ℝ (multiPoleCutoff p N k) x‖ := by
      simpa [toDual_gradient] using
        ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map (∇ (multiPoleCutoff p N k) x)).symm
    rw [← hnorm]
  have hint_main_lhs : Integrable Du_grad_φ volume := by
    have hm : AEStronglyMeasurable Du_grad_φ volume :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hm_d.prodMk hgrad_φ_contDiff.continuous.aestronglyMeasurable)
    have hint1 : Integrable (fun x ↦ 1 + ‖Du_grad_φ x‖ ^ 2)
        (volume.restrict (tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ))) :=
      (integrableOn_const (C := (1 : ℝ)) φ.hasCompactSupport.isCompact.measure_lt_top.ne).add
        hDu_grad_φ_sq.integrableOn
    have hts : IntegrableOn Du_grad_φ (tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) volume := by
      refine hint1.mono' hm.restrict (Filter.Eventually.of_forall fun x ↦ ?_)
      nlinarith [sq_nonneg (‖Du_grad_φ x‖ - 1)]
    exact hts.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
      have hgrad0 : ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
        gradient_of_notMem_tsupport hx
      simp [Du_grad_φ, hgrad0]
  have hint_t1 : ∀ k, Integrable (fun x ↦ (1 - multiPoleCutoff p N k x) • Du_grad_φ x) volume := by
    intro k
    have hbd : ∀ x, ‖1 - multiPoleCutoff p N k x‖ ≤ 1 := fun x ↦ by
      obtain ⟨h0, h1⟩ := multiPoleCutoff_mem_Icc p N k x
      rw [Real.norm_of_nonneg (sub_nonneg.2 h1)]
      linarith
    exact hint_main_lhs.bdd_smul 1
      (continuous_const.sub (contDiff_multiPoleCutoff p N k).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall hbd)
  have hint_t2 : ∀ k, Integrable (fun x ↦ φ_Du x (∇ (multiPoleCutoff p N k) x)) volume := by
    intro k
    have hgrad_k_cont : Continuous (∇ (multiPoleCutoff p N k)) :=
      (contDiff_multiPoleCutoff p N k).continuous_gradient (by simp)
    have hm : AEStronglyMeasurable (fun x ↦ φ_Du x (∇ (multiPoleCutoff p N k) x)) volume :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((φ.continuous.aestronglyMeasurable.smul hm_d).prodMk hgrad_k_cont.aestronglyMeasurable)
    have hsum_int : Integrable
        (fun x ↦ ‖φ_Du x‖ ^ 2 + ‖∇ (multiPoleCutoff p N k) x‖ ^ 2) volume :=
      hφ_Du_sq.add (hgrad_η_sq k)
    refine hsum_int.mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 := (φ_Du x).le_opNorm (∇ (multiPoleCutoff p N k) x)
    nlinarith [sq_nonneg (‖φ_Du x‖ - ‖∇ (multiPoleCutoff p N k) x‖)]
  have hterm1_lhs : Filter.Tendsto (fun k ↦ ∫ x, (1 - multiPoleCutoff p N k x) • Du_grad_φ x)
      Filter.atTop (𝓝 0) :=
    tendsto_integral_mul_sq_zero_of_tendsto_sq_integral_zero hDu_grad_φ_sq hint_sq_one_sub
      hint_t1 (tendsto_lintegral_one_sub_multiPoleCutoff p N)
  have hterm2_lhs : Filter.Tendsto (fun k ↦ ∫ x, φ_Du x (∇ (multiPoleCutoff p N k) x))
      Filter.atTop (𝓝 0) := by
    have hnorm : Filter.Tendsto (fun k ↦ ‖∫ x, φ_Du x (∇ (multiPoleCutoff p N k) x)‖)
        Filter.atTop (𝓝 0) := by
      have h_pair : Filter.Tendsto (fun k ↦ ∫ x, ‖∇ (multiPoleCutoff p N k) x‖ • ‖φ_Du x‖)
          Filter.atTop (𝓝 0) := by
        refine tendsto_integral_mul_sq_zero_of_tendsto_sq_integral_zero
          (by simpa [Real.norm_eq_abs, sq_abs] using hφ_Du_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using hgrad_η_sq)
          (fun k ↦ ?_) (by simpa [Real.norm_eq_abs, sq_abs] using hgrad_η_lim)
        have hgrad_k_cont : Continuous (∇ (multiPoleCutoff p N k)) :=
          (contDiff_multiPoleCutoff p N k).continuous_gradient (by simp)
        have hm : AEStronglyMeasurable (fun x ↦ ‖∇ (multiPoleCutoff p N k) x‖ • ‖φ_Du x‖)
            volume :=
          (hgrad_k_cont.norm.aestronglyMeasurable).smul
            (φ.continuous.aestronglyMeasurable.smul hm_d).norm
        have hsum_int : Integrable
            (fun x ↦ ‖φ_Du x‖ ^ 2 + ‖∇ (multiPoleCutoff p N k) x‖ ^ 2) volume :=
          hφ_Du_sq.add (hgrad_η_sq k)
        refine hsum_int.mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
        change ‖‖∇ (multiPoleCutoff p N k) x‖ • ‖φ_Du x‖‖ ≤
          ‖φ_Du x‖ ^ 2 + ‖∇ (multiPoleCutoff p N k) x‖ ^ 2
        rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        nlinarith [sq_nonneg (‖φ_Du x‖ - ‖∇ (multiPoleCutoff p N k) x‖)]
      have hle_cs : ∀ k, ‖∫ x, φ_Du x (∇ (multiPoleCutoff p N k) x)‖ ≤
          ∫ x, ‖∇ (multiPoleCutoff p N k) x‖ • ‖φ_Du x‖ := fun k ↦ by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono (hint_t2 k).norm ?_ fun x ↦ ?_
        · have hgrad_k_cont : Continuous (∇ (multiPoleCutoff p N k)) :=
            (contDiff_multiPoleCutoff p N k).continuous_gradient (by simp)
          have hm : AEStronglyMeasurable (fun x ↦ ‖∇ (multiPoleCutoff p N k) x‖ • ‖φ_Du x‖)
              volume :=
            (hgrad_k_cont.norm.aestronglyMeasurable).smul
              (φ.continuous.aestronglyMeasurable.smul hm_d).norm
          refine (hφ_Du_sq.add (hgrad_η_sq k)).mono' hm (Filter.Eventually.of_forall fun y ↦ ?_)
          change ‖‖∇ (multiPoleCutoff p N k) y‖ • ‖φ_Du y‖‖ ≤
            ‖φ_Du y‖ ^ 2 + ‖∇ (multiPoleCutoff p N k) y‖ ^ 2
          rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          nlinarith [sq_nonneg (‖φ_Du y‖ - ‖∇ (multiPoleCutoff p N k) y‖)]
        · simpa [smul_eq_mul, mul_comm] using (φ_Du x).le_opNorm (∇ (multiPoleCutoff p N k) x)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle_cs h_pair
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  have hlhs_lim : Filter.Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (prescribedSingularityApprox a p N) x
          (∇ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) x))
      Filter.atTop
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (prescribedSingularityApprox a p N) x
          (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x))) := by
    have heq_main : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (prescribedSingularityApprox a p N) x
          (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) = ∫ x, Du_grad_φ x := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) <;>
        simp [Du_grad_φ, Du_Ω, hx]
    have heq_k : ∀ k, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (prescribedSingularityApprox a p N) x
          (∇ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) x) =
        (∫ x, Du_grad_φ x) - (∫ x, (1 - multiPoleCutoff p N k x) • Du_grad_φ x) +
          (∫ x, φ_Du x (∇ (multiPoleCutoff p N k) x)) := by
      intro k
      calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              fderiv ℝ (prescribedSingularityApprox a p N) x
                (∇ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) x)
          = ∫ x, (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun x ↦
              fderiv ℝ (prescribedSingularityApprox a p N) x
                (∇ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) x))
              x := (integral_indicator Ω.isOpen.measurableSet).symm
        _ = ∫ x, (Du_grad_φ x - (1 - multiPoleCutoff p N k x) • Du_grad_φ x) +
              φ_Du x (∇ (multiPoleCutoff p N k) x) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
            · have hgrad_eq := gradient_mul_eq
                ((contDiff_multiPoleCutoff p N k).differentiable (by simp) x)
                (φ.contDiff.differentiable (by simp) x)
              simp only [Set.indicator_of_mem hx, hgrad_eq, map_add, map_smul]
              simp only [Du_grad_φ, φ_Du, Du_Ω, Set.indicator_of_mem hx, smul_apply]
              congr 1
              rw [sub_smul, one_smul, sub_sub_cancel]
            · have hgrad0 : ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
                gradient_of_notMem_tsupport (fun hmem ↦ hx (φ.tsupport_subset hmem))
              simp [hx, Du_grad_φ, φ_Du, Du_Ω, hgrad0]
        _ = (∫ x, Du_grad_φ x - (1 - multiPoleCutoff p N k x) • Du_grad_φ x) +
            ∫ x, φ_Du x (∇ (multiPoleCutoff p N k) x) :=
            integral_add (hint_main_lhs.sub (hint_t1 k)) (hint_t2 k)
        _ = (∫ x, Du_grad_φ x) - (∫ x, (1 - multiPoleCutoff p N k x) • Du_grad_φ x) +
            ∫ x, φ_Du x (∇ (multiPoleCutoff p N k) x) := by
            rw [integral_sub hint_main_lhs (hint_t1 k)]
    rw [heq_main]
    have hcomb := ((tendsto_const_nhds (x := ∫ x, Du_grad_φ x)).sub hterm1_lhs).add hterm2_lhs
    simpa only [sub_zero, add_zero] using hcomb.congr fun k ↦ (heq_k k).symm
  have heq_k_pde : ∀ k,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ (prescribedSingularityApprox a p N) x
            (∇ (fun y ↦ multiPoleCutoff p N k y * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (multiPoleCutoff p N k x * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) • F_N x := by
    intro k
    obtain ⟨χφ, hχφ⟩ := hmk k φ
    have hgreen := integral_fderiv_grad_eq_of_contDiffOn_of_laplacian_eq
      (hcs.of_le (by simp))
      (fun x hx ↦ laplacian_prescribedSingularityApprox hN hr ha hp hx) χφ
    rw [setIntegral_congr_set hae_set, setIntegral_congr_set hae_set]
    simpa only [hχφ] using hgreen
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (heq_k_pde k).symm)

/-- Weak Fréchet differentiability of `prescribedSingularityApprox a p N` on `B(0, r)`. -/
theorem hasWeakFDerivOn_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1)
    (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    HasWeakFDerivOn volume Ω (prescribedSingularityApprox a p N)
      (fderiv ℝ (prescribedSingularityApprox a p N)) :=
  (isWeakFrehseSolution_prescribedSingularityApprox hr0 hr ha hp).hasWeakFDerivOn

/-- Frehse's 1973 origin-singular map `frehseMap` satisfies `IsWeakFrehseSolution` on `B(0, e⁻¹)`
with weak Fréchet derivative `fderiv ℝ frehseMap`. -/
theorem isWeakFrehseSolution_frehseMap :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball 0 (Real.exp (-1)), Metric.isOpen_ball⟩
    IsWeakFrehseSolution Ω frehseMap (fderiv ℝ frehseMap) := by
  intro Ω
  have h := isWeakFrehseSolution_prescribedSingularityApprox
    (a := fun _ ↦ 1) (p := fun _ ↦ 0) (N := 1) (r := Real.exp (-1))
    (Real.exp_pos (-1)) two_mul_exp_neg_one_lt_one (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ Metric.mem_ball_self (Real.exp_pos (-1)))
  simpa only [prescribedSingularityApprox_one_zero] using h

/-! ### Passage to the limit `N → ∞`: weak differentiability and weak PDE -/

/-- When `0 < r`, `2 * r < 1`, `∀ i, 0 < a i`, `∀ i, p i ∈ B(0, r)`, `∑ a_i^(1/2) < ∞`, and
`∑ a_i^(1/3) < ∞`, `prescribedSingularitySol a p` admits weak Fréchet derivative
`prescribedSingularityFDeriv a p` on `B(0, r)` (`HasWeakFDerivOn`). -/
theorem hasWeakFDerivOn_prescribedSingularitySol {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ))
    (ha3 : Summable fun i ↦ a i ^ (1 / 3 : ℝ)) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    HasWeakFDerivOn volume Ω (prescribedSingularitySol a p) (prescribedSingularityFDeriv a p) := by
  intro Ω
  have hu_lp := (memLp_prescribedSingularitySol hr0 hr ha hp ha2).1
  have hdu_lp := memLp_prescribedSingularityFDeriv hr0 hr ha hp ha2 ha3
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simp [Ω, measure_ball_lt_top]⟩
  have hu_loc : LocallyIntegrableOn (prescribedSingularitySol a p) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hu_lp.integrable (by norm_num)).locallyIntegrable
  have hdu_loc_base : LocallyIntegrableOn (prescribedSingularityFDeriv a p) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hdu_lp.integrable (by norm_num)).locallyIntegrable
  have hdu_loc : ∀ v : EuclideanSpace ℝ (Fin 2),
      LocallyIntegrableOn (fun x ↦ prescribedSingularityFDeriv a p x v) Ω volume :=
    fun v ↦ ContinuousLinearMap.locallyIntegrableOn_comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v) hdu_loc_base
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub hu_loc hdu_loc
    (fun N ↦ hasWeakFDerivOn_prescribedSingularityApprox hr0 hr (fun i _ ↦ ha i) (fun i _ ↦ hp i))
    (tendsto_lintegral_enorm_sub_prescribedSingularityApprox hr0 hr ha hp ha2)
    (tendsto_lintegral_enorm_sub_fderiv_prescribedSingularityApprox hr0 hr ha hp ha2 ha3).2

/-- When `0 < r`, `2 * r < 1`, `∀ i, 0 < a i`, `∀ i, p i ∈ B(0, r)`, `∑ a_i^(1/2) < ∞`, and
`∑ a_i^(1/3) < ∞`, `prescribedSingularitySol a p` satisfies `IsWeakFrehseSolution` on `B(0, r)`
with weak Fréchet derivative `prescribedSingularityFDeriv a p`. -/
theorem isWeakFrehseSolution_prescribedSingularitySol {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1)
    (ha : ∀ i, 0 < a i) (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ))
    (ha3 : Summable fun i ↦ a i ^ (1 / 3 : ℝ)) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    IsWeakFrehseSolution Ω (prescribedSingularitySol a p) (prescribedSingularityFDeriv a p) := by
  intro Ω
  have hw := hasWeakFDerivOn_prescribedSingularitySol hr0 hr ha hp ha2 ha3
  have hu_lp := (memLp_prescribedSingularitySol hr0 hr ha hp ha2).1
  have hdu_lp := memLp_prescribedSingularityFDeriv hr0 hr ha hp ha2 ha3
  refine (isWeakFrehseSolution_iff).2 ⟨hw, hu_lp, hdu_lp, fun φ ↦ ?_⟩
  have hweakN : ∀ N,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ (prescribedSingularityApprox a p N) x
            (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (prescribedSingularityApprox a p N x)
              (fderiv ℝ (prescribedSingularityApprox a p N) x) :=
    fun N ↦ (isWeakFrehseSolution_prescribedSingularityApprox hr0 hr
      (fun i _ ↦ ha i) (fun i _ ↦ hp i)).integral_deriv_grad_eq φ
  have hgrad_φ_contDiff : ContDiff ℝ ∞ (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    φ.contDiff.gradient_right (by simp)
  obtain ⟨Cg, hCg⟩ := hgrad_φ_contDiff.continuous.bounded_above_of_compact_support
    φ.hasCompactSupport.gradient
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hdom_phi := integrableOn_sobolevDominator hr0 hr ha hp ha3
  have hae_le_phi := ae_sq_hilbertSchmidtNorm_fderiv_approx_le_sobolevDominator hr0 hr ha hp ha2 ha3
  have hae_u := ae_tendsto_prescribedSingularityApprox hr0 hr ha hp ha2
  obtain ⟨_, hlim_fd⟩ := ae_tendsto_fderiv_prescribedSingularityApprox hr0 hr ha hp ha2
  have hae_u_meas : ∀ N, AEStronglyMeasurable (prescribedSingularityApprox a p N)
      (volume.restrict Ω) := fun N ↦
    (isWeakFrehseSolution_prescribedSingularityApprox hr0 hr
      (fun i _ ↦ ha i) (fun i _ ↦ hp i)).memLp.aestronglyMeasurable
  have hae_fd_meas : ∀ N, AEStronglyMeasurable (fderiv ℝ (prescribedSingularityApprox a p N))
      (volume.restrict Ω) := fun N ↦
    (isWeakFrehseSolution_prescribedSingularityApprox hr0 hr
      (fun i _ ↦ ha i) (fun i _ ↦ hp i)).memLp_deriv.aestronglyMeasurable
  have hlhs : Filter.Tendsto (fun N ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        fderiv ℝ (prescribedSingularityApprox a p N) x
          (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) Filter.atTop
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        prescribedSingularityFDeriv a p x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x))) := by
    let g_dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Cg * (1 + sobolevDominator a p r x)
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
    have hdom_int : Integrable g_dom (volume.restrict Ω) :=
      ((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add hdom_phi).const_mul Cg
    refine tendsto_integral_of_dominated_convergence g_dom (fun N ↦ ?_) hdom_int (fun N ↦ ?_) ?_
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hae_fd_meas N).prodMk hgrad_φ_contDiff.continuous.aestronglyMeasurable)
    · rcases eq_or_ne N 0 with rfl | hN
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxB
        have hzero : prescribedSingularityApprox a p 0 = fun _ ↦ WithLp.toLp 2 ![0, 1] := by
          funext y; ext i; fin_cases i <;> simp
        rw [hzero, fderiv_const_apply, zero_apply, norm_zero]
        exact mul_nonneg hCg0 (add_nonneg zero_le_one (sobolevDominator_nonneg hr ha hp hxB))
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hae_le_phi] with x hxB hle
        have h1 := (fderiv ℝ (prescribedSingularityApprox a p N) x).le_opNorm
          (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        have hnorm_fd : ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2 ≤
            sobolevDominator a p r x :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_hilbertSchmidtNorm_plane _) 2).trans
            (hle N (Nat.pos_of_ne_zero hN))
        have hlin : ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ≤
            1 + sobolevDominator a p r x := by
          nlinarith [sq_nonneg (‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ - 1)]
        calc ‖fderiv ℝ (prescribedSingularityApprox a p N) x
                (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)‖
            ≤ ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ *
                ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ := h1
          _ ≤ (1 + sobolevDominator a p r x) * Cg :=
              mul_le_mul hlin (hCg x) (norm_nonneg _)
                (add_nonneg zero_le_one (sobolevDominator_nonneg hr ha hp hxB))
          _ = g_dom x := mul_comm _ _
    · filter_upwards [hlim_fd] with x hx
      have hp_tend : Filter.Tendsto (fun N ↦ (fderiv ℝ (prescribedSingularityApprox a p N) x,
          ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) Filter.atTop
          (𝓝 (prescribedSingularityFDeriv a p x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) :=
        hx.prodMk_nhds tendsto_const_nhds
      exact isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp hp_tend
  have hrhs : Filter.Tendsto (fun N ↦ -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          frehseNonlinearity (prescribedSingularityApprox a p N x)
            (fderiv ℝ (prescribedSingularityApprox a p N) x)) Filter.atTop
      (𝓝 (-∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
          frehseNonlinearity (prescribedSingularitySol a p x)
            (prescribedSingularityFDeriv a p x))) := by
    have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
    refine Filter.Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * Cφ * sobolevDominator a p r x)
      (fun N ↦ ?_) ((hdom_phi.const_mul _)) (fun N ↦ ?_) ?_
    · exact φ.continuous.aestronglyMeasurable.smul
        (continuous_frehseNonlinearity.comp_aestronglyMeasurable₂
          (hae_u_meas N) (hae_fd_meas N))
    · rcases eq_or_ne N 0 with rfl | hN
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxB
        have hzero : prescribedSingularityApprox a p 0 = fun _ ↦ WithLp.toLp 2 ![0, 1] := by
          funext y; ext i; fin_cases i <;> simp
        rw [hzero, fderiv_const_apply, show (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
            EuclideanSpace ℝ (Fin 2)) = 0 from rfl, frehseNonlinearity_zero_right, smul_zero,
          norm_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hCφ0) (sobolevDominator_nonneg hr ha hp hxB)
      · filter_upwards [hae_le_phi] with x hle
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) x| ≤ Cφ := by
          simpa [Real.norm_eq_abs] using hCφ x
        have h2 := (norm_frehseNonlinearity_le_two_mul
          (prescribedSingularityApprox a p N x)
          (fderiv ℝ (prescribedSingularityApprox a p N) x)).trans
          (mul_le_mul_of_nonneg_left (hle N (Nat.pos_of_ne_zero hN)) (by norm_num))
        calc |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) x| *
                ‖frehseNonlinearity (prescribedSingularityApprox a p N x)
                  (fderiv ℝ (prescribedSingularityApprox a p N) x)‖
            ≤ Cφ * (2 * sobolevDominator a p r x) :=
              mul_le_mul h1 h2 (norm_nonneg _) hCφ0
          _ = 2 * Cφ * sobolevDominator a p r x := by ring
    · filter_upwards [hae_u, hlim_fd] with x hux hfx
      exact (tendsto_const_nhds.smul
        (continuous_frehseNonlinearity.continuousAt.tendsto.comp (hux.prodMk_nhds hfx)))
  exact tendsto_nhds_unique hlhs (hrhs.congr fun N ↦ (hweakN N).symm)

/-- For any geometric ratio `0 < q < 1`, radius `0 < r` with `2 * r < 1`, and pole sequence
`p : ℕ → EuclideanSpace ℝ (Fin 2)` in `B(0, r)`, `prescribedSingularitySol (fun i ↦ q ^ i) p`
satisfies `IsWeakFrehseSolution` on `B(0, r)` with weak Fréchet derivative
`prescribedSingularityFDeriv (fun i ↦ q ^ i) p`. -/
theorem isWeakFrehseSolution_prescribedSingularitySol_geometric {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    IsWeakFrehseSolution Ω (prescribedSingularitySol (fun i ↦ q ^ i) p)
      (prescribedSingularityFDeriv (fun i ↦ q ^ i) p) := by
  have ha : ∀ i, 0 < q ^ i := fun i ↦ pow_pos hq0 i
  have ha2 : Summable fun i : ℕ ↦ (q ^ i) ^ (1 / 2 : ℝ) := by
    have hq2 : q ^ (1 / 2 : ℝ) < 1 := by
      simpa using Real.rpow_lt_one hq0.le hq1 (by norm_num : (0 : ℝ) < 1 / 2)
    have hgeom := summable_geometric_of_lt_one (Real.rpow_nonneg hq0.le _) hq2
    refine hgeom.congr fun i ↦ ?_
    rw [← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) i, ← Real.rpow_mul hq0.le,
      ← Real.rpow_natCast q i, ← Real.rpow_mul hq0.le, mul_comm]
  have ha3 : Summable fun i : ℕ ↦ (q ^ i) ^ (1 / 3 : ℝ) := by
    have hq3 : q ^ (1 / 3 : ℝ) < 1 := by
      simpa using Real.rpow_lt_one hq0.le hq1 (by norm_num : (0 : ℝ) < 1 / 3)
    have hgeom := summable_geometric_of_lt_one (Real.rpow_nonneg hq0.le _) hq3
    refine hgeom.congr fun i ↦ ?_
    rw [← Real.rpow_natCast (q ^ (1 / 3 : ℝ)) i, ← Real.rpow_mul hq0.le,
      ← Real.rpow_natCast q i, ← Real.rpow_mul hq0.le, mul_comm]
  exact isWeakFrehseSolution_prescribedSingularitySol hr0 hr ha hp ha2 ha3

end Papers.arxiv_2402_09224
