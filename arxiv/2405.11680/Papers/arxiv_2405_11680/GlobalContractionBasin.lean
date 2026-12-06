module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.GlobalContraction

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponential Contraction, Continuity, and Global Basins (`arXiv:2405.11680v1`)

This module formalizes almost-sure exponential decay of the fiber width $X_{\beta,\sigma,n}$ on
$\tilde{\mathrm{D}}_{\lambda < 0}$ (**Proposition 13**, `prop:App_expconv`), joint continuity of
$a_{\beta,\sigma}$ on $\mathfrak{S}$, support containment
$\Pi_{\beta,\sigma}(\Theta_{\beta,\sigma}) \subseteq \mathcal{A}_{\beta,\sigma}$, weak
continuity of $\mu_{\beta,\sigma}$ and continuity of $\lambda_{\beta,\sigma}(\mu_{\beta,\sigma})$
on $\tilde{\mathrm{D}}$ (Appendix A.18, `sec:App_ctsD`), and the global attraction and
physical-measure theorems on $\tilde{\mathrm{D}}_{\lambda < 0}$ (**Corollaries 15–16** and
**Proposition 17**, `sec:App_BasinD`) from Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `ae_exponential_decay_fiberWidth_of_regionTildeDNeg`,
  `ae_tendsto_fiberWidth_zero_of_regionTildeDNeg`: **Proposition 13 (`prop:App_expconv`)**.
* `globalGraphDomain`, `continuousAt_globalGraph_of_mem_thetaSingletonSet`,
  `continuousOn_globalGraph`, `continuousOn_globalMap`,
  `globalMap_image_thetaSingletonSet_subset_globalAttr`, `continuousOn_globalMeasure`,
  `fiberLE_globalMeasure_eq`, `continuousOn_fiberLE_globalMeasure`: Appendix A.18 (`sec:App_ctsD`).
* `globalGraph_thetaShift`, `thetaShift_mapsTo_thetaSingletonSet`,
  `globalGraph_thetaShift_iterate`: shift invariance of $\Theta_{\beta,\sigma}$ and iterated
  invariant-graph identity (`eq:App_a-inv`).
* `exists_fullMeasure_thetaSingletonSet_tendsto_globalGraph`:
  **Corollary 15 (`cor:App_attrinv`)**.
* `exists_fullMeasure_basinOfAttraction_globalAttr`,
  `volume_prod_compl_basinOfAttraction_globalAttr_eq_zero`: **Corollary 16 (`cor:App_Dbasin`)**.
* `exists_fullMeasure_measureBasin_globalMeasure`,
  `volume_prod_compl_measureBasin_globalMeasure_eq_zero`, `isPhysicalMeasure_globalMeasure`:
  **Proposition 17 (`prop:App_physD`)** and physicality of $\mu_{\beta,\sigma}$ on
  $\tilde{\mathrm{D}}_{\lambda < 0}$.

## Source correspondence

* Section 3.1 (p. 10, lines 367–380) and Appendices A.17–A.19 (`prop:App_expconv`, `sec:App_ctsD`,
  `sec:App_BasinD`, pp. 26–27, lines 1163–1194 and 1208–1253).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 1: Almost-sure exponential contraction on $\tilde{\mathrm{D}}_{\lambda < 0}$
(`prop:App_expconv`, lines 1163–1194) -/

private lemma extFiberIterPos_add (α β σ : ℝ) (θ : Circle2Pi) (m : ℕ) :
    ∀ (n : ℕ) (x : EReal), extFiberIterPos α β σ θ (m + n) x =
      fiberIter α β σ (triplingMap^[m + 1] θ) n (extFiberIterPos α β σ θ m x)
  | 0, _ => by rw [add_zero, fiberIter_zero]
  | k + 1, x => by
    rw [← add_assoc, extFiberIterPos_succ, extFiberIterPos_add α β σ θ m k x, fiberIter_succ,
      ← iterate_add_apply, show k + (m + 1) = m + k + 1 by omega]

private noncomputable def derivProd (α β σ : ℝ) (n : ℕ) (p : ℝ × Circle2Pi) : ℝ :=
  ∏ k ∈ Finset.range n, fiberDeriv α (fiberIter α β σ p.2 k p.1)

private lemma derivProd_pos {α : ℝ} (hα : 0 < α) (β σ : ℝ) (n : ℕ) (p : ℝ × Circle2Pi) :
    0 < derivProd α β σ n p :=
  Finset.prod_pos fun _ _ ↦ fiberDeriv_pos hα _

private lemma measurable_derivProd (α β σ : ℝ) (n : ℕ) : Measurable (derivProd α β σ n) :=
  Finset.measurable_prod _ fun k _ ↦
    ((continuous_fiberDeriv α).comp (continuous_fiberIter α β σ k)).measurable

private lemma exists_pesin_prefactor {u : ℕ → ℝ} (hu_nn : ∀ n : ℕ, 0 ≤ u n) {γ : ℝ} (hγ : 0 < γ)
    (hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (u N)) atTop (𝓝 (-2 * γ)))
    (hu_pos : ∀ n : ℕ, 0 < u n) :
    ∃ m : ℕ, ∀ n : ℕ, u n ≤ (m + 1 : ℝ) * Real.exp (-γ * n) := by
  have hev := (tendsto_order.mp hlim).2 (-γ) (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let M : ℝ := ∑ n ∈ Finset.range (max N₀ 1), u n * Real.exp (γ * n)
  obtain ⟨m, hm⟩ := exists_nat_ge M
  refine ⟨m, fun n ↦ ?_⟩
  rcases lt_or_ge n (max N₀ 1) with hlt | hge
  · have hle_sum : u n * Real.exp (γ * n) ≤ M :=
      Finset.single_le_sum (f := fun j : ℕ ↦ u j * Real.exp (γ * j))
        (fun j _ ↦ mul_nonneg (hu_nn j) (Real.exp_nonneg _)) (Finset.mem_range.mpr hlt)
    have hterm_le : u n * Real.exp (γ * n) ≤ (m + 1 : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hterm_le (Real.exp_nonneg (-γ * n))
    rwa [mul_assoc, ← Real.exp_add, show γ * (n : ℝ) + -γ * (n : ℝ) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hge)
    have hlt_n := hN₀ n ((le_max_left N₀ 1).trans hge)
    rw [inv_mul_lt_iff₀ hn_pos, mul_comm (n : ℝ) (-γ)] at hlt_n
    have hexp_le : u n ≤ Real.exp (-γ * n) :=
      (Real.log_le_iff_le_exp (hu_pos n)).mp hlt_n.le
    exact hexp_le.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith))

/-- Elementary 1D Pesin local stable interval estimate for `fiberIter` via the Mean Value Theorem
and $1$-Lipschitzness of $\ln f'$. -/
private lemma local_stable_interval_bound {α β σ : ℝ} (hα : 1 < α) {γ K₀ δ₁ : ℝ}
    (hγ : 0 < γ) (hK₀ : 1 ≤ K₀) (hδ₁ : 0 < δ₁)
    (hδ₁_small : 4 * K₀ * δ₁ ≤ Real.log 2 * (1 - Real.exp (-γ)))
    {x : ℝ} {θ : Circle2Pi}
    (hS : ∀ n : ℕ, derivProd α β σ n (x, θ) ≤ K₀ * Real.exp (-γ * n)) :
    ∀ n : ℕ, fiberIter α β σ θ n (x + δ₁) - fiberIter α β σ θ n (x - δ₁) ≤
      4 * K₀ * δ₁ * Real.exp (-γ * n) := by
  have hα0 : 0 < α := by linarith
  have h1r : 0 < 1 - Real.exp (-γ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp only [fiberIter_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; nlinarith
    · have hab : x - δ₁ < x + δ₁ := by linarith
      have hd : ∀ y ∈ Set.Icc (x - δ₁) (x + δ₁),
          HasDerivAt (fun z : ℝ ↦ fiberIter α β σ θ (m + 1) z)
            (derivProd α β σ (m + 1) (y, θ)) y :=
        fun y _ ↦ hasDerivAt_fiberIter α β σ θ (m + 1) y
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun z : ℝ ↦ fiberIter α β σ θ (m + 1) z)
        (fun z : ℝ ↦ derivProd α β σ (m + 1) (z, θ))
        hab (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy ↦ hd y ⟨hy.1.le, hy.2.le⟩)
      have hlip_step (k : ℕ) :
          Real.log (fiberDeriv α (fiberIter α β σ θ k c)) ≤
            Real.log (fiberDeriv α (fiberIter α β σ θ k x)) +
              (fiberIter α β σ θ k (x + δ₁) - fiberIter α β σ θ k (x - δ₁)) := by
        have hlip := (lipschitzWith_log_fiberDeriv hα).dist_le_mul
          (fiberIter α β σ θ k c) (fiberIter α β σ θ k x)
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
        have hc_lo := monotone_fiberIter hα0 β σ θ k hc_mem.1.le
        have hc_hi := monotone_fiberIter hα0 β σ θ k hc_mem.2.le
        have hx_lo := monotone_fiberIter hα0 β σ θ k (by linarith : x - δ₁ ≤ x)
        have hx_hi := monotone_fiberIter hα0 β σ θ k (by linarith : x ≤ x + δ₁)
        have habs_cx : |fiberIter α β σ θ k c - fiberIter α β σ θ k x| ≤
            fiberIter α β σ θ k (x + δ₁) - fiberIter α β σ θ k (x - δ₁) :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        linarith [(le_abs_self _).trans hlip]
      have hsum_diff : ∑ k ∈ Finset.range (m + 1),
          (fiberIter α β σ θ k (x + δ₁) - fiberIter α β σ θ k (x - δ₁)) ≤ Real.log 2 := by
        have hgeom_le : ∑ k ∈ Finset.range (m + 1),
            (fiberIter α β σ θ k (x + δ₁) - fiberIter α β σ θ k (x - δ₁)) ≤
              4 * K₀ * δ₁ * ∑ k ∈ Finset.range (m + 1), (Real.exp (-γ)) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hik := ih k (Finset.mem_range.mp hk)
          rwa [mul_comm (-γ) (k : ℝ), Real.exp_nat_mul] at hik
        have hmul_le : (4 * K₀ * δ₁ * ∑ k ∈ Finset.range (m + 1), (Real.exp (-γ)) ^ k) *
            (1 - Real.exp (-γ)) ≤ Real.log 2 * (1 - Real.exp (-γ)) := by
          rw [mul_assoc, geom_sum_mul_neg]
          have hpow_nn : 0 ≤ (Real.exp (-γ)) ^ (m + 1) := pow_nonneg (Real.exp_nonneg _) _
          exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans hδ₁_small
        exact hgeom_le.trans (le_of_mul_le_mul_right hmul_le h1r)
      let Pc : ℝ := derivProd α β σ (m + 1) (c, θ)
      let Px : ℝ := derivProd α β σ (m + 1) (x, θ)
      have hPc_pos : 0 < Pc := derivProd_pos hα0 β σ (m + 1) (c, θ)
      have hPx_pos : 0 < Px := derivProd_pos hα0 β σ (m + 1) (x, θ)
      have hlog_le : Real.log Pc ≤ Real.log (Px * 2) := by
        rw [Real.log_mul hPx_pos.ne' two_ne_zero]
        dsimp only [Pc, Px, derivProd]
        rw [Real.log_prod (fun k _ ↦ (fiberDeriv_pos hα0 _).ne'),
          Real.log_prod (fun k _ ↦ (fiberDeriv_pos hα0 _).ne')]
        calc ∑ k ∈ Finset.range (m + 1), Real.log (fiberDeriv α (fiberIter α β σ θ k c))
            ≤ ∑ k ∈ Finset.range (m + 1), (Real.log (fiberDeriv α (fiberIter α β σ θ k x)) +
                (fiberIter α β σ θ k (x + δ₁) - fiberIter α β σ θ k (x - δ₁))) :=
              Finset.sum_le_sum fun k _ ↦ hlip_step k
          _ = (∑ k ∈ Finset.range (m + 1), Real.log (fiberDeriv α (fiberIter α β σ θ k x))) +
                ∑ k ∈ Finset.range (m + 1),
                  (fiberIter α β σ θ k (x + δ₁) - fiberIter α β σ θ k (x - δ₁)) :=
              Finset.sum_add_distrib
          _ ≤ (∑ k ∈ Finset.range (m + 1), Real.log (fiberDeriv α (fiberIter α β σ θ k x))) +
                Real.log 2 := add_le_add_right hsum_diff _
      have hPc_le : Pc ≤ K₀ * Real.exp (-γ * (m + 1 : ℕ)) * 2 :=
        ((Real.log_le_log_iff hPc_pos (mul_pos hPx_pos two_pos)).mp hlog_le).trans
          (mul_le_mul_of_nonneg_right (hS (m + 1)) zero_le_two)
      have hslope_eq : fiberIter α β σ θ (m + 1) (x + δ₁) - fiberIter α β σ θ (m + 1) (x - δ₁) =
          Pc * (2 * δ₁) := by
        have h2δ : (x + δ₁) - (x - δ₁) = 2 * δ₁ := by ring
        have hdiv : Pc = (fiberIter α β σ θ (m + 1) (x + δ₁) -
            fiberIter α β σ θ (m + 1) (x - δ₁)) / (2 * δ₁) := by
          simpa only [h2δ] using hc_eq
        exact ((eq_div_iff (by positivity : (2 * δ₁) ≠ 0)).mp hdiv).symm
      rw [hslope_eq]
      calc Pc * (2 * δ₁) ≤ (K₀ * Real.exp (-γ * (m + 1 : ℕ)) * 2) * (2 * δ₁) :=
            mul_le_mul_of_nonneg_right hPc_le (by positivity)
        _ = 4 * K₀ * δ₁ * Real.exp (-γ * (m + 1 : ℕ)) := by ring

/-- Extraction of a positive-measure Pesin block $S \subseteq \mathbb{R} \times \mathbb{S}^1$ with
uniform prefactor $K_0 \ge 1$ for $(\beta, \sigma) \in \tilde{\mathrm{D}}_{\lambda < 0}$. -/
private lemma exists_pesinSet_pos_measure {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ∃ (K₀ : ℝ) (S : Set (ℝ × Circle2Pi)), 1 ≤ K₀ ∧ MeasurableSet S ∧
      0 < (globalMeasure α β σ : Measure (ℝ × Circle2Pi)) S ∧
      ∀ p ∈ S, ∀ n : ℕ, derivProd α β σ n p ≤
        K₀ * Real.exp (-(-fiberLE α (globalMeasure α β σ) / 2) * n) := by
  let μ : Measure (ℝ × Circle2Pi) := globalMeasure α β σ
  have hLE : fiberLE α μ < 0 := (mem_regionTildeDNeg_iff.mp hp).2
  let γ : ℝ := -fiberLE α μ / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have h2γ : fiberLE α μ = -2 * γ := by dsimp [γ]; ring
  let Snat (m : ℕ) : Set (ℝ × Circle2Pi) :=
    {p | ∀ n : ℕ, derivProd α β σ n p ≤ (m + 1 : ℝ) * Real.exp (-γ * n)}
  have hS_meas (m : ℕ) : MeasurableSet (Snat m) := by
    rw [show Snat m = ⋂ n : ℕ, {p : ℝ × Circle2Pi |
        derivProd α β σ n p ≤ (m + 1 : ℝ) * Real.exp (-γ * n)} from
        Set.ext fun _ ↦ by simp [Snat]]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le (measurable_derivProd α β σ n)
      measurable_const
  have hae_union : ∀ᵐ p : ℝ × Circle2Pi ∂μ, p ∈ ⋃ m : ℕ, Snat m := by
    filter_upwards [ae_tendsto_deriv_fiberIter_eq_fiberLE hα (ergodic_globalMeasure hα β σ)]
      with p hp_lim
    rw [h2γ] at hp_lim
    obtain ⟨m, hm⟩ := exists_pesin_prefactor (fun n ↦ (derivProd_pos hα β σ n p).le) hγ hp_lim
      (fun n ↦ derivProd_pos hα β σ n p)
    exact mem_iUnion.mpr ⟨m, hm⟩
  have hpos_union : μ (⋃ m : ℕ, Snat m) ≠ 0 := by
    have hcomp0 : μ (⋃ m : ℕ, Snat m)ᶜ = 0 := ae_iff.mp hae_union
    rw [← compl_compl (⋃ m : ℕ, Snat m),
      measure_compl (MeasurableSet.iUnion hS_meas).compl (measure_ne_top _ _),
      hcomp0, measure_univ, tsub_zero]
    exact one_ne_zero
  have hex_m : ∃ m : ℕ, 0 < μ (Snat m) := by
    by_contra hall; push Not at hall
    exact hpos_union (measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hall m))
  obtain ⟨m, hm_pos⟩ := hex_m
  exact ⟨(m + 1 : ℝ), Snat m, by linarith [Nat.cast_nonneg (α := ℝ) m], hS_meas m, hm_pos,
    fun p hpS n ↦ hpS n⟩

/-- **Proposition 13 (`prop:App_expconv`)**: for $\alpha > 1$ and
$(\beta, \sigma) \in \tilde{\mathrm{D}}_{\lambda < 0}$, there exists $r \in (0, 1)$ such that for
$\mathbb{P}$-almost every $\theta \in \mathbb{S}^1$, $X_{\beta,\sigma,n+1}(\theta) \le C r^n$ for
some $C > 0$ and all $n \ge 0$. -/
theorem ae_exponential_decay_fiberWidth_of_regionTildeDNeg {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ θ : Circle2Pi ∂circleProbMeasure,
      ∃ C > 0, ∀ n : ℕ, fiberWidth α β σ n θ ≤ C * r ^ n := by
  have hα0 : 0 < α := by linarith
  have hpD : (β, σ) ∈ regionTildeD α := regionTildeDNeg_subset_regionTildeD α hp
  let μ : Measure (ℝ × Circle2Pi) := globalMeasure α β σ
  let γ : ℝ := -fiberLE α μ / 2
  have hγ : 0 < γ := by have := (mem_regionTildeDNeg_iff.mp hp).2; dsimp [γ, μ]; linarith
  let r : ℝ := Real.exp (-γ)
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  obtain ⟨K₀, S, hK₀, hS_meas, hS_pos, hS_bound⟩ := exists_pesinSet_pos_measure hα0 hp
  let δ₁ : ℝ := Real.log 2 * (1 - r) / (8 * K₀)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_mem.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ₁_pos : 0 < δ₁ := div_pos (mul_pos hlog2 h1r) (by positivity)
  have hδ₁_small : 4 * K₀ * δ₁ ≤ Real.log 2 * (1 - r) := by
    have hK₀_ne : K₀ ≠ 0 := by linarith
    have heq : 4 * K₀ * δ₁ = Real.log 2 * (1 - r) / 2 := by dsimp [δ₁]; field_simp [hK₀_ne]; ring
    linarith [mul_pos hlog2 h1r]
  let indS : ℝ × Circle2Pi → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  let cS : ℝ := (μ S).toReal
  have hcS_pos : 0 < cS := ENNReal.toReal_pos hS_pos.ne' (measure_ne_top _ _)
  have hint_indS : Integrable indS μ :=
    (integrable_indicator_iff hS_meas).mpr (integrableOn_const (measure_ne_top _ _))
  have hint_eq : ∫ p, indS p ∂μ = cS := by
    dsimp [indS, cS]; rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]; rfl
  have hae_Z : ∀ᵐ p : ℝ × Circle2Pi ∂μ, Tendsto (fun N : ℕ ↦
      (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), indS ((skewMap α β σ)^[n + 1] p))
      atTop (𝓝 cS) := by
    filter_upwards [(ergodic_globalMeasure hα0 β σ).ae_tendsto_birkhoffAverage_integral hint_indS]
      with p hp_birk
    have hp0 : Tendsto (fun N : ℕ ↦
        (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), indS ((skewMap α β σ)^[n] p))
        atTop (𝓝 cS) := by
      rw [← hint_eq]
      refine ((tendsto_add_atTop_iff_nat 1).mpr hp_birk).congr fun N ↦ ?_
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul]; push_cast; rfl
    exact (tendsto_cesaro_shift_iff (C := 1) fun n ↦ by
      by_cases hn : (skewMap α β σ)^[n] p ∈ S <;> simp [indS, hn]).mp hp0
  obtain ⟨EZ, _, hEZ_0, hEZ⟩ := exists_fullMeasure_snd_of_ae_invariant hα0
    (measurePreserving_globalMeasure hα0 β σ) (globalMeasure_map_snd α β σ) hae_Z
  let W (n : ℕ) (θ : Circle2Pi) : ℝ :=
    {θ' : Circle2Pi | δ₁ < fiberWidth α β σ n θ'}.indicator (fun _ ↦ (1 : ℝ)) θ
  have hW_meas (n : ℕ) : Measurable (W n) :=
    measurable_const.indicator (isOpen_Ioi.preimage (continuous_fiberWidth α β σ n)).measurableSet
  have hW_nn (n : ℕ) (θ : Circle2Pi) : 0 ≤ W n θ :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ
  have hW_bd (n : ℕ) (θ : Circle2Pi) : W n θ ≤ 1 := by
    by_cases h : δ₁ < fiberWidth α β σ n θ <;> simp [W, h]
  have hW_inMeas : TendstoInMeasure circleProbMeasure W atTop 0 := by
    have hfw_inMeas := (mem_regionTildeD_iff_tendstoInMeasure_fiberWidth hα0
      (regionTildeD_subset_paramSpace α hpD)).mp hpD
    rw [tendstoInMeasure_iff_norm] at hfw_inMeas ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hfw_inMeas δ₁ hδ₁_pos) (fun _ ↦ zero_le) fun n ↦ measure_mono fun θ hθ ↦ ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hθ ⊢
    rw [abs_of_nonneg (fiberWidth_nonneg hα0 β σ n θ)]
    by_contra hnot
    have hW0 : W n θ = 0 := Set.indicator_of_notMem (not_lt.mpr (not_le.mp hnot).le) _
    rw [hW0, abs_zero] at hθ; linarith
  have hae_W := ae_liminf_cesaro_eq_zero_of_tendstoInMeasure hW_meas hW_nn hW_bd hW_inMeas
  refine ⟨r, hr_mem, ?_⟩
  filter_upwards [mem_ae_iff.mpr hEZ_0, hae_W] with θ hθZ hθW
  obtain ⟨x, hx_lim⟩ := hEZ θ hθZ
  have hex_n₀ : ∃ n₀ : ℕ, fiberWidth α β σ n₀ θ ≤ δ₁ ∧ (skewMap α β σ)^[n₀ + 1] (x, θ) ∈ S := by
    by_contra hnone; push Not at hnone
    have hle_step (n : ℕ) : indS ((skewMap α β σ)^[n + 1] (x, θ)) ≤ W n θ := by
      dsimp only [indS, W]
      by_cases hm : (skewMap α β σ)^[n + 1] (x, θ) ∈ S
      · have hgt : δ₁ < fiberWidth α β σ n θ := lt_of_not_ge fun hle ↦ hnone n hle hm
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hgt]
      · rw [Set.indicator_of_notMem hm]; exact hW_nn n θ
    let avgW (N : ℕ) : ℝ := (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), W n θ
    have havgW_bd (N : ℕ) : avgW N ≤ 1 := by
      have hpos : (0 : ℝ) < N + 1 := by positivity
      calc avgW N ≤ (N + 1 : ℝ)⁻¹ * ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hW_bd n θ)
              (inv_nonneg.mpr hpos.le)
        _ = 1 := by simp [Finset.sum_const, Finset.card_range]; field_simp [hpos.ne']
    have hev_S := (tendsto_order.mp hx_lim).1 (cS / 2) (half_lt_self hcS_pos)
    obtain ⟨N, hWN, hSN⟩ :=
      ((frequently_lt_of_liminf_eq_zero havgW_bd hθW (half_pos hcS_pos)).and_eventually
        hev_S).exists
    have hle_avg : (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
        indS ((skewMap α β σ)^[n + 1] (x, θ)) ≤ avgW N :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hle_step n)
        (inv_nonneg.mpr (by positivity))
    linarith
  obtain ⟨n₀, hfw_n₀, hmemS⟩ := hex_n₀
  let p₁ : ℝ × Circle2Pi := (skewMap α β σ)^[n₀ + 1] (x, θ)
  have hp₁_eq : p₁ = (fiberIter α β σ θ (n₀ + 1) x, triplingMap^[n₀ + 1] θ) :=
    skewMap_iterate α β σ (n₀ + 1) x θ
  have htail (m : ℕ) : fiberWidth α β σ (n₀ + m) θ ≤ 4 * K₀ * δ₁ * r ^ m := by
    have hbot : p₁.1 - δ₁ ≤ extFiberIterPos α β σ θ n₀ ⊥ := by
      rw [hp₁_eq]; dsimp only
      have h1 := fiberIter_le_extFiberIterPos_top hα0 β σ θ n₀ x
      rw [fiberWidth_def] at hfw_n₀; linarith
    have htop : extFiberIterPos α β σ θ n₀ ⊤ ≤ p₁.1 + δ₁ := by
      rw [hp₁_eq]; dsimp only
      have h1 := extFiberIterPos_bot_le_fiberIter hα0 β σ θ n₀ x
      rw [fiberWidth_def] at hfw_n₀; linarith
    have hdiff_le : fiberWidth α β σ (n₀ + m) θ ≤
        fiberIter α β σ p₁.2 m (p₁.1 + δ₁) - fiberIter α β σ p₁.2 m (p₁.1 - δ₁) := by
      have hp₁_1 : p₁.1 = fiberIter α β σ θ (n₀ + 1) x := congrArg Prod.fst hp₁_eq
      have hp₁_2 : p₁.2 = triplingMap^[n₀ + 1] θ := congrArg Prod.snd hp₁_eq
      rw [fiberWidth_def, extFiberIterPos_add, extFiberIterPos_add, hp₁_2]
      exact sub_le_sub (monotone_fiberIter hα0 β σ _ m htop) (monotone_fiberIter hα0 β σ _ m hbot)
    have hloc := local_stable_interval_bound hα hγ hK₀ hδ₁_pos hδ₁_small (hS_bound p₁ hmemS) m
    rw [mul_comm (-γ) (m : ℝ), Real.exp_nat_mul] at hloc
    exact hdiff_le.trans hloc
  let C : ℝ := max (α * Real.pi + 1) (4 * K₀ * δ₁) * (r⁻¹) ^ n₀
  have hr_pos : 0 < r := hr_mem.1
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _))
    (pow_pos (inv_pos.mpr hr_pos) n₀)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  rcases lt_or_ge n n₀ with hlt | hge
  · have hrinv_ge : 1 ≤ r⁻¹ := one_le_inv₀ hr_pos |>.mpr hr_mem.2.le
    have hpow_le : (r⁻¹) ^ n ≤ (r⁻¹) ^ n₀ := pow_le_pow_right₀ hrinv_ge hlt.le
    have h1_le : 1 ≤ (r⁻¹) ^ n₀ * r ^ n := by
      calc (1 : ℝ) = (r⁻¹) ^ n * r ^ n := by
            rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n hr_pos.ne')]
        _ ≤ (r⁻¹) ^ n₀ * r ^ n := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hr_pos.le n)
    calc fiberWidth α β σ n θ ≤ (α * Real.pi + 1) * 1 := by
          linarith [fiberWidth_le_alpha_pi hα0 β σ n θ]
      _ ≤ max (α * Real.pi + 1) (4 * K₀ * δ₁) * ((r⁻¹) ^ n₀ * r ^ n) :=
          mul_le_mul (le_max_left _ _) h1_le zero_le_one
            (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
      _ = C * r ^ n := by dsimp [C]; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    calc fiberWidth α β σ (n₀ + m) θ ≤ 4 * K₀ * δ₁ * r ^ m := htail m
      _ ≤ max (α * Real.pi + 1) (4 * K₀ * δ₁) * r ^ m :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le m)
      _ = C * r ^ (n₀ + m) := by
          dsimp [C]; rw [pow_add, inv_pow]
          have hne : r ^ n₀ ≠ 0 := pow_ne_zero n₀ hr_pos.ne'
          field_simp [hne]

/-- Almost-sure convergence $X_{\beta,\sigma,n+1}(\theta) \to 0$ on
$\tilde{\mathrm{D}}_{\lambda < 0}$ (**Proposition 13**). -/
theorem ae_tendsto_fiberWidth_zero_of_regionTildeDNeg {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ∀ᵐ θ : Circle2Pi ∂circleProbMeasure,
      Tendsto (fun n : ℕ ↦ fiberWidth α β σ n θ) atTop (𝓝 0) := by
  obtain ⟨r, hr, hae⟩ := ae_exponential_decay_fiberWidth_of_regionTildeDNeg hα hp
  filter_upwards [hae] with θ ⟨C, _, hC⟩
  refine squeeze_zero (fun n ↦ fiberWidth_nonneg (by linarith) β σ n θ) hC ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C

/-! ### Section 2: Continuous dependence of $a_{\beta,\sigma}$ and $\mu_{\beta,\sigma}$
(`sec:App_ctsD`, lines 1208–1216) -/

/-- The joint singleton-pullback domain
$\mathfrak{S} = \{((\beta, \sigma), \boldsymbol{\theta}) \in (\mathbb{R} \times [0, \infty)) \times
\Theta : \boldsymbol{\theta} \in \Theta_{\beta,\sigma}\}$ (Appendix A.18, line 1210). -/
def globalGraphDomain (α : ℝ) : Set ((ℝ × ℝ) × Theta) :=
  {q | q.1 ∈ paramSpace ∧ q.2 ∈ thetaSingletonSet α q.1.1 q.1.2}

lemma globalGraphDomain_def (α : ℝ) : globalGraphDomain α =
    {q | q.1 ∈ paramSpace ∧ q.2 ∈ thetaSingletonSet α q.1.1 q.1.2} := by rfl

@[simp, grind =] lemma mem_globalGraphDomain_iff {α : ℝ} {q : (ℝ × ℝ) × Theta} :
    q ∈ globalGraphDomain α ↔ q.1 ∈ paramSpace ∧ q.2 ∈ thetaSingletonSet α q.1.1 q.1.2 := by rfl

/-- Ambient joint continuity of $((\beta, \sigma), \boldsymbol{\theta}) \mapsto
a_{\beta,\sigma}(\boldsymbol{\theta})$ at every point with
$\boldsymbol{\theta} \in \Theta_{\beta,\sigma}$ (Appendix A.18, line 1211). -/
theorem continuousAt_globalGraph_of_mem_thetaSingletonSet {α : ℝ} (hα : 0 < α)
    {q₀ : (ℝ × ℝ) × Theta} (hq₀ : q₀.2 ∈ thetaSingletonSet α q₀.1.1 q₀.1.2) :
    ContinuousAt (fun q : (ℝ × ℝ) × Theta ↦ globalGraph α q.1.1 q.1.2 q.2) q₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_dotLowerSeq_dotLowerGraph hα q₀.1.1 q₀.1.2 q₀.2) (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_upperSeq_upperGraph hα q₀.1.1 q₀.1.2 q₀.2) (ε / 2) hε2
  let N := max N₁ N₂
  have h1 := hN₁ N (le_max_left N₁ N₂); have h2 := hN₂ N (le_max_right N₁ N₂)
  rw [Real.dist_eq, abs_lt, mem_thetaSingletonSet_iff.mp hq₀] at h1
  rw [Real.dist_eq, abs_lt] at h2
  have hev (x₀ : EReal) : ∀ᶠ q : (ℝ × ℝ) × Theta in 𝓝 q₀, dist
      (extFiberIterPos α q.1.1 q.1.2 (q.2.1 (-((N + 1 : ℕ) : ℤ))) N x₀)
      (extFiberIterPos α q₀.1.1 q₀.1.2 (q₀.2.1 (-((N + 1 : ℕ) : ℤ))) N x₀) < ε / 2 :=
    (Metric.tendsto_nhds.mp (continuous_extFiberIterPos_theta_const α x₀ N).continuousAt)
      (ε / 2) hε2
  filter_upwards [hev ⊥, hev ⊤] with q hq_low hq_high
  rw [Real.dist_eq, abs_lt] at hq_low hq_high ⊢
  have hm1 : dotLowerSeq α q.1.1 q.1.2 q.2 N ≤ upperGraph α q.1.1 q.1.2 q.2 :=
    (dotLowerSeq_le_dotLowerGraph α q.1.1 q.1.2 q.2 N).trans
      (dotLowerGraph_le_upperGraph hα q.1.1 q.1.2 q.2)
  have hm2 : upperGraph α q.1.1 q.1.2 q.2 ≤ upperSeq α q.1.1 q.1.2 q.2 N :=
    upperGraph_le_upperSeq α q.1.1 q.1.2 q.2 N
  rw [dotLowerSeq_def] at hm1 h1; rw [upperSeq_def] at hm2 h2
  rw [globalGraph_def, globalGraph_def]
  exact ⟨by linarith, by linarith⟩

/-- Joint continuity of $((\beta, \sigma), \boldsymbol{\theta}) \mapsto
a_{\beta,\sigma}(\boldsymbol{\theta})$ on $\mathfrak{S}$ (Appendix A.18, line 1211). -/
theorem continuousOn_globalGraph {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun q : (ℝ × ℝ) × Theta ↦ globalGraph α q.1.1 q.1.2 q.2)
      (globalGraphDomain α) :=
  fun _ hq ↦ (continuousAt_globalGraph_of_mem_thetaSingletonSet hα hq.2).continuousWithinAt

/-- Continuity of $\Pi_{\beta,\sigma}$ on $\Theta_{\beta,\sigma}$ for $\alpha > 0$. -/
theorem continuousOn_globalMap {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    ContinuousOn (globalMap α β σ) (thetaSingletonSet α β σ) := by
  have hg : ContinuousOn (globalGraph α β σ) (thetaSingletonSet α β σ) := fun θ hθ ↦
    ((continuousAt_globalGraph_of_mem_thetaSingletonSet (q₀ := ((β, σ), θ)) hα hθ).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  exact (hg.prodMk (continuous_thetaProj 0).continuousOn).congr fun θ _ ↦ globalMap_apply α β σ θ

/-- For $(\beta, \sigma) \in \tilde{\mathrm{D}}$, $\Pi_{\beta,\sigma}(\Theta_{\beta,\sigma})
\subseteq \mathcal{A}_{\beta,\sigma}$ (Appendix A.18, line 1213). -/
theorem globalMap_image_thetaSingletonSet_subset_globalAttr {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ regionTildeD α) :
    globalMap α β σ '' thetaSingletonSet α β σ ⊆ globalAttr α β σ := by
  rintro _ ⟨θ₀, hθ₀, rfl⟩
  rw [globalAttr_def, Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨W, hWU, hWo, hmemW⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨V, hVo, hθ₀V, hVW⟩ := continuousOn_iff.mp (continuousOn_globalMap hα β σ)
    θ₀ hθ₀ W hWo hmemW
  have hposV : 0 < thetaProbMeasure V := hVo.measure_pos thetaProbMeasure ⟨θ₀, hθ₀V⟩
  have hpos_inter : 0 < thetaProbMeasure (V ∩ thetaSingletonSet α β σ) := by
    have hsub : V ⊆ (V ∩ thetaSingletonSet α β σ) ∪ (thetaSingletonSet α β σ)ᶜ := fun θ hθ ↦
      by_cases (fun h : θ ∈ thetaSingletonSet α β σ ↦ Or.inl ⟨hθ, h⟩) Or.inr
    have hunion : thetaProbMeasure V ≤ thetaProbMeasure (V ∩ thetaSingletonSet α β σ) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
        (by rw [compl_thetaSingletonSet_measure_zero hp, add_zero]))
    exact hposV.trans_le hunion
  calc (0 : ℝ≥0∞) < thetaProbMeasure (V ∩ thetaSingletonSet α β σ) := hpos_inter
    _ ≤ thetaProbMeasure (globalMap α β σ ⁻¹' W) := measure_mono hVW
    _ = (globalMeasure α β σ : Measure (ℝ × Circle2Pi)) W := by
        rw [coe_globalMeasure, Measure.map_apply (measurable_globalMap α β σ) hWo.measurableSet]
    _ ≤ (globalMeasure α β σ : Measure (ℝ × Circle2Pi)) U := measure_mono hWU

/-- Weak continuity of $(\beta, \sigma) \mapsto \mu_{\beta,\sigma}$ over
$(\beta, \sigma) \in \tilde{\mathrm{D}}$ (Section 3.1 bullet 1 / Appendix A.18, line 1215). -/
theorem continuousOn_globalMeasure {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ globalMeasure α p.1 p.2) (regionTildeD α) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pₙ p₀ hlim; rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  change Tendsto (fun n : ℕ ↦ ∫ z, f z ∂(globalMeasure α (pₙ n).1.1 (pₙ n).1.2 :
      Measure (ℝ × Circle2Pi)))
    atTop (𝓝 (∫ z, f z ∂(globalMeasure α p₀.1.1 p₀.1.2 : Measure (ℝ × Circle2Pi))))
  simp_rw [coe_globalMeasure,
    integral_map (measurable_globalMap _ _ _).aemeasurable f.continuous.aestronglyMeasurable]
  have hfull : ∀ᵐ θ : Theta ∂thetaProbMeasure, θ ∈ thetaSingletonSet α p₀.1.1 p₀.1.2 ∧
      ∀ n : ℕ, θ ∈ thetaSingletonSet α (pₙ n).1.1 (pₙ n).1.2 :=
    Filter.Eventually.and (mem_ae_iff.mpr (compl_thetaSingletonSet_measure_zero p₀.2))
      (ae_all_iff.mpr fun n ↦ mem_ae_iff.mpr (compl_thetaSingletonSet_measure_zero (pₙ n).2))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (measurable_globalMap _ _ _)).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ Eventually.of_forall fun θ ↦ f.norm_coe_le_norm _) ?_
  filter_upwards [hfull] with θ ⟨hθ₀, hθₙ⟩
  have hmap_lim : Tendsto (fun n : ℕ ↦ globalMap α (pₙ n).1.1 (pₙ n).1.2 θ) atTop
      (𝓝 (globalMap α p₀.1.1 p₀.1.2 θ)) := by
    simp_rw [globalMap_apply]
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    exact ((continuousOn_globalGraph hα).continuousWithinAt
      ⟨regionTildeD_subset_paramSpace α p₀.2, hθ₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_subtype_val.tendsto p₀).comp hlim).prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun n ↦ ⟨regionTildeD_subset_paramSpace α (pₙ n).2, hθₙ n⟩⟩)
  exact f.continuous.continuousAt.tendsto.comp hmap_lim

/-- Integral formula $\lambda_{\beta,\sigma}(\mu_{\beta,\sigma}) =
\int_\Theta \ln f'(a_{\beta,\sigma})\,d\tilde{\mathbb{P}}$. -/
theorem fiberLE_globalMeasure_eq (α β σ : ℝ) :
    fiberLE α (globalMeasure α β σ) =
      ∫ θ : Theta, Real.log (fiberDeriv α (globalGraph α β σ θ)) ∂thetaProbMeasure := by
  rw [globalMeasure_eq_upperMeasure, fiberLE_upperMeasure_eq]
  simp_rw [globalGraph_def]

/-- Continuity of $(\beta, \sigma) \mapsto \lambda_{\beta,\sigma}(\mu_{\beta,\sigma})$ on
$\tilde{\mathrm{D}}$. -/
theorem continuousOn_fiberLE_globalMeasure {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fiberLE α (globalMeasure α p.1 p.2)) (regionTildeD α) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pₙ p₀ hlim; simp_rw [fiberLE_globalMeasure_eq]
  obtain ⟨B, hB⟩ := hlim.cauchySeq.isBounded_range.subset_closedBall p₀
  have hB0 : 0 ≤ B := dist_nonneg.trans (mem_closedBall.mp (hB ⟨0, rfl⟩))
  let R : ℝ := |α| * (Real.pi / 2) + (|p₀.1.1| + B) + (|p₀.1.2| + B)
  have hbound_x (n : ℕ) (θ : Theta) : |globalGraph α (pₙ n).1.1 (pₙ n).1.2 θ| ≤ R := by
    have hdist : dist (pₙ n).1 p₀.1 ≤ B := hB ⟨n, rfl⟩
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hdist
    rw [globalGraph_def]
    refine (abs_upperGraph_le hα (pₙ n).1.1 (pₙ n).1.2 θ).trans ?_
    dsimp [R]; linarith [abs_sub_abs_le_abs_sub (pₙ n).1.1 p₀.1.1,
      abs_sub_abs_le_abs_sub (pₙ n).1.2 p₀.1.2]
  let C : ℝ := max (|Real.log (α / (1 + R ^ 2))|) (|Real.log α|)
  have hlog_cont : Continuous (fun x : ℝ ↦ Real.log (fiberDeriv α x)) :=
    (continuous_fiberDeriv α).log fun x ↦ (fiberDeriv_pos hα x).ne'
  have hfull : ∀ᵐ θ : Theta ∂thetaProbMeasure, θ ∈ thetaSingletonSet α p₀.1.1 p₀.1.2 ∧
      ∀ n : ℕ, θ ∈ thetaSingletonSet α (pₙ n).1.1 (pₙ n).1.2 :=
    Filter.Eventually.and (mem_ae_iff.mpr (compl_thetaSingletonSet_measure_zero p₀.2))
      (ae_all_iff.mpr fun n ↦ mem_ae_iff.mpr (compl_thetaSingletonSet_measure_zero (pₙ n).2))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hlog_cont.measurable.comp (measurable_globalGraph _ _ _)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_) ?_
  · let x := globalGraph α (pₙ n).1.1 (pₙ n).1.2 θ
    have hsq : x ^ 2 ≤ R ^ 2 := by have hxR := abs_le.mp (hbound_x n θ); nlinarith [hxR.1, hxR.2]
    have hl1 : Real.log (α / (1 + R ^ 2)) ≤ Real.log (fiberDeriv α x) :=
      Real.log_le_log (div_pos hα (by positivity)) (by
        rw [fiberDeriv_def]; exact div_le_div_of_nonneg_left hα.le (by positivity) (by linarith))
    have hl2 : Real.log (fiberDeriv α x) ≤ Real.log α :=
      Real.log_le_log (fiberDeriv_pos hα x)
        (by rw [fiberDeriv_def]; exact div_le_self hα.le (by linarith [sq_nonneg x]))
    have hC1 := abs_le.mp (le_max_left (|Real.log (α / (1 + R ^ 2))|) (|Real.log α|))
    have hC2 := abs_le.mp (le_max_right (|Real.log (α / (1 + R ^ 2))|) (|Real.log α|))
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  · filter_upwards [hfull] with θ ⟨hθ₀, hθₙ⟩
    exact hlog_cont.continuousAt.tendsto.comp
      (((continuousOn_globalGraph hα).continuousWithinAt
        ⟨regionTildeD_subset_paramSpace α p₀.2, hθ₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_subtype_val.tendsto p₀).comp hlim).prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun n ↦ ⟨regionTildeD_subset_paramSpace α (pₙ n).2, hθₙ n⟩⟩))

/-! ### Section 3: Basin of $\mathcal{A}_{\beta,\sigma}$ and $\mu_{\beta,\sigma}$ in
$\tilde{\mathrm{D}}_{\lambda < 0}$ (`sec:App_BasinD`, lines 1217–1253) -/

/-- Invariant-graph identity for $a_{\beta,\sigma}$ (`sec:App_BasinD`, line 1222). -/
theorem globalGraph_thetaShift {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    globalGraph α β σ (thetaShift θ) = fiberMap α β σ (θ.1 0) (globalGraph α β σ θ) := by
  rw [globalGraph_def, globalGraph_def]; exact upperGraph_thetaShift hα β σ θ

/-- Forward shift invariance $\tilde{g}(\Theta_{\beta,\sigma}) \subseteq \Theta_{\beta,\sigma}$
(Appendix A.19, line 1222). -/
theorem thetaShift_mapsTo_thetaSingletonSet {α : ℝ} (hα : 0 < α) (β σ : ℝ)
    {θ : Theta} (hθ : θ ∈ thetaSingletonSet α β σ) :
    thetaShift θ ∈ thetaSingletonSet α β σ := by
  rw [mem_thetaSingletonSet_iff] at hθ ⊢
  rw [dotLowerGraph_thetaShift hα, upperGraph_thetaShift hα, hθ]

lemma thetaShift_iterate_zero_val :
    ∀ (n : ℕ) (θ : Theta), (thetaShift^[n] θ).1 0 = triplingMap^[n] (θ.1 0)
  | 0, _ => rfl
  | n + 1, θ => by
    rw [iterate_succ_apply, thetaShift_iterate_zero_val n (thetaShift θ),
      thetaShift_apply_val, ← θ.2 0, ← iterate_succ_apply]

/-- Iterated invariant-graph identity (`eq:App_a-inv`, Appendix A.19, line 1223):
$a_{\beta,\sigma}(\tilde{g}^n(\boldsymbol{\theta})) =
f_{\beta,\sigma,\theta_0,n}(a_{\beta,\sigma}(\boldsymbol{\theta}))$. -/
theorem globalGraph_thetaShift_iterate {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    ∀ n : ℕ, globalGraph α β σ (thetaShift^[n] θ) =
      fiberIter α β σ (θ.1 0) n (globalGraph α β σ θ)
  | 0 => by rw [iterate_zero, id_eq, fiberIter_zero]
  | n + 1 => by
    rw [iterate_succ_apply', globalGraph_thetaShift hα, thetaShift_iterate_zero_val,
      globalGraph_thetaShift_iterate hα β σ θ n, fiberIter_succ]

/-- **Corollary 15 (`cor:App_attrinv`)**: for $\alpha > 1$ and
$(\beta, \sigma) \in \tilde{\mathrm{D}}_{\lambda < 0}$, there exists a measurable
$\tilde{\mathbb{P}}$-full measure set $\tilde{E} \subseteq \Theta_{\beta,\sigma}$ such that for
every $(x, \boldsymbol{\theta}) \in \mathbb{R} \times \tilde{E}$,
$|f_{\beta,\sigma,\theta_0,n}(x) - a_{\beta,\sigma}(\tilde{g}^n(\boldsymbol{\theta}))| \to 0$. -/
theorem exists_fullMeasure_thetaSingletonSet_tendsto_globalGraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ∃ E_tilde ⊆ thetaSingletonSet α β σ, MeasurableSet E_tilde ∧
      thetaProbMeasure E_tildeᶜ = 0 ∧
      ∀ (x : ℝ) (θ : Theta), θ ∈ E_tilde →
        Tendsto (fun n : ℕ ↦ |fiberIter α β σ (θ.1 0) n x -
          globalGraph α β σ (thetaShift^[n] θ)|) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hpD : (β, σ) ∈ regionTildeD α := regionTildeDNeg_subset_regionTildeD α hp
  obtain ⟨N, hNP, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_tendsto_fiberWidth_zero_of_regionTildeDNeg hα hp))
  let E : Set Circle2Pi := Nᶜ
  let E_tilde : Set Theta := thetaSingletonSet α β σ ∩ bilateralProj triplingMap 0 ⁻¹' E
  have hEt_meas : MeasurableSet E_tilde :=
    (measurableSet_thetaSingletonSet α β σ).inter
      (hN_meas.compl.preimage (continuous_thetaProj 0).measurable)
  have hEt_zero : thetaProbMeasure E_tildeᶜ = 0 := by
    rw [Set.compl_inter]
    refine measure_union_null (compl_thetaSingletonSet_measure_zero hpD) ?_
    rw [← Set.preimage_compl, show Eᶜ = N from compl_compl N,
      (measurePreserving_thetaProj 0).measure_preimage hN_meas.nullMeasurableSet]
    exact hN_zero
  refine ⟨E_tilde, inter_subset_left, hEt_meas, hEt_zero, fun x θ hθ ↦ ?_⟩
  have hfw_lim : Tendsto (fun n : ℕ ↦ fiberWidth α β σ n (θ.1 0)) atTop (𝓝 0) :=
    not_not.mp fun hn ↦ hθ.2 (hNP hn)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hfw_lim
  rw [globalGraph_thetaShift_iterate hα0 β σ θ (n + 1), fiberWidth_def, abs_sub_le_iff]
  exact ⟨by linarith [fiberIter_le_extFiberIterPos_top hα0 β σ (θ.1 0) n x,
      extFiberIterPos_bot_le_fiberIter hα0 β σ (θ.1 0) n (globalGraph α β σ θ)],
    by linarith [fiberIter_le_extFiberIterPos_top hα0 β σ (θ.1 0) n (globalGraph α β σ θ),
      extFiberIterPos_bot_le_fiberIter hα0 β σ (θ.1 0) n x]⟩

/-- **Corollary 16 (`cor:App_Dbasin`)**: for $\alpha > 1$ and
$(\beta, \sigma) \in \tilde{\mathrm{D}}_{\lambda < 0}$, there is a measurable $\mathbb{P}$-full
measure set $E_0 \subseteq \mathbb{S}^1$ such that $\mathbb{R} \times E_0$ is contained in the
basin of attraction of $\mathcal{A}_{\beta,\sigma}$. -/
theorem exists_fullMeasure_basinOfAttraction_globalAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ∃ E₀ : Set Circle2Pi, MeasurableSet E₀ ∧ circleProbMeasure E₀ᶜ = 0 ∧
      (Set.univ : Set ℝ) ×ˢ E₀ ⊆ basinOfAttraction (skewMap α β σ) (globalAttr α β σ) := by
  have hα0 : 0 < α := by linarith
  have hpD : (β, σ) ∈ regionTildeD α := regionTildeDNeg_subset_regionTildeD α hp
  obtain ⟨E_tilde, hEt_sub, _, hEt_zero, hEt_tend⟩ :=
    exists_fullMeasure_thetaSingletonSet_tendsto_globalGraph hα hp
  obtain ⟨E₀, hE₀_meas, hE₀_zero, hE₀_lift⟩ :=
    exists_fullMeasure_proj_of_ae_theta (mem_ae_iff.mpr hEt_zero)
  refine ⟨E₀, hE₀_meas, hE₀_zero, ?_⟩
  rintro ⟨x, θ₀⟩ ⟨_, hθ₀⟩
  obtain ⟨θ, hθ0, hθE⟩ := hE₀_lift θ₀ hθ₀
  have hmem_iter (n : ℕ) : thetaShift^[n] θ ∈ thetaSingletonSet α β σ := by
    induction n with
    | zero => exact hEt_sub hθE
    | succ k ih => rw [iterate_succ_apply']; exact thetaShift_mapsTo_thetaSingletonSet hα0 β σ ih
  rw [mem_basinOfAttraction_iff]
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_) (hEt_tend x θ hθE)
  have hmem_attr : globalMap α β σ (thetaShift^[n] θ) ∈ globalAttr α β σ :=
    globalMap_image_thetaSingletonSet_subset_globalAttr hα0 hpD
      ⟨thetaShift^[n] θ, hmem_iter n, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem_attr).trans_eq ?_
  rw [skewMap_iterate, globalMap_apply, thetaShift_iterate_zero_val, hθ0, Prod.dist_eq,
    dist_self, max_eq_left dist_nonneg, Real.dist_eq]

/-- For $(\beta, \sigma) \in \tilde{\mathrm{D}}_{\lambda < 0}$, Lebesgue-almost every point of
$\mathbb{R} \times \mathbb{S}^1$ lies in the basin of attraction of $\mathcal{A}_{\beta,\sigma}$
(Section 3.1, line 377). -/
theorem volume_prod_compl_basinOfAttraction_globalAttr_eq_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ((volume : Measure ℝ).prod circleProbMeasure)
      (basinOfAttraction (skewMap α β σ) (globalAttr α β σ))ᶜ = 0 := by
  obtain ⟨E₀, _, hE₀_zero, hsub⟩ := exists_fullMeasure_basinOfAttraction_globalAttr hα hp
  refine measure_mono_null (show (basinOfAttraction (skewMap α β σ) (globalAttr α β σ))ᶜ ⊆
      (Set.univ : Set ℝ) ×ˢ E₀ᶜ from fun ⟨x, θ⟩ hp_not ↦
      ⟨mem_univ x, fun hθ ↦ hp_not (hsub ⟨mem_univ x, hθ⟩)⟩) ?_
  rw [Measure.prod_prod, hE₀_zero, mul_zero]

/-- **Proposition 17 (`prop:App_physD`)**: for $\alpha > 1$ and
$(\beta, \sigma) \in \tilde{\mathrm{D}}_{\lambda < 0}$, there is a measurable $\mathbb{P}$-full
measure set $R \subseteq \mathbb{S}^1$ such that $\mathbb{R} \times R$ is contained in the basin
of attraction of $\mu_{\beta,\sigma}$. -/
theorem exists_fullMeasure_measureBasin_globalMeasure {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ∃ R : Set Circle2Pi, MeasurableSet R ∧ circleProbMeasure Rᶜ = 0 ∧
      (Set.univ : Set ℝ) ×ˢ R ⊆ measureBasin (skewMap α β σ) (globalMeasure α β σ) := by
  have hα0 : 0 < α := by linarith
  let K : Set (ℝ × Circle2Pi) := closedRangeBox α β σ
  have hK : IsCompact K := isCompact_closedRangeBox α β σ
  have hφK : ∀ᵐ θ : Theta ∂thetaProbMeasure, globalMap α β σ θ ∈ K := by
    rw [ae_iff, show {θ : Theta | globalMap α β σ θ ∉ K} = globalMap α β σ ⁻¹' Kᶜ from rfl,
      ← Measure.map_apply (measurable_globalMap α β σ) hK.isClosed.measurableSet.compl,
      ← coe_globalMeasure]
    exact skewMap_invariant_compl_closedRangeBox_eq_zero hα0
      (measurePreserving_globalMeasure hα0 β σ)
  have htoProb : (thetaProbMeasure.map (globalMap α β σ)).toProbabilityMeasure =
      globalMeasure α β σ :=
    ProbabilityMeasure.toMeasure_injective (by simp [coe_globalMeasure])
  obtain ⟨E_tilde, _, _, hEt_zero, hEt_tend⟩ :=
    exists_fullMeasure_thetaSingletonSet_tendsto_globalGraph hα hp
  have hae_both : ∀ᵐ θ : Theta ∂thetaProbMeasure, θ ∈ E_tilde ∧
      Tendsto (fun T : ℕ ↦ occupationProbMeasure (fun t ↦ globalMap α β σ (thetaShift^[t] θ)) T)
        atTop (𝓝 (globalMeasure α β σ)) := by
    filter_upwards [mem_ae_iff.mpr hEt_zero,
      ae_tendsto_occupationMeasure_map_of_ergodic ergodic_thetaShift hK
        (measurable_globalMap α β σ) hφK] with θ h1 h2
    rw [htoProb] at h2
    exact ⟨h1, h2.1⟩
  obtain ⟨R, hR_meas, hR_zero, hR_lift⟩ := exists_fullMeasure_proj_of_ae_theta hae_both
  refine ⟨R, hR_meas, hR_zero, ?_⟩
  rintro ⟨x, θ₀⟩ ⟨_, hθ₀⟩
  obtain ⟨θ, hθ0, hθE, hθ_occ⟩ := hR_lift θ₀ hθ₀
  rw [mem_measureBasin_iff]
  refine tendsto_occupationProbMeasure_of_tendsto_dist_zero hK ?_ ?_ ?_ hθ_occ
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [(semiconj_globalMap hα0 β σ).iterate_right t θ]
    exact skewMap_iterate_mem_closedRangeBox hα0 β σ _ ht
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact skewMap_iterate_mem_closedRangeBox hα0 β σ _ ht
  · refine (hEt_tend x θ hθE).congr fun t ↦ ?_
    rw [dist_comm, skewMap_iterate, globalMap_apply, thetaShift_iterate_zero_val, hθ0,
      Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]

/-- For $(\beta, \sigma) \in \tilde{\mathrm{D}}_{\lambda < 0}$, Lebesgue-almost every point of
$\mathbb{R} \times \mathbb{S}^1$ lies in the basin of attraction of $\mu_{\beta,\sigma}$
(Section 3.1, line 377). -/
theorem volume_prod_compl_measureBasin_globalMeasure_eq_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    ((volume : Measure ℝ).prod circleProbMeasure)
      (measureBasin (skewMap α β σ) (globalMeasure α β σ))ᶜ = 0 := by
  obtain ⟨R, _, hR_zero, hsub⟩ := exists_fullMeasure_measureBasin_globalMeasure hα hp
  refine measure_mono_null (show (measureBasin (skewMap α β σ) (globalMeasure α β σ))ᶜ ⊆
      (Set.univ : Set ℝ) ×ˢ Rᶜ from fun ⟨x, θ⟩ hp_not ↦
      ⟨mem_univ x, fun hθ ↦ hp_not (hsub ⟨mem_univ x, hθ⟩)⟩) ?_
  rw [Measure.prod_prod, hR_zero, mul_zero]

/-- On $\tilde{\mathrm{D}}_{\lambda < 0}$, $\mu_{\beta,\sigma}$ is a physical measure for
$G_{\beta,\sigma}$ (Section 3.1, line 378). -/
theorem isPhysicalMeasure_globalMeasure {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionTildeDNeg α) :
    IsPhysicalMeasure (skewMap α β σ) (globalMeasure α β σ) := by
  rw [isPhysicalMeasure_def]
  refine ⟨measurePreserving_globalMeasure (by linarith) β σ, ?_⟩
  obtain ⟨R, hR_meas, hR_zero, hsub⟩ := exists_fullMeasure_measureBasin_globalMeasure hα hp
  have hR_one : circleProbMeasure R = 1 := by
    rw [← compl_compl R, measure_compl hR_meas.compl (measure_ne_top _ _), hR_zero,
      measure_univ, tsub_zero]
  have hbox_pos : 0 < ((volume : Measure ℝ).prod circleProbMeasure)
      (Set.Icc (0 : ℝ) 1 ×ˢ R) := by
    rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hR_one, mul_one]
    exact zero_lt_one
  exact hbox_pos.trans_le (measure_mono fun p hp' ↦ hsub ⟨mem_univ p.1, hp'.2⟩)

end Papers.arxiv_2405_11680
