module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Klimza, Alexander Gasnikov, Fedor
   Stonyakin, Mohammad Alkousa, "Universal methods for variational inequalities: deterministic
   and stochastic cases", arXiv:2407.17519v2 (submitted 2024-07-17; updated 2024-10-03),
   https://arxiv.org/abs/2407.17519v2. Original paper copyright (c) 2024 Anton Klimza, Alexander
   Gasnikov, Fedor Stonyakin, and Mohammad Alkousa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization code licensed under
   Apache-2.0; see formalization.yaml); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2407_17519.StochasticUMP

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Universal Mirror Proximal Method in the Stochastic Setting: Convergence and Non-Vacuity

This module establishes the convergence theory, sharp counterexamples to unadjusted source
formulas, and intended-domain non-vacuity witness for the stochastic Universal Mirror Proximal
(UMP) method on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), all proved under standard Lean
axioms:

1. **Samplewise telescoping Lyapunov estimate**: `sum_inner_stochUMPW_sub_le` sums the one-step
   adaptive proximal Lyapunov bound over $i = 0, \dots, k$.
2. **Expected weak comparator sum and modular expected restricted-gap bound**: without external
   integrability assumptions, `integrable_avg_inner_stochUMPW`, `integral_avg_inner_stochUMPW_le`,
   `integrable_viGap_stochUMPAvg`, and `integral_viGap_stochUMPAvg_le_of_expected_L` prove
   automatic Bochner integrability and bound $\mathbb{E}[\mathrm{Gap}(\widehat{w}_k)]$ in terms of
   $\mathbb{E}[L_{k+1}]$ and the martingale-difference term $D \sigma / \sqrt{k + 1}$.
3. **Expected restricted-gap convergence rates and asymptotic convergence**: across all Hölder
   exponents $\nu \in [0, 1]$ and all $k \in \mathbb{N}$, `integral_viGap_stochUMPAvg_le`,
   `tendsto_integral_viGap_stochUMPAvg_zero`, `integrable_viGap_stochUMPAvg_init`,
   `integral_viGap_stochUMPAvg_init_le`, `integral_viGap_stochUMPAvg_init_le_norm_add_sigma`, and
   `tendsto_integral_viGap_stochUMPAvg_init_zero` establish explicit $O((k + 1)^{-(1 + \nu)/2} +
   \sigma (k + 1)^{-1/2} + (k + 1)^{-1})$ convergence to $0$.
4. **Counterexamples and two-dimensional intended-domain witness**:
   `exists_counterexample_paper_lemma3` and `exists_counterexample_paper_theorem2` verify on
   Euclidean domains satisfying all standing assumptions that the literal formulas require the
   $(k + 1)$-point normalization and martingale noise adjustments;
   `exists_stochasticUMP_witness_fin2` exhibits a non-Lipschitz $(1/2, 3)$-Hölder non-symmetric
   monotone operator on the closed unit disk in $\mathbb{R}^2$ driven by an infinite-horizon i.i.d.
   Rademacher oracle.

## Main declarations

- **Samplewise telescoping sum**: `sum_inner_stochUMPW_sub_le`.
- **Expected comparator and modular gap bounds**: `integrable_avg_inner_stochUMPW`,
  `integral_avg_inner_stochUMPW_le`, `integrable_viGap_stochUMPAvg`,
  `integral_viGap_stochUMPAvg_le_of_expected_L`.
- **Convergence rates and asymptotic convergence**: `integral_viGap_stochUMPAvg_le`,
  `tendsto_integral_viGap_stochUMPAvg_zero`, `integrable_viGap_stochUMPAvg_init`,
  `integral_viGap_stochUMPAvg_init_le`, `integral_viGap_stochUMPAvg_init_le_norm_add_sigma`,
  `tendsto_integral_viGap_stochUMPAvg_init_zero`.
- **Counterexamples and intended-domain witness**: `exists_counterexample_paper_lemma3`,
  `exists_counterexample_paper_theorem2`, `exists_stochasticUMP_witness_fin2`.

## Source correspondence

Anchored to `arXiv:2407.17519v2` (`cas-sc-template.tex`, Section 3.2, lines 567–786, and
Section 5, lines 829–832):
- Equation (34) summed over $i = 0, \dots, k$ (lines 578–581): `sum_inner_stochUMPW_sub_le`.
- Equations (35)–(37) (lines 594–605): `integrable_avg_inner_stochUMPW`,
  `integral_avg_inner_stochUMPW_le`, `integrable_viGap_stochUMPAvg`,
  `integral_viGap_stochUMPAvg_le_of_expected_L` (amended expected comparator and gap bounds).
- Lemma 4 (compiled fourth lemma, lines 669–776) and Theorem 2 (lines 779–785):
  `integral_viGap_stochUMPAvg_le`, `tendsto_integral_viGap_stochUMPAvg_zero`,
  `integrable_viGap_stochUMPAvg_init`, `integral_viGap_stochUMPAvg_init_le`,
  `integral_viGap_stochUMPAvg_init_le_norm_add_sigma`,
  `tendsto_integral_viGap_stochUMPAvg_init_zero` (amended convergence rate theorems), together with
  `exists_counterexample_paper_lemma3` and `exists_counterexample_paper_theorem2`.

For mathematical notes on the $(k + 1)$-iterate normalization, the random-comparator martingale
term in Equation (37), and the two-step noise and initial-scale adjustments in Lemma 4 and
Theorem 2, see `README.md` (`## Formalization Notes`, Sections 3–4).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_17519

/-! ### Samplewise Stochastic Telescoping Lyapunov Sum -/

section SamplewiseLyapunov

/-- Samplewise telescoping Lyapunov sum for the stochastic Universal Mirror Proximal recurrence:
for any compact convex `Q ⊆ ℝ^n`, `z₀, y ∈ Q`, `0 < D` with `IsDiameterBounded Q D`, `0 ≤ L₀`,
and `k : ℕ`, the cumulative noisy inner-product sum over `0, ..., k` is bounded by
`2 * D ^ 2 * L_{k+1}`. -/
theorem sum_inner_stochUMPW_sub_le {n : ℕ} {Ξ : Type*}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D L₀ : ℝ} {z₀ y : EuclideanSpace ℝ (Fin n)} {ξZ ξW : ℕ → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q) (hy : y ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        ⟪gStoch (stochUMPW Q gStoch D z₀ L₀ ξZ ξW i) (ξW i),
          stochUMPW Q gStoch D z₀ L₀ ξZ ξW i - y⟫_ℝ ≤
      2 * D ^ 2 * stochUMPL Q gStoch D z₀ L₀ ξZ ξW (k + 1) := by
  let z := stochUMPZ Q gStoch D z₀ L₀ ξZ ξW
  let w := stochUMPW Q gStoch D z₀ L₀ ξZ ξW
  let L := stochUMPL Q gStoch D z₀ L₀ ξZ ξW
  let Φ : ℕ → ℝ := fun i ↦ (L i / 2) * ‖z i - y‖ ^ 2
  have hstep : ∀ i : ℕ, ⟪gStoch (w i) (ξW i), w i - y⟫_ℝ ≤
      2 * D ^ 2 * (L (i + 1) - L i) + (Φ i - Φ (i + 1)) := fun i ↦ by
    have hlyap := ump_one_step_lyapunov_of_isMinOn hQ_conv hD (stochUMPL_nonneg hL₀ i)
      (stochUMPZ_mem hQ_comp hQ_conv hz₀ (i + 1)) hy
      (isMinOn_proxMin hQ_comp hQ_conv ⟨z₀, hz₀⟩ (gStoch (w i) (ξW i)) (w i) (z i)
        (stochUMPL_nonneg hL₀ i))
      (hD_bdd (z i) (stochUMPZ_mem hQ_comp hQ_conv hz₀ i)
        (z (i + 1)) (stochUMPZ_mem hQ_comp hQ_conv hz₀ (i + 1)))
      (hD_bdd (z (i + 1)) (stochUMPZ_mem hQ_comp hQ_conv hz₀ (i + 1)) y hy)
    rw [← stochUMPL_succ] at hlyap
    dsimp only [Φ, z, w, L]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (k + 1)) ↦ hstep i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub L (k + 1),
    Finset.sum_range_sub' Φ (k + 1)] at hsum
  have hΦ0 : Φ 0 ≤ (L 0 / 2) * D ^ 2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hD_bdd z₀ hz₀ y hy) 2)
    (div_nonneg (stochUMPL_nonneg hL₀ 0) zero_le_two)
  have hΦk : 0 ≤ Φ (k + 1) := mul_nonneg (div_nonneg (stochUMPL_nonneg hL₀ _) zero_le_two)
    (sq_nonneg _)
  have hL0D : 0 ≤ L 0 * D ^ 2 := mul_nonneg (stochUMPL_nonneg hL₀ 0) (sq_nonneg D)
  dsimp only [L] at hsum hΦ0 hL0D
  rw [stochUMPL_zero] at hsum hΦ0 hL0D
  linarith

end SamplewiseLyapunov

/-! ### Expected Weak Comparator Sum, Modular Gap Bound, and Convergence Rates -/

section ExpectedGapBounds

private lemma exists_measurable_oracleMean {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ) :
    ∃ gMeas : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable gMeas ∧ ∀ x ∈ Q, gMeas x = g x :=
  ⟨fun x ↦ ∫ ξ, gStoch x ξ ∂νξ,
    (horacle.measurable_uncurry.stronglyMeasurable.integral_prod_right).measurable,
    fun _ hx ↦ horacle.integral_eq hx⟩

private lemma smul_sum_sub_eq {n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), w i) - y =
      ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), (w i - y) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), one_smul]

private lemma integrable_avg_inner_stream {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ν Lν σ : ℝ} {z₀ y : EuclideanSpace ℝ (Fin n)}
    (L₀ : Ω → ℝ) {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q) (hy : y ∈ Q)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hL₀_meas : Measurable L₀) (hξZ_meas : ∀ i, Measurable (ξZ i))
    (hξW_meas : ∀ i, Measurable (ξW i)) (D : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1),
      ⟪g (stochUMPW Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) i),
        stochUMPW Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) i - y⟫_ℝ) μ := by
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨D', hD'0, hD'⟩ := exists_isDiameterBounded_of_isBounded hQ_comp.isBounded
  obtain ⟨gMeas, hgMeas_meas, hgMeas_eq⟩ := exists_measurable_oracleMean horacle
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun i ω ↦ stochUMPW Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) i
  have hW_m : ∀ i, Measurable (W i) := fun i ↦ measurable_stochUMPW hQ_comp hQ_conv hQ_ne
    horacle.measurable_uncurry D z₀ hL₀_meas hξZ_meas hξW_meas i
  have hW_mem : ∀ i ω, W i ω ∈ Q := fun i _ ↦ stochUMPW_mem hQ_comp hQ_conv hQ_ne i
  have hM0 : 0 ≤ ‖g z₀‖ + Lν * D' ^ ν :=
    add_nonneg (norm_nonneg _) (mul_nonneg hg_holder.const_nonneg (Real.rpow_nonneg hD'0 ν))
  have hterm_int : ∀ i, Integrable (fun ω ↦ ⟪g (W i ω), W i ω - y⟫_ℝ) μ := fun i ↦ by
    have hm : Measurable (fun ω ↦ ⟪gMeas (W i ω), W i ω - y⟫_ℝ) :=
      Continuous.measurable (Continuous.inner continuous_fst continuous_snd) |>.comp
        ((hgMeas_meas.comp (hW_m i)).prodMk ((hW_m i).sub measurable_const))
    have heq : (fun ω ↦ ⟪g (W i ω), W i ω - y⟫_ℝ) =
        fun ω ↦ ⟪gMeas (W i ω), W i ω - y⟫_ℝ :=
      funext fun ω ↦ by rw [hgMeas_eq _ (hW_mem i ω)]
    have hm' : Measurable (fun ω ↦ ⟪g (W i ω), W i ω - y⟫_ℝ) := heq ▸ hm
    refine (integrable_const ((‖g z₀‖ + Lν * D' ^ ν) * D')).mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hg_holder.norm_le_of_isDiameterBounded hD' (hW_mem i ω) hz₀)
        (hD' _ (hW_mem i ω) y hy) (norm_nonneg _) hM0)
  exact (integrable_finsetSum (Finset.range (k + 1)) fun i _ ↦ hterm_int i).const_mul
    ((k + 1 : ℝ)⁻¹)

private lemma integrable_viGap_stream {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {νξ : Measure Ξ}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ν Lν σ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (L₀ : Ω → ℝ) {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hL₀_meas : Measurable L₀) (hξZ_meas : ∀ i, Measurable (ξZ i))
    (hξW_meas : ∀ i, Measurable (ξW i)) (D : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ viGap Q g
      (stochUMPAvg Q gStoch D z₀ (L₀ ω) (ξZ · ω) (ξW · ω) k)) μ := by
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨D', _, hD'⟩ := exists_isDiameterBounded_of_isBounded hQ_comp.isBounded
  have hgap_m := measurable_viGap_stochUMPAvg hQ_comp hQ_conv hQ_ne hg_holder
    horacle.measurable_uncurry D z₀ hL₀_meas hξZ_meas hξW_meas k
  refine (integrable_const ((‖g z₀‖ + Lν * D' ^ ν) * D')).mono' hgap_m.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hmem := stochUMPAvg_mem hQ_comp hQ_conv hQ_ne (Q := Q) (gStoch := gStoch) (D := D)
    (z₀ := z₀) (L₀ := L₀ ω) (ξZ := (ξZ · ω)) (ξW := (ξW · ω)) k
  rw [Real.norm_of_nonneg (viGap_nonneg hmem (bddAbove_viGap_image_of_isHolderOn hQ_comp
    hg_holder _))]
  exact viGap_le_of_isHolderOn hD' hg_holder hz₀ hmem

private lemma oracle_cross_wy_stream {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D σ : ℝ} {z₀ y : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q) (hy : y ∈ Q)
    (hD_bdd : IsDiameterBounded Q D) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hinit_meas : Measurable initFn) (hξ₀_meas : Measurable ξ₀)
    (hξZ_meas : ∀ i, Measurable (ξZ i)) (hξW_meas : ∀ i, Measurable (ξW i))
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (i : ℕ) :
    Integrable (fun ω ↦
        ⟪stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i - y,
          gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
            g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)⟫_ℝ) μ ∧
      ∫ ω, ⟪stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i - y,
          gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
            g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)⟫_ℝ ∂μ = 0 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  let Wi : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i
  have hWi_m : Measurable Wi := measurable_stochUMPW hQ_comp hQ_conv hQ_ne
    horacle.measurable_uncurry D z₀ (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas i
  have hWi_mem : ∀ ω, Wi ω ∈ Q := fun _ ↦ stochUMPW_mem hQ_comp hQ_conv hQ_ne i
  have hnorm_int : Integrable (fun ω ↦ ‖Wi ω - y‖) μ :=
    (integrable_const D).mono' (hWi_m.sub measurable_const).norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hD_bdd _ (hWi_mem ω) y hy)
  have hφ : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x - y, x)) :=
    (measurable_id.sub measurable_const).prodMk measurable_id
  have hindW := (indepFun_stochUMPStream_W (D := D) (z₀ := z₀) hQ_comp hQ_conv hQ_ne
    horacle.measurable_uncurry hinit_meas hξ₀_meas hξZ_meas hξW_meas h_indep i).comp
    hφ (measurable_id (α := Ξ))
  exact horacle.integrable_inner_sub_and_integral_eq_zero
    (X := fun ω ↦ (Wi ω - y, Wi ω)) (Y := ξW i) hQ_comp
    ((hWi_m.sub measurable_const).prodMk hWi_m) hWi_mem hnorm_int (hξW_law i) hindW

private lemma martingale_diff_orth_stream {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D σ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hinit_meas : Measurable initFn) (hξ₀_meas : Measurable ξ₀)
    (hξZ_meas : ∀ i, Measurable (ξZ i)) (hξW_meas : ∀ i, Measurable (ξW i))
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) {j i : ℕ} (hji : j < i) :
    Integrable (fun ω ↦
        ⟪gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) j) (ξW j ω) -
            g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) j),
          gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
            g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)⟫_ℝ) μ ∧
      ∫ ω, ⟪gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) j) (ξW j ω) -
            g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) j),
          gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
            g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)⟫_ℝ ∂μ = 0 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  obtain ⟨gMeas, hgMeas_meas, hgMeas_eq⟩ := exists_measurable_oracleMean horacle
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun m ω ↦ stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) m
  let Δj : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ gStoch (W j ω) (ξW j ω) - g (W j ω)
  have hW_m : ∀ m, Measurable (W m) := fun m ↦ measurable_stochUMPW hQ_comp hQ_conv hQ_ne
    horacle.measurable_uncurry D z₀ (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas m
  have hW_mem : ∀ m ω, W m ω ∈ Q := fun m _ ↦ stochUMPW_mem hQ_comp hQ_conv hQ_ne m
  have hΔj_sq := horacle.integrable_norm_sub_sq_and_integral_le (X := W j) (Y := ξW j) hQ_comp
    (hW_m j) (hW_mem j) (hξW_law j)
    (indepFun_stochUMPStream_W (D := D) (z₀ := z₀) hQ_comp hQ_conv hQ_ne
      horacle.measurable_uncurry hinit_meas hξ₀_meas hξZ_meas hξW_meas h_indep j)
  have hΔj_m : Measurable Δj := by
    have heq : Δj = fun ω ↦ gStoch (W j ω) (ξW j ω) - gMeas (W j ω) :=
      funext fun ω ↦ by rw [show Δj ω = gStoch (W j ω) (ξW j ω) - g (W j ω) from rfl,
        hgMeas_eq _ (hW_mem j ω)]
    rw [heq]
    exact (horacle.measurable_uncurry.comp ((hW_m j).prodMk (hξW_meas j))).sub
      (hgMeas_meas.comp (hW_m j))
  have hΔj_norm_int : Integrable (fun ω ↦ ‖Δj ω‖) μ :=
    ((integrable_const (1 : ℝ)).add hΔj_sq.1).mono' hΔj_m.norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        nlinarith [sq_nonneg (‖Δj ω‖ - 1 / 2)])
  have hj1 : 2 * j + 1 < 2 * i + 2 := by omega
  have hj2 : 2 * j + 2 < 2 * i + 2 := by omega
  have hi1 : 2 * i + 1 < 2 * i + 2 := by omega
  let wjF : (Finset.range (2 * i + 2) → Ξ) → EuclideanSpace ℝ (Fin n) := fun r ↦
    stochUMPHistW Q gStoch D z₀ j (stochUMPRangeHist initFn j (2 * i + 2) hj1.le r,
      r ⟨2 * j + 1, Finset.mem_range.mpr hj1⟩)
  let wiF : (Finset.range (2 * i + 2) → Ξ) → EuclideanSpace ℝ (Fin n) := fun r ↦
    stochUMPHistW Q gStoch D z₀ i (stochUMPRangeHist initFn i (2 * i + 2) hi1.le r,
      r ⟨2 * i + 1, Finset.mem_range.mpr hi1⟩)
  let F : (Finset.range (2 * i + 2) → Ξ) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun r ↦
    (gStoch (wjF r) (r ⟨2 * j + 2, Finset.mem_range.mpr hj2⟩) - gMeas (wjF r), wiF r)
  have hwj_m : Measurable wjF :=
    (measurable_stochUMPHistW hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry D z₀ j).comp
      ((measurable_stochUMPRangeHist (Ξ := Ξ) hinit_meas j (2 * i + 2) hj1.le).prodMk
        (measurable_pi_apply _))
  have hwi_m : Measurable wiF :=
    (measurable_stochUMPHistW hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry D z₀ i).comp
      ((measurable_stochUMPRangeHist (Ξ := Ξ) hinit_meas i (2 * i + 2) hi1.le).prodMk
        (measurable_pi_apply _))
  have hF_m : Measurable F :=
    ((horacle.measurable_uncurry.comp (hwj_m.prodMk (measurable_pi_apply _))).sub
      (hgMeas_meas.comp hwj_m)).prodMk hwi_m
  have hind := indepFun_stochUMPStream_range hξ₀_meas hξZ_meas hξW_meas h_indep (2 * i + 2) hF_m
  have hlhs : (fun ω ↦ F (fun idx ↦ stochUMPStream ξ₀ ξZ ξW idx ω)) =
      fun ω ↦ (Δj ω, W i ω) :=
    funext fun ω ↦ by
      have hwj_eq : wjF (fun idx ↦ stochUMPStream ξ₀ ξZ ξW idx ω) = W j ω := by
        dsimp only [wjF, W]
        rw [stochUMPRangeHist_stochUMPStream,
          congr_fun (stochUMPStream_odd ξ₀ ξZ ξW j) ω,
          ← stochUMPW_eq_stochUMPHistW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) j]
      have hwi_eq : wiF (fun idx ↦ stochUMPStream ξ₀ ξZ ξW idx ω) = W i ω := by
        dsimp only [wiF, W]
        rw [stochUMPRangeHist_stochUMPStream,
          congr_fun (stochUMPStream_odd ξ₀ ξZ ξW i) ω,
          ← stochUMPW_eq_stochUMPHistW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i]
      dsimp only [F, Δj]
      rw [hwj_eq, hwi_eq, congr_fun (stochUMPStream_even ξ₀ ξZ ξW j) ω,
        hgMeas_eq _ (hW_mem j ω)]
  have hind' : IndepFun (fun ω ↦ (Δj ω, W i ω)) (ξW i) μ := by
    rwa [hlhs, stochUMPStream_even] at hind
  exact horacle.integrable_inner_sub_and_integral_eq_zero (X := fun ω ↦ (Δj ω, W i ω))
    (Y := ξW i) hQ_comp (hΔj_m.prodMk (hW_m i)) (hW_mem i) hΔj_norm_int (hξW_law i) hind'

private lemma martingale_sum_sq_stream {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D σ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hinit_meas : Measurable initFn) (hξ₀_meas : Measurable ξ₀)
    (hξZ_meas : ∀ i, Measurable (ξZ i)) (hξW_meas : ∀ i, Measurable (ξW i))
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (m : ℕ) :
    Integrable (fun ω ↦ ‖∑ i ∈ Finset.range (m + 1),
        (gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
          g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i))‖ ^ 2) μ ∧
      ∫ ω, ‖∑ i ∈ Finset.range (m + 1),
          (gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
            g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i))‖ ^ 2 ∂μ ≤
        (m + 1 : ℝ) * σ ^ 2 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  let Δ : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦
    gStoch (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (ξW i ω) -
      g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i)
  have hΔ_sq : ∀ i, Integrable (fun ω ↦ ‖Δ i ω‖ ^ 2) μ ∧ ∫ ω, ‖Δ i ω‖ ^ 2 ∂μ ≤ σ ^ 2 :=
    fun i ↦ horacle.integrable_norm_sub_sq_and_integral_le
      (X := fun ω ↦ stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i) (Y := ξW i)
      hQ_comp (measurable_stochUMPW hQ_comp hQ_conv hQ_ne horacle.measurable_uncurry D z₀
        (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas i)
      (fun _ ↦ stochUMPW_mem hQ_comp hQ_conv hQ_ne i) (hξW_law i)
      (indepFun_stochUMPStream_W (D := D) (z₀ := z₀) hQ_comp hQ_conv hQ_ne
        horacle.measurable_uncurry hinit_meas hξ₀_meas hξZ_meas hξW_meas h_indep i)
  suffices h : ∀ m : ℕ, Integrable (fun ω ↦ ‖∑ i ∈ Finset.range (m + 1), Δ i ω‖ ^ 2) μ ∧
      ∫ ω, ‖∑ i ∈ Finset.range (m + 1), Δ i ω‖ ^ 2 ∂μ ≤ (m + 1 : ℝ) * σ ^ 2 from h m
  intro m
  induction m with
  | zero => simpa using hΔ_sq 0
  | succ l ih =>
    let Sl : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ∑ i ∈ Finset.range (l + 1), Δ i ω
    have ih1 : Integrable (fun ω ↦ ‖Sl ω‖ ^ 2) μ := ih.1
    have ih2 : ∫ ω, ‖Sl ω‖ ^ 2 ∂μ ≤ (l + 1 : ℝ) * σ ^ 2 := ih.2
    have horth : ∀ j ∈ Finset.range (l + 1),
        Integrable (fun ω ↦ ⟪Δ j ω, Δ (l + 1) ω⟫_ℝ) μ ∧
          ∫ ω, ⟪Δ j ω, Δ (l + 1) ω⟫_ℝ ∂μ = 0 :=
      fun j hj ↦ martingale_diff_orth_stream hQ_comp hQ_conv hz₀ horacle hinit_meas hξ₀_meas
        hξZ_meas hξW_meas h_indep hξW_law (Finset.mem_range.mp hj)
    have hsum_inner : (fun ω ↦ ⟪Sl ω, Δ (l + 1) ω⟫_ℝ) =
        fun ω ↦ ∑ j ∈ Finset.range (l + 1), ⟪Δ j ω, Δ (l + 1) ω⟫_ℝ :=
      funext fun _ ↦ sum_inner _ _ _
    have hcross_int : Integrable (fun ω ↦ 2 * ⟪Sl ω, Δ (l + 1) ω⟫_ℝ) μ := by
      have heq : (fun ω ↦ 2 * ⟪Sl ω, Δ (l + 1) ω⟫_ℝ) =
          fun ω ↦ 2 * ∑ j ∈ Finset.range (l + 1), ⟪Δ j ω, Δ (l + 1) ω⟫_ℝ :=
        funext fun _ ↦ by dsimp only [Sl]; rw [sum_inner]
      rw [heq]
      exact (integrable_finsetSum _ fun j hj ↦ (horth j hj).1).const_mul 2
    have hcross_zero : ∫ ω, (2 * ⟪Sl ω, Δ (l + 1) ω⟫_ℝ) ∂μ = 0 := by
      rw [integral_const_mul, hsum_inner, integral_finsetSum _ fun j hj ↦ (horth j hj).1]
      simp only [Finset.sum_eq_zero fun j hj ↦ (horth j hj).2, mul_zero]
    have h12_int : Integrable (fun ω ↦ ‖Sl ω‖ ^ 2 + 2 * ⟪Sl ω, Δ (l + 1) ω⟫_ℝ) μ :=
      ih1.add hcross_int
    have hexp_fn : (fun ω ↦ ‖∑ i ∈ Finset.range (l + 1 + 1), Δ i ω‖ ^ 2) =
        fun ω ↦ (‖Sl ω‖ ^ 2 + 2 * ⟪Sl ω, Δ (l + 1) ω⟫_ℝ) + ‖Δ (l + 1) ω‖ ^ 2 :=
      funext fun _ ↦ by rw [Finset.sum_range_succ, norm_add_sq_real]
    rw [hexp_fn]
    refine ⟨h12_int.add (hΔ_sq (l + 1)).1, ?_⟩
    rw [integral_add h12_int (hΔ_sq (l + 1)).1,
      integral_add ih1 hcross_int, hcross_zero, add_zero]
    push_cast
    linarith [ih2, (hΔ_sq (l + 1)).2]

private lemma gap_and_weak_sum_stream {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {D ν Lν σ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {initFn : Ξ → ℝ} {ξ₀ : Ω → Ξ} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (hinit_meas : Measurable initFn) (hinit_nn : ∀ ξ, 0 ≤ initFn ξ)
    (hξ₀_meas : Measurable ξ₀)
    (hξZ_meas : ∀ i, Measurable (ξZ i)) (hξW_meas : ∀ i, Measurable (ξW i))
    (hinit_int : Integrable (fun ω ↦ initFn (ξ₀ ω)) μ)
    (h_indep : iIndepFun (stochUMPStream ξ₀ ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    (∀ y ∈ Q,
      ∫ ω, (((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1),
          ⟪g (stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i),
            stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i - y⟫_ℝ) ∂μ ≤
        2 * D ^ 2 *
          (∫ ω, stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1) ∂μ) /
          (k + 1 : ℝ)) ∧
    (IsMonotoneOn Q g →
      ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k) ∂μ ≤
        2 * D ^ 2 *
          (∫ ω, stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1) ∂μ) /
          (k + 1 : ℝ) + D * σ / Real.sqrt (k + 1 : ℝ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hQ_ne : Q.Nonempty := ⟨z₀, hz₀⟩
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun i ω ↦ stochUMPW Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) i
  let Lk1 : Ω → ℝ := fun ω ↦ stochUMPL Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) (k + 1)
  let Δ : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦ gStoch (W i ω) (ξW i ω) - g (W i ω)
  have hW_mem : ∀ i ω, W i ω ∈ Q := fun i _ ↦ stochUMPW_mem hQ_comp hQ_conv hQ_ne i
  have hLk1_int : Integrable Lk1 μ :=
    (integrable_and_integral_stochUMPL_stochUMPStream hQ_comp hQ_conv hz₀ hD hD_bdd hg_holder
      horacle hinit_meas hinit_nn hξ₀_meas hξZ_meas hξW_meas hinit_int h_indep hξZ_law
      hξW_law).1 (k + 1)
  have hcross_wy : ∀ (y : EuclideanSpace ℝ (Fin n)), y ∈ Q → ∀ i : ℕ,
      Integrable (fun ω ↦ ⟪W i ω - y, Δ i ω⟫_ℝ) μ ∧ ∫ ω, ⟪W i ω - y, Δ i ω⟫_ℝ ∂μ = 0 :=
    fun y hy i ↦ oracle_cross_wy_stream hQ_comp hQ_conv hz₀ hy hD_bdd horacle hinit_meas
      hξ₀_meas hξZ_meas hξW_meas h_indep hξW_law i
  have hweak : ∀ y ∈ Q,
      ∫ ω, (((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1), ⟪g (W i ω), W i ω - y⟫_ℝ) ∂μ ≤
        2 * D ^ 2 * (∫ ω, Lk1 ω ∂μ) / (k + 1 : ℝ) := by
    intro y hy
    have hsum_g_int : Integrable
        (fun ω ↦ ((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1), ⟪g (W i ω), W i ω - y⟫_ℝ) μ :=
      integrable_avg_inner_stream μ (fun ω ↦ initFn (ξ₀ ω)) hQ_comp hQ_conv hz₀ hy hg_holder
        horacle (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas D k
    have hsum_Δ_int := integrable_finsetSum (Finset.range (k + 1)) fun i _ ↦ (hcross_wy y hy i).1
    have hmaj_int : Integrable (fun ω ↦ ((k + 1 : ℝ)⁻¹) *
        (2 * D ^ 2 * Lk1 ω - ∑ i ∈ Finset.range (k + 1), ⟪W i ω - y, Δ i ω⟫_ℝ)) μ :=
      ((hLk1_int.const_mul (2 * D ^ 2)).sub hsum_Δ_int).const_mul ((k + 1 : ℝ)⁻¹)
    have hpt : ∀ ω, ((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1), ⟪g (W i ω), W i ω - y⟫_ℝ ≤
        ((k + 1 : ℝ)⁻¹) *
          (2 * D ^ 2 * Lk1 ω - ∑ i ∈ Finset.range (k + 1), ⟪W i ω - y, Δ i ω⟫_ℝ) := fun ω ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hly := sum_inner_stochUMPW_sub_le (gStoch := gStoch) hQ_comp hQ_conv hz₀ hy hD hD_bdd
        (hinit_nn (ξ₀ ω)) (ξZ := (ξZ · ω)) (ξW := (ξW · ω)) k
      have hsplit : ∑ i ∈ Finset.range (k + 1), ⟪gStoch (W i ω) (ξW i ω), W i ω - y⟫_ℝ =
          (∑ i ∈ Finset.range (k + 1), ⟪g (W i ω), W i ω - y⟫_ℝ) +
            ∑ i ∈ Finset.range (k + 1), ⟪W i ω - y, Δ i ω⟫_ℝ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm (Δ i ω) (W i ω - y), ← inner_add_left]
        dsimp only [Δ]; congr 1; abel
      change ∑ i ∈ Finset.range (k + 1), ⟪gStoch (W i ω) (ξW i ω), W i ω - y⟫_ℝ ≤
        2 * D ^ 2 * Lk1 ω at hly
      linarith
    refine (integral_mono hsum_g_int hmaj_int hpt).trans_eq ?_
    rw [integral_const_mul, integral_sub (hLk1_int.const_mul _) hsum_Δ_int,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ (hcross_wy y hy i).1]
    simp only [(hcross_wy y hy _).2, Finset.sum_const_zero, sub_zero]; ring
  refine ⟨hweak, fun hg_mono ↦ ?_⟩
  have hmart_sq := martingale_sum_sq_stream (D := D) hQ_comp hQ_conv hz₀ horacle hinit_meas
    hξ₀_meas hξZ_meas hξW_meas h_indep hξW_law k
  obtain ⟨hmart_int_raw, hmart_le_raw⟩ := integrable_sqrt_and_integral_le
    (S := fun ω ↦ ‖∑ i ∈ Finset.range (k + 1), Δ i ω‖ ^ 2) (B := Real.sqrt (k + 1 : ℝ) * σ)
    (fun _ ↦ sq_nonneg _) hmart_sq.1 (mul_nonneg (Real.sqrt_nonneg _) horacle.sigma_nonneg)
    (hmart_sq.2.trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]))
  have hsqrt_norm : (fun ω ↦ Real.sqrt (‖∑ i ∈ Finset.range (k + 1), Δ i ω‖ ^ 2)) =
      fun ω ↦ ‖∑ i ∈ Finset.range (k + 1), Δ i ω‖ :=
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt_norm] at hmart_int_raw hmart_le_raw
  have hsum_z0_int := integrable_finsetSum (Finset.range (k + 1)) fun i _ ↦ (hcross_wy z₀ hz₀ i).1
  have hsub_z0_int : Integrable
      (fun ω ↦ 2 * D ^ 2 * Lk1 ω - ∑ i ∈ Finset.range (k + 1), ⟪W i ω - z₀, Δ i ω⟫_ℝ) μ :=
    (hLk1_int.const_mul (2 * D ^ 2)).sub hsum_z0_int
  let Maj : Ω → ℝ := fun ω ↦ ((k + 1 : ℝ)⁻¹) *
    ((2 * D ^ 2 * Lk1 ω - ∑ i ∈ Finset.range (k + 1), ⟪W i ω - z₀, Δ i ω⟫_ℝ) +
      D * ‖∑ i ∈ Finset.range (k + 1), Δ i ω‖)
  have hMaj_int : Integrable Maj μ :=
    (hsub_z0_int.add (hmart_int_raw.const_mul D)).const_mul ((k + 1 : ℝ)⁻¹)
  have hgap_int := integrable_viGap_stream μ (fun ω ↦ initFn (ξ₀ ω)) hQ_comp hQ_conv hz₀
    hg_holder horacle (hinit_meas.comp hξ₀_meas) hξZ_meas hξW_meas D k
  have hgap_sample : ∀ ω,
      viGap Q g (stochUMPAvg Q gStoch D z₀ (initFn (ξ₀ ω)) (ξZ · ω) (ξW · ω) k) ≤ Maj ω := by
    intro ω
    rw [viGap_le_iff hQ_ne (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_holder _)]
    intro y hy
    rw [stochUMPAvg_def, smul_sum_sub_eq, inner_smul_right, inner_sum]
    have hmono_sum : ∑ i ∈ Finset.range (k + 1), ⟪g y, W i ω - y⟫_ℝ ≤
        ∑ i ∈ Finset.range (k + 1), ⟪g (W i ω), W i ω - y⟫_ℝ :=
      Finset.sum_le_sum fun i _ ↦ by
        have hm := hg_mono.inner_sub_nonpos (hW_mem i ω) hy
        rw [inner_sub_left] at hm; linarith
    refine (mul_le_mul_of_nonneg_left hmono_sum (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hly := sum_inner_stochUMPW_sub_le (gStoch := gStoch) hQ_comp hQ_conv hz₀ hy hD hD_bdd
      (hinit_nn (ξ₀ ω)) (ξZ := (ξZ · ω)) (ξW := (ξW · ω)) k
    have hsplit : ∑ i ∈ Finset.range (k + 1), ⟪gStoch (W i ω) (ξW i ω), W i ω - y⟫_ℝ =
        (∑ i ∈ Finset.range (k + 1), ⟪g (W i ω), W i ω - y⟫_ℝ) +
          ∑ i ∈ Finset.range (k + 1), ⟪W i ω - z₀, Δ i ω⟫_ℝ -
          ⟪∑ i ∈ Finset.range (k + 1), Δ i ω, y - z₀⟫_ℝ := by
      rw [sum_inner, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwy : W i ω - y = (W i ω - z₀) - (y - z₀) := by abel
      rw [hwy, inner_sub_right (gStoch (W i ω) (ξW i ω)), inner_sub_right (g (W i ω)),
        real_inner_comm (Δ i ω) (W i ω - z₀)]
      have h1 : ⟪gStoch (W i ω) (ξW i ω), W i ω - z₀⟫_ℝ - ⟪g (W i ω), W i ω - z₀⟫_ℝ =
          ⟪Δ i ω, W i ω - z₀⟫_ℝ := by rw [← inner_sub_left]
      have h2 : ⟪gStoch (W i ω) (ξW i ω), y - z₀⟫_ℝ - ⟪g (W i ω), y - z₀⟫_ℝ =
          ⟪Δ i ω, y - z₀⟫_ℝ := by rw [← inner_sub_left]
      linarith
    have hcs : ⟪∑ i ∈ Finset.range (k + 1), Δ i ω, y - z₀⟫_ℝ ≤
        D * ‖∑ i ∈ Finset.range (k + 1), Δ i ω‖ := by
      have h1 := real_inner_le_norm (∑ i ∈ Finset.range (k + 1), Δ i ω) (y - z₀)
      have h2 := mul_le_mul_of_nonneg_left (hD_bdd y hy z₀ hz₀)
        (norm_nonneg (∑ i ∈ Finset.range (k + 1), Δ i ω))
      linarith
    change ∑ i ∈ Finset.range (k + 1), ⟪gStoch (W i ω) (ξW i ω), W i ω - y⟫_ℝ ≤
      2 * D ^ 2 * Lk1 ω at hly
    linarith
  refine (integral_mono hgap_int hMaj_int hgap_sample).trans ?_
  dsimp only [Maj]
  rw [integral_const_mul, integral_add hsub_z0_int (hmart_int_raw.const_mul D),
    integral_sub (hLk1_int.const_mul (2 * D ^ 2)) hsum_z0_int, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ ↦ (hcross_wy z₀ hz₀ i).1]
  simp only [(hcross_wy z₀ hz₀ _).2, Finset.sum_const_zero, sub_zero]
  have hmul : ((k + 1 : ℝ)⁻¹) * (D * ∫ ω, ‖∑ i ∈ Finset.range (k + 1), Δ i ω‖ ∂μ) ≤
      D * σ / Real.sqrt (k + 1 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmart_le_raw hD.le)
      (by positivity : 0 ≤ (k + 1 : ℝ)⁻¹)
    refine h1.trans_eq ?_
    have hne : Real.sqrt (k + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hkne : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne, hkne]; rw [Real.sq_sqrt (by positivity)]
  change ((k + 1 : ℝ)⁻¹) * (2 * D ^ 2 * ∫ ω, Lk1 ω ∂μ +
      D * ∫ ω, ‖∑ i ∈ Finset.range (k + 1), Δ i ω‖ ∂μ) ≤
    2 * D ^ 2 * (∫ ω, Lk1 ω ∂μ) / (k + 1 : ℝ) + D * σ / Real.sqrt (k + 1 : ℝ)
  linarith [show ((k + 1 : ℝ)⁻¹) * (2 * D ^ 2 * ∫ ω, Lk1 ω ∂μ) =
    2 * D ^ 2 * (∫ ω, Lk1 ω ∂μ) / (k + 1 : ℝ) by ring]

private lemma combine_viGap_rate {D ν Lν σ EL E0 : ℝ} (hD : 0 < D) (k : ℕ)
    (hEL : EL ≤ 8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
      (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + E0) :
    2 * D ^ 2 * EL / (k + 1 : ℝ) + D * σ / Real.sqrt (k + 1 : ℝ) ≤
      16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
        33 * D * σ / Real.sqrt (k + 1 : ℝ) + 2 * D ^ 2 * E0 / (k + 1 : ℝ) := by
  have hk1 : 0 < (k + 1 : ℝ) := by positivity
  have hstep1 : 2 * D ^ 2 * EL / (k + 1 : ℝ) ≤
      2 * D ^ 2 * (8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
        (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + E0) / (k + 1 : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEL (by positivity)) hk1.le
  have ht1 : 2 * D ^ 2 * (8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν) / (k + 1 : ℝ) =
      16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) := by
    have hD2_rpow : (D ^ 2) ^ ((1 - ν) / 2) = D ^ (1 - ν) := by
      rw [← Real.rpow_two D, ← Real.rpow_mul hD.le, show (2 : ℝ) * ((1 - ν) / 2) = 1 - ν by ring]
    rw [Real.div_rpow hk1.le (sq_nonneg D), hD2_rpow]
    have hD_add : D ^ (1 + ν) * D ^ (1 - ν) = D ^ 2 := by
      rw [← Real.rpow_add hD, show 1 + ν + (1 - ν) = 2 by ring, Real.rpow_two]
    have hk_add : (k + 1 : ℝ) ^ ((1 - ν) / 2) * (k + 1 : ℝ) ^ ((1 + ν) / 2) = k + 1 := by
      rw [← Real.rpow_add hk1, show (1 - ν) / 2 + (1 + ν) / 2 = 1 by ring, Real.rpow_one]
    have hDn : D ^ (1 - ν) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have hkn : (k + 1 : ℝ) ^ ((1 + ν) / 2) ≠ 0 := (Real.rpow_pos_of_pos hk1 _).ne'
    rw [div_eq_div_iff hk1.ne' hkn]
    have hlhs : 2 * D ^ 2 * (8 * ((k + 1 : ℝ) ^ ((1 - ν) / 2) / D ^ (1 - ν)) * Lν) *
        (k + 1 : ℝ) ^ ((1 + ν) / 2) =
        16 * (D ^ 2 / D ^ (1 - ν)) * Lν *
          ((k + 1 : ℝ) ^ ((1 - ν) / 2) * (k + 1 : ℝ) ^ ((1 + ν) / 2)) := by ring
    have hD_div : D ^ 2 / D ^ (1 - ν) = D ^ (1 + ν) := by
      rw [← hD_add, mul_div_cancel_right₀ _ hDn]
    rw [hlhs, hD_div, hk_add]
  have ht2 : 2 * D ^ 2 * ((16 * Real.sqrt (k + 1 : ℝ) / D) * σ) / (k + 1 : ℝ) +
      D * σ / Real.sqrt (k + 1 : ℝ) = 33 * D * σ / Real.sqrt (k + 1 : ℝ) := by
    have hsn : Real.sqrt (k + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
    field_simp [hD.ne', hk1.ne', hsn]; rw [Real.sq_sqrt hk1.le]; ring
  linarith [(by ring :
    2 * D ^ 2 * (8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
      (16 * Real.sqrt (k + 1 : ℝ) / D) * σ + E0) / (k + 1 : ℝ) =
    2 * D ^ 2 * (8 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν) / (k + 1 : ℝ) +
      2 * D ^ 2 * ((16 * Real.sqrt (k + 1 : ℝ) / D) * σ) / (k + 1 : ℝ) +
      2 * D ^ 2 * E0 / (k + 1 : ℝ))]

private lemma tendsto_stochUMP_rate_zero {D ν Lν σ C : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun k : ℕ ↦
        16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
          33 * D * σ / Real.sqrt (k + 1 : ℝ) +
          2 * D ^ 2 * C / (k + 1 : ℝ))
      atTop (𝓝 0) := by
  have ha : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ht1 : Tendsto (fun k : ℕ ↦ 16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ ((1 + ν) / 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by linarith : 0 < (1 + ν) / 2)).comp ha)
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := 16 * D ^ (1 + ν) * Lν)).mul hr
  have ht2 : Tendsto (fun k : ℕ ↦ 33 * D * σ / Real.sqrt (k + 1 : ℝ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun k : ℕ ↦ (Real.sqrt (k + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ha)
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := 33 * D * σ)).mul hr
  have ht3 : Tendsto (fun k : ℕ ↦ 2 * D ^ 2 * C / (k + 1 : ℝ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ha
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := 2 * D ^ 2 * C)).mul hr
  simpa only [add_zero] using (ht1.add ht2).add ht3

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {νξ : Measure Ξ} [IsProbabilityMeasure νξ]
  {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {gStoch : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {D ν Lν σ L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}

/-- Automatic Bochner integrability of the ergodic weak comparator sum
`ω ↦ (k + 1)⁻¹ * ∑_{i=0}^k ⟪g w_i(ω), w_i(ω) - y⟫_ℝ` for any fixed `y ∈ Q`. -/
theorem integrable_avg_inner_stochUMPW {y : EuclideanSpace ℝ (Fin n)} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q) (hy : y ∈ Q)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    Integrable (fun ω ↦ ((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1),
      ⟪g (stochUMPW Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) i),
        stochUMPW Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) i - y⟫_ℝ) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨_, ξZ', ξW', hZ_m, hW_m, _, _, _, hae⟩ :=
    ae_mk_stochUMPStream_of_pair h_indep hξZ_law hξW_law
  refine (integrable_avg_inner_stream μ (fun _ ↦ L₀) hQ_comp hQ_conv hz₀ hy hg_holder horacle
    measurable_const hZ_m hW_m D k).congr ?_
  filter_upwards [hae] with _ ⟨h1, h2⟩
  simp only [h1, h2]

/-- Expected weak comparator sum bound for any fixed deterministic `y ∈ Q`:
`𝔼[(k + 1)⁻¹ * ∑_{i=0}^k ⟪g w_i, w_i - y⟫_ℝ] ≤ 2 * D ^ 2 * 𝔼[L_{k+1}] / (k + 1)`. -/
theorem integral_avg_inner_stochUMPW_le {y : EuclideanSpace ℝ (Fin n)} {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q) (hy : y ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    ∫ ω, (((k + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (k + 1),
        ⟪g (stochUMPW Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) i),
          stochUMPW Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) i - y⟫_ℝ) ∂μ ≤
      2 * D ^ 2 * (∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) (k + 1) ∂μ) /
        (k + 1 : ℝ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨ξc, ξZ', ξW', hZ_m, hW_m, hind', hZ_l, hW_l, hae⟩ :=
    ae_mk_stochUMPStream_of_pair h_indep hξZ_law hξW_law
  have hle' := (gap_and_weak_sum_stream (ξ₀ := fun _ ↦ ξc) hQ_comp hQ_conv hz₀ hD hD_bdd
    hg_holder horacle measurable_const (fun _ ↦ hL₀) measurable_const hZ_m hW_m
    (integrable_const L₀) hind' hZ_l hW_l k).1 y hy
  have heqL : ∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ' · ω) (ξW' · ω) (k + 1) ∂μ =
      ∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) (k + 1) ∂μ :=
    integral_congr_ae (by filter_upwards [hae] with _ ⟨h1, h2⟩; rw [h1, h2])
  rw [heqL] at hle'
  refine (integral_congr_ae ?_).trans_le hle'
  filter_upwards [hae] with _ ⟨h1, h2⟩
  simp only [h1, h2]

/-- Automatic Bochner integrability of `ω ↦ viGap Q g (stochUMPAvg ... k)` across all
`ν ∈ [0, 1]`. -/
theorem integrable_viGap_stochUMPAvg {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    Integrable (fun ω ↦ viGap Q g (stochUMPAvg Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨_, ξZ', ξW', hZ_m, hW_m, _, _, _, hae⟩ :=
    ae_mk_stochUMPStream_of_pair h_indep hξZ_law hξW_law
  refine (integrable_viGap_stream μ (fun _ ↦ L₀) hQ_comp hQ_conv hz₀ hg_holder horacle
    measurable_const hZ_m hW_m D k).congr ?_
  filter_upwards [hae] with _ ⟨h1, h2⟩
  rw [h1, h2]

/-- Modular expected strong restricted-gap bound in terms of `𝔼[L_{k+1}]` and the martingale-noise
term `D * σ / √(k + 1)`. -/
theorem integral_viGap_stochUMPAvg_le_of_expected_L {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_mono : IsMonotoneOn Q g) (hg_holder : IsHolderOn Q ν Lν g)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k) ∂μ ≤
      2 * D ^ 2 * (∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) (k + 1) ∂μ) /
        (k + 1 : ℝ) + D * σ / Real.sqrt (k + 1 : ℝ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨ξc, ξZ', ξW', hZ_m, hW_m, hind', hZ_l, hW_l, hae⟩ :=
    ae_mk_stochUMPStream_of_pair h_indep hξZ_law hξW_law
  have hle' := (gap_and_weak_sum_stream (ξ₀ := fun _ ↦ ξc) hQ_comp hQ_conv hz₀ hD hD_bdd
    hg_holder horacle measurable_const (fun _ ↦ hL₀) measurable_const hZ_m hW_m
    (integrable_const L₀) hind' hZ_l hW_l k).2 hg_mono
  have heqL : ∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ' · ω) (ξW' · ω) (k + 1) ∂μ =
      ∫ ω, stochUMPL Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) (k + 1) ∂μ :=
    integral_congr_ae (by filter_upwards [hae] with _ ⟨h1, h2⟩; rw [h1, h2])
  rw [heqL] at hle'
  refine (integral_congr_ae ?_).trans_le hle'
  filter_upwards [hae] with _ ⟨h1, h2⟩
  rw [h1, h2]

/-- Expected strong restricted-gap convergence rate of the stochastic UMP method for deterministic
`0 ≤ L₀` across all `ν ∈ [0, 1]` and all `k : ℕ`. -/
theorem integral_viGap_stochUMPAvg_le {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_mono : IsMonotoneOn Q g) (hg_holder : IsHolderOn Q ν Lν g)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) (k : ℕ) :
    ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k) ∂μ ≤
      16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
        33 * D * σ / Real.sqrt (k + 1 : ℝ) + 2 * D ^ 2 * L₀ / (k + 1 : ℝ) :=
  (integral_viGap_stochUMPAvg_le_of_expected_L hQ_comp hQ_conv hz₀ hD hD_bdd hL₀ hg_mono
    hg_holder horacle h_indep hξZ_law hξW_law k).trans <|
    combine_viGap_rate hD k
      (integral_stochUMPL_le hQ_comp hQ_conv hz₀ hD hD_bdd hL₀ hg_holder horacle
        h_indep hξZ_law hξW_law k)

/-- Asymptotic convergence `𝔼[viGap Q g (stochUMPAvg ... k)] → 0` as `k → ∞` for deterministic
`0 ≤ L₀` across all `ν ∈ [0, 1]`. -/
theorem tendsto_integral_viGap_stochUMPAvg_zero {ξZ ξW : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D) (hL₀ : 0 ≤ L₀)
    (hg_mono : IsMonotoneOn Q g) (hg_holder : IsHolderOn Q ν Lν g)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun (Sum.elim ξZ ξW) μ)
    (hξZ_law : ∀ i, IdentDistrib (ξZ i) id μ νξ)
    (hξW_law : ∀ i, IdentDistrib (ξW i) id μ νξ) :
    Tendsto (fun k ↦ ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ L₀ (ξZ · ω) (ξW · ω) k) ∂μ)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_stochUMP_rate_zero hg_holder.nu_nonneg)
    (fun k ↦ integral_nonneg fun _ ↦ viGap_nonneg (stochUMPAvg_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ k)
      (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_holder _))
    (fun k ↦ integral_viGap_stochUMPAvg_le hQ_comp hQ_conv hz₀ hD hD_bdd hL₀ hg_mono hg_holder
      horacle h_indep hξZ_law hξW_law k)

omit [IsProbabilityMeasure νξ] in
/-- Automatic Bochner integrability of `ω ↦ viGap Q g (stochUMPAvg ... k)` with sampled initial
scale `L₀(ω) = stochUMPInitL gStoch z₀ (ξ 0 ω)`. -/
theorem integrable_viGap_stochUMPAvg_init {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hg_holder : IsHolderOn Q ν Lν g) (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) (k : ℕ) :
    Integrable (fun ω ↦ viGap Q g
      (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨ξ', hξ'_m, _, _, hae⟩ := ae_mk_stochUMPStream h_indep hξ_law
  have hinit_m : Measurable (stochUMPInitL gStoch z₀) := (horacle.measurable_apply z₀).norm
  refine (integrable_viGap_stream μ (fun ω ↦ stochUMPInitL gStoch z₀ (ξ' 0 ω)) hQ_comp hQ_conv
    hz₀ hg_holder horacle (hinit_m.comp (hξ'_m 0))
    (fun i ↦ hξ'_m (2 * i + 1)) (fun i ↦ hξ'_m (2 * i + 2)) D k).congr ?_
  filter_upwards [hae] with ω hω
  rw [congr_fun hω 0,
    show (fun i ↦ ξ (2 * i + 1) ω) = fun i ↦ ξ' (2 * i + 1) ω from
      funext fun i ↦ congr_fun hω (2 * i + 1),
    show (fun i ↦ ξ (2 * i + 2) ω) = fun i ↦ ξ' (2 * i + 2) ω from
      funext fun i ↦ congr_fun hω (2 * i + 2)]

/-- Expected strong restricted-gap convergence rate with sampled initial scale
`L₀(ω) = ‖gStoch z₀ (ξ 0 ω)‖` for an i.i.d. oracle stream `ξ : ℕ → Ω → Ξ`. -/
theorem integral_viGap_stochUMPAvg_init_le {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_mono : IsMonotoneOn Q g) (hg_holder : IsHolderOn Q ν Lν g)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) (k : ℕ) :
    ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ ≤
      16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
        33 * D * σ / Real.sqrt (k + 1 : ℝ) +
        2 * D ^ 2 * (∫ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) ∂μ) / (k + 1 : ℝ) := by
  obtain ⟨ξ', hξ'_m, hps, hξ'_l, hae⟩ := ae_mk_stochUMPStream h_indep hξ_law
  have hinit_m : Measurable (stochUMPInitL gStoch z₀) := (horacle.measurable_apply z₀).norm
  have hinit_int : Integrable (fun ω ↦ stochUMPInitL gStoch z₀ (ξ' 0 ω)) μ :=
    ((hξ'_l 0).comp hinit_m).integrable_iff.mpr (horacle.integrable_norm hz₀)
  have hgap' := (gap_and_weak_sum_stream hQ_comp hQ_conv hz₀ hD hD_bdd hg_holder horacle
    hinit_m (fun _ ↦ stochUMPInitL_nonneg _ _ _) (hξ'_m 0)
    (fun i ↦ hξ'_m (2 * i + 1)) (fun i ↦ hξ'_m (2 * i + 2)) hinit_int hps
    (fun i ↦ hξ'_l (2 * i + 1)) (fun i ↦ hξ'_l (2 * i + 2)) k).2 hg_mono
  have heqL : ∫ ω, stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ' 0 ω))
      (fun i ↦ ξ' (2 * i + 1) ω) (fun i ↦ ξ' (2 * i + 2) ω) (k + 1) ∂μ =
      ∫ ω, stochUMPL Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) (k + 1) ∂μ :=
    integral_congr_ae (by
      filter_upwards [hae] with ω hω
      rw [congr_fun hω 0,
        show (fun i ↦ ξ' (2 * i + 1) ω) = fun i ↦ ξ (2 * i + 1) ω from
          funext fun i ↦ (congr_fun hω (2 * i + 1)).symm,
        show (fun i ↦ ξ' (2 * i + 2) ω) = fun i ↦ ξ (2 * i + 2) ω from
          funext fun i ↦ (congr_fun hω (2 * i + 2)).symm])
  rw [heqL] at hgap'
  have heqG : ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
      (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ =
      ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ' 0 ω))
        (fun i ↦ ξ' (2 * i + 1) ω) (fun i ↦ ξ' (2 * i + 2) ω) k) ∂μ :=
    integral_congr_ae (by
      filter_upwards [hae] with ω hω
      rw [congr_fun hω 0,
        show (fun i ↦ ξ (2 * i + 1) ω) = fun i ↦ ξ' (2 * i + 1) ω from
          funext fun i ↦ congr_fun hω (2 * i + 1),
        show (fun i ↦ ξ (2 * i + 2) ω) = fun i ↦ ξ' (2 * i + 2) ω from
          funext fun i ↦ congr_fun hω (2 * i + 2)])
  exact (heqG.trans_le hgap').trans <| combine_viGap_rate hD k
    (integral_stochUMPL_init_le hQ_comp hQ_conv hz₀ hD hD_bdd hg_holder horacle h_indep hξ_law k)

/-- Explicit `‖g z₀‖ + σ` form of `integral_viGap_stochUMPAvg_init_le`. -/
theorem integral_viGap_stochUMPAvg_init_le_norm_add_sigma {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_mono : IsMonotoneOn Q g) (hg_holder : IsHolderOn Q ν Lν g)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) (k : ℕ) :
    ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
        (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ ≤
      16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
        33 * D * σ / Real.sqrt (k + 1 : ℝ) +
        2 * D ^ 2 * (‖g z₀‖ + σ) / (k + 1 : ℝ) := by
  have h1 := integral_viGap_stochUMPAvg_init_le hQ_comp hQ_conv hz₀ hD hD_bdd hg_mono
    hg_holder horacle h_indep hξ_law k
  have hid := ((hξ_law 0).comp (horacle.measurable_apply z₀).norm).integral_eq
  change ∫ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) ∂μ = ∫ ξ', ‖gStoch z₀ ξ'‖ ∂νξ at hid
  have hinit_le : ∫ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) ∂μ ≤ ‖g z₀‖ + σ := by
    linarith [horacle.integral_norm_le hz₀]
  exact h1.trans (by gcongr)

/-- Asymptotic convergence `𝔼[viGap Q g (stochUMPAvg ... k)] → 0` as `k → ∞` with sampled initial
scale `L₀(ω) = stochUMPInitL gStoch z₀ (ξ 0 ω)` across all `ν ∈ [0, 1]`. -/
theorem tendsto_integral_viGap_stochUMPAvg_init_zero {ξ : ℕ → Ω → Ξ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q)
    (hD : 0 < D) (hD_bdd : IsDiameterBounded Q D)
    (hg_mono : IsMonotoneOn Q g) (hg_holder : IsHolderOn Q ν Lν g)
    (horacle : IsStochasticVIOracle Q νξ g gStoch σ)
    (h_indep : iIndepFun ξ μ) (hξ_law : ∀ m, IdentDistrib (ξ m) id μ νξ) :
    Tendsto (fun k ↦ ∫ ω, viGap Q g
        (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
          (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_stochUMP_rate_zero hg_holder.nu_nonneg)
    (fun k ↦ integral_nonneg fun _ ↦ viGap_nonneg (stochUMPAvg_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ k)
      (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_holder _))
    (fun k ↦ integral_viGap_stochUMPAvg_init_le_norm_add_sigma hQ_comp hQ_conv hz₀ hD hD_bdd
      hg_mono hg_holder horacle h_indep hξ_law k)

end ExpectedGapBounds

/-! ### Counterexamples to Unadjusted Formulas and Two-Dimensional Non-Vacuity Witness -/

section CounterexamplesAndWitness

private noncomputable def unifBool : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure unifBool where
  measure_univ := by
    simp only [unifBool, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel] <;> norm_num

private lemma integral_unifBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂unifBool = (2⁻¹ : ℝ) • (f true + f false) := by
  rw [unifBool, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def radSpace : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ unifBool)

private instance : IsProbabilityMeasure radSpace := by unfold radSpace; infer_instance

private def radStream : ℕ → (ℕ → Bool) → Bool := fun m ω ↦ ω m

private lemma iIndepFun_radStream : iIndepFun radStream radSpace :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ unifBool) (X := fun _ b ↦ b) (fun _ ↦ measurable_id)

private lemma identDistrib_radStream (m : ℕ) : IdentDistrib (radStream m) id radSpace unifBool :=
  ⟨(measurable_pi_apply m).aemeasurable, aemeasurable_id, by
    unfold radSpace radStream; rw [Measure.infinitePi_map_eval, Measure.map_id]⟩

private lemma iIndepFun_radStream_pair :
    iIndepFun
      (Sum.elim (fun i ω ↦ radStream (2 * i + 1) ω) (fun i ω ↦ radStream (2 * i + 2) ω))
      radSpace := by
  let idx : ℕ ⊕ ℕ → ℕ := Sum.elim (fun i : ℕ ↦ 2 * i + 1) (fun i : ℕ ↦ 2 * i + 2)
  have hinj : Function.Injective idx := by
    rintro (i | i) (j | j) h <;> dsimp [idx] at h <;> congr <;> omega
  exact (iIndepFun.precomp hinj iIndepFun_radStream).congr
    fun q ↦ Eventually.of_forall fun _ ↦ by cases q <;> rfl

private lemma isDiameterBounded_closedBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsDiameterBounded (Metric.closedBall c r) (2 * r) := fun x hx y hy ↦ by
  have h1 := dist_triangle_right x y c
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h1
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
  linarith

private lemma isMinOn_half_norm_sq_zero {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q 0 := fun u _ ↦ by
  change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  positivity

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [show |a - b| = b - a by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)],
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]
  refine Real.le_sqrt_of_sq_le ?_
  have hprod : 0 ≤ Real.sqrt a * (Real.sqrt b - Real.sqrt a) :=
    mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

/-- Concrete one-dimensional Euclidean counterexample on `Q = [0, 1] ⊂ ℝ¹` with Rademacher oracle
noise satisfying every standing and local hypothesis (`z₀ = 0` minimizing `(1 / 2) * ‖u‖ ^ 2`,
`D = 1`, `ν = 1 / 2`, `Lν = 1`, `σ = 1`, `L₀ = 1 = ‖gStoch z₀ (ξ 0 ω)‖`, `k = 0`) for which
`𝔼[L₁] ≥ 3 / 2 > 1`, strictly exceeding the unadjusted step-size formula
`2 * (8 * k / D ^ 2) ^ ((1 - ν) / 2) * Lν + (√(8 * k) / D) * σ + L₀`. -/
theorem exists_counterexample_paper_lemma3 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 1)))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (gStoch : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (νξ : Measure Bool) (_ : IsProbabilityMeasure νξ)
      (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ)
      (ξ : ℕ → (ℕ → Bool) → Bool)
      (z₀ : EuclideanSpace ℝ (Fin 1)) (D ν Lν σ L₀ : ℝ) (k : ℕ),
      IsCompact Q ∧ Convex ℝ Q ∧ z₀ ∈ Q ∧
      IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      0 < ν ∧ ν < 1 ∧ 0 < Lν ∧ 0 < σ ∧ 0 < L₀ ∧
      (∀ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) = L₀) ∧
      IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧ ContinuousOn g Q ∧
      IsStochasticVIOracle Q νξ g gStoch σ ∧
      iIndepFun ξ μ ∧ (∀ m, IdentDistrib (ξ m) id μ νξ) ∧
      2 * (8 * (k : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν +
          (Real.sqrt (8 * (k : ℝ)) / D) * σ + L₀ <
        ∫ ω, stochUMPL Q gStoch D z₀ L₀
          (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) (k + 1) ∂μ := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₁_apply : e₁ 0 = 1 := by simp [e₁]
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall ((1 / 2 : ℝ) • e₁) (1 / 2)
  have hQ_mem : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ Q ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := fun x ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      PiLp.smul_apply, he₁_apply, smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hz0_Q : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q := (hQ_mem 0).mpr ⟨le_rfl, zero_le_one⟩
  have he1_Q : e₁ ∈ Q := (hQ_mem e₁).mpr ⟨by linarith [he₁_apply], by linarith [he₁_apply]⟩
  let gStoch : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun _ b ↦ radSign b • e₁
  have horacle : IsStochasticVIOracle Q unifBool 0 gStoch 1 :=
    ⟨zero_le_one,
      ((continuous_of_discreteTopology (f := radSign)).comp continuous_snd).measurable.smul_const
        e₁,
      fun _ _ ↦ Integrable.of_finite,
      fun _ _ ↦ by simp [integral_unifBool, gStoch, radSign],
      fun _ _ ↦ Integrable.of_finite,
      fun _ _ ↦ by
        rw [integral_unifBool]
        simp only [gStoch, radSign, ↓reduceIte, one_smul, Bool.false_eq_true, neg_one_smul,
          Pi.zero_apply, sub_zero, norm_neg, he₁_norm, smul_eq_mul]
        norm_num⟩
  have hg_hold : IsHolderOn Q (1 / 2) 1 0 :=
    ⟨by norm_num, by norm_num, zero_le_one,
      fun _ _ _ _ ↦ by rw [Pi.zero_apply, Pi.zero_apply, sub_zero, norm_zero]; positivity⟩
  have hg_mono : IsMonotoneOn Q (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
    fun _ _ _ _ ↦ by simp
  have hD_bdd : IsDiameterBounded Q 1 := by
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
      isDiameterBounded_closedBall ((1 / 2 : ℝ) • e₁) (1 / 2)
  refine ⟨Q, 0, gStoch, unifBool, inferInstance, radSpace, inferInstance, radStream,
    0, 1, 1 / 2, 1, 1, 1, 0, isCompact_closedBall _ _, convex_closedBall _ _, hz0_Q,
    isMinOn_half_norm_sq_zero Q, zero_lt_one, hD_bdd, by norm_num, by norm_num, zero_lt_one,
    zero_lt_one, zero_lt_one,
    fun ω ↦ by rw [stochUMPInitL_def]; cases radStream 0 ω <;> simp [gStoch, radSign, he₁_norm],
    hg_mono, hg_hold, continuousOn_const, horacle, iIndepFun_radStream, identDistrib_radStream, ?_⟩
  let S : Finset ℕ := {1, 2}
  let E : Set (ℕ → Bool) := (S : Set ℕ).pi fun m ↦ if m = 1 then {false} else {true}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.pi S.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete
  have hμE : radSpace E = 1 / 4 := by
    have hfalse : unifBool {false} = 2⁻¹ := by
      simp [unifBool, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have htrue : unifBool {true} = 2⁻¹ := by
      simp [unifBool, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    unfold radSpace E
    rw [Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [↓reduceIte, Nat.reduceEqDiff]
    rw [hfalse, htrue, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hL1_on_E : ∀ ω ∈ E, stochUMPL Q gStoch 1 0 1
      (fun i ↦ radStream (2 * i + 1) ω) (fun i ↦ radStream (2 * i + 2) ω) 1 = 3 := by
    intro ω hω
    have hω1 : ω 1 = false := by simpa using Set.mem_pi.mp hω 1 (by simp [S])
    have hω2 : ω 2 = true := by simpa using Set.mem_pi.mp hω 2 (by simp [S])
    have hw0 : proxMin Q (gStoch 0 (ω 1)) 0 1 = e₁ := by
      rw [hω1]
      refine proxMin_eq_of_isMinOn (w := 0) (convex_closedBall _ _) zero_lt_one he1_Q fun y hy ↦ ?_
      obtain ⟨hy0, hy1⟩ := (hQ_mem y).mp hy
      change proxSubproblemObj (gStoch 0 false) 0 0 1 e₁ ≤
        proxSubproblemObj (gStoch 0 false) 0 0 1 y
      simp only [proxSubproblemObj_apply, gStoch, radSign, Bool.false_eq_true, ↓reduceIte,
        neg_one_smul, sub_zero, zero_sub, norm_neg, he₁_norm,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, PiLp.neg_apply, he₁_apply]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs]
      nlinarith [sq_nonneg (y 0 - 1)]
    have hz1 : proxMin Q (gStoch e₁ (ω 2)) 0 1 = 0 := by
      rw [hω2]
      refine proxMin_eq_of_isMinOn (w := 0) (convex_closedBall _ _) zero_lt_one hz0_Q fun y hy ↦ ?_
      obtain ⟨hy0, _⟩ := (hQ_mem y).mp hy
      change proxSubproblemObj (gStoch e₁ true) 0 0 1 0 ≤ proxSubproblemObj (gStoch e₁ true) 0 0 1 y
      simp only [proxSubproblemObj_apply, gStoch, radSign, ↓reduceIte, one_smul, sub_zero, zero_sub,
        norm_zero, norm_neg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, he₁_apply, PiLp.zero_apply]
      linarith [(by positivity : 0 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2)]
    rw [stochUMPL_succ, stochUMPL_zero, stochUMPZ_zero, stochUMPW_zero, stochUMPZ_succ,
      stochUMPL_zero, stochUMPZ_zero, stochUMPW_zero]
    dsimp only [radStream]
    change umpNextL 1 1 (gStoch (proxMin Q (gStoch 0 (ω 1)) 0 1) (ω 2))
      (proxMin Q (gStoch 0 (ω 1)) 0 1) 0
      (proxMin Q (gStoch (proxMin Q (gStoch 0 (ω 1)) 0 1) (ω 2)) 0 1) = 3
    rw [hw0, hz1, hω2, umpNextL_def]
    simp [gStoch, radSign, e₁, inner_self_eq_norm_sq_to_K, he₁_norm]; norm_num
  have hL1_int := integrable_stochUMPL (isCompact_closedBall _ _) (convex_closedBall _ _) hz0_Q
    zero_lt_one hD_bdd zero_le_one hg_hold horacle iIndepFun_radStream_pair
    (fun i ↦ identDistrib_radStream (2 * i + 1)) (fun i ↦ identDistrib_radStream (2 * i + 2)) 1
  have hlow_int : Integrable (fun ω ↦ (1 : ℝ) + E.indicator (fun _ ↦ (2 : ℝ)) ω) radSpace :=
    (integrable_const 1).add ((integrable_const 2).indicator hE_meas)
  have hpt : ∀ ω, (1 : ℝ) + E.indicator (fun _ ↦ (2 : ℝ)) ω ≤
      stochUMPL Q gStoch 1 0 1
        (fun i ↦ radStream (2 * i + 1) ω) (fun i ↦ radStream (2 * i + 2) ω) 1 := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, hL1_on_E ω hω]; norm_num
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact (stochUMPL_zero Q gStoch 1 0 1 _ _) ▸
        stochUMPL_mono Q gStoch 1 0 1 _ _ (Nat.zero_le 1)
  have hint_ge := integral_mono hlow_int hL1_int hpt
  rw [integral_add (integrable_const 1) ((integrable_const 2).indicator hE_meas),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_indicator_const _ hE_meas,
    Measure.real, hμE, smul_eq_mul, show ((1 / 4 : ENNReal)).toReal = 1 / 4 by norm_num]
    at hint_ge
  have h0_rpow : (0 : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) = 0 := Real.zero_rpow (by norm_num)
  have hrhs0 : 2 * (8 * ((0 : ℕ) : ℝ) / (1 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2) * 1 +
      (Real.sqrt (8 * ((0 : ℕ) : ℝ)) / 1) * 1 + 1 = 1 := by
    rw [Nat.cast_zero, mul_zero, zero_div, h0_rpow, Real.sqrt_zero]; norm_num
  linarith

/-- Concrete two-dimensional Euclidean counterexample on `Q = [100, 101] × {0} ⊂ ℝ²` at `k = 1`
satisfying every standing and local hypothesis (`z₀ = (100, 0)` minimizing `(1 / 2) * ‖u‖ ^ 2`,
`D = 1`, `ν = 1 / 2`, `Lν = 1`, `σ = 1`, `L₀ = √2 = ‖gStoch z₀ (ξ 0 ω)‖`) showing both that the
`k⁻¹`-normalized sum `(k : ℝ)⁻¹ • ∑_{i=0}^k w_i` leaves `Q` on every sample path and that its
expected restricted gap strictly exceeds the unadjusted ergodic gap formula. -/
theorem exists_counterexample_paper_theorem2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gStoch : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (νξ : Measure Bool) (_ : IsProbabilityMeasure νξ)
      (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ)
      (ξ : ℕ → (ℕ → Bool) → Bool)
      (z₀ : EuclideanSpace ℝ (Fin 2)) (D ν Lν σ L₀ : ℝ) (k : ℕ),
      1 ≤ k ∧ IsCompact Q ∧ Convex ℝ Q ∧ z₀ ∈ Q ∧
      IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      0 < ν ∧ ν < 1 ∧ 0 < Lν ∧ 0 < σ ∧ 0 < L₀ ∧
      (∀ ω, stochUMPInitL gStoch z₀ (ξ 0 ω) = L₀) ∧
      IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧ ContinuousOn g Q ∧
      IsStochasticVIOracle Q νξ g gStoch σ ∧
      iIndepFun ξ μ ∧ (∀ m, IdentDistrib (ξ m) id μ νξ) ∧
      (∀ ω, (((k : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1),
        stochUMPW Q gStoch D z₀ L₀
          (fun j ↦ ξ (2 * j + 1) ω) (fun j ↦ ξ (2 * j + 2) ω) i) ∉ Q) ∧
      32 * (D ^ 2 / (8 * (k : ℝ))) ^ ((1 + ν) / 2) * Lν +
          (32 * D / Real.sqrt (8 * (k : ℝ))) * σ + 2 * D ^ 2 * L₀ / (k : ℝ) <
        ∫ ω, viGap Q g ((((k : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1),
          stochUMPW Q gStoch D z₀ L₀
            (fun j ↦ ξ (2 * j + 1) ω) (fun j ↦ ξ (2 * j + 2) ω) i)) ∂μ := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | 100 ≤ x 0 ∧ x 0 ≤ 101 ∧ x 1 = 0}
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100, 0]
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let gStoch : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun _ b ↦ WithLp.toLp 2 ![1, radSign b]
  have hQ_comp : IsCompact Q := by
    have heq : Q = (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) '' Set.Icc 100 101 := by
      ext x; refine ⟨fun ⟨h0, h1, hx1⟩ ↦ ⟨x 0, ⟨h0, h1⟩, ?_⟩, ?_⟩
      · ext i; fin_cases i <;> simp [hx1]
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨ht0, ht1, rfl⟩
    rw [heq]
    refine isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) |>.comp ?_)
    exact continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id', continuous_const]
  have hQ_conv : Convex ℝ Q := by
    rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
    change 100 ≤ (a • x + b • y) 0 ∧ (a • x + b • y) 0 ≤ 101 ∧ (a • x + b • y) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2, mul_zero, add_zero]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx0 ha, mul_le_mul_of_nonneg_left hy0 hb,
        show a * 100 + b * 100 = 100 by rw [← add_mul, hab, one_mul]],
      by linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
        show a * 101 + b * 101 = 101 by rw [← add_mul, hab, one_mul]], trivial⟩
  have hz₀_Q : z₀ ∈ Q := ⟨by simp [z₀], by simp [z₀]; norm_num, by simp [z₀]⟩
  have hz₀_min : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ := fun u ⟨hu0, _, hu2⟩ ↦ by
    change (1 / 2 : ℝ) * ‖z₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, z₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, hu2]
    nlinarith
  have hD_bdd : IsDiameterBounded Q 1 := fun x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ ↦ by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hx2, hy2, sub_self]
    nlinarith
  have hinit_L : ∀ b : Bool, ‖gStoch z₀ b‖ = Real.sqrt 2 := fun b ↦ by
    have hsq : ‖gStoch z₀ b‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      cases b <;> simp [Fin.sum_univ_two, gStoch, radSign] <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have horacle : IsStochasticVIOracle Q unifBool g gStoch 1 := by
    refine ⟨zero_le_one, ?_, fun _ _ ↦ Integrable.of_finite, ?_,
      fun _ _ ↦ Integrable.of_finite, ?_⟩
    · exact ((continuous_of_discreteTopology (f := fun b : Bool ↦
        WithLp.toLp 2 ![1, radSign b])).comp continuous_snd).measurable
    · intro _ _; rw [integral_unifBool]; ext i
      fin_cases i <;> simp [gStoch, g, radSign]; norm_num
    · intro x _; rw [integral_unifBool]
      have hnorm : ∀ b : Bool, ‖gStoch x b - g x‖ ^ 2 = 1 := fun b ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        cases b <;> simp [Fin.sum_univ_two, gStoch, g, radSign]
      rw [hnorm true, hnorm false]; norm_num
  have hg_mono : IsMonotoneOn Q g := fun _ _ _ _ ↦ by simp [g]
  have hg_hold : IsHolderOn Q (1 / 2) 1 g :=
    ⟨by norm_num, by norm_num, zero_le_one,
      fun _ _ _ _ ↦ by dsimp only [g]; rw [sub_self, norm_zero]; positivity⟩
  have hgap_eq : ∀ u : EuclideanSpace ℝ (Fin 2), viGap Q g u = u 0 - 100 := fun u ↦ by
    have hinner : ∀ y ∈ Q, ⟪g y, u - y⟫_ℝ = u 0 - y 0 := fun y ⟨_, _, hy2⟩ ↦ by
      simp [g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hy2]
    refine le_antisymm ?_ ?_
    · rw [viGap_le_iff ⟨z₀, hz₀_Q⟩ (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_hold u)]
      intro y hy; rw [hinner y hy]; linarith [hy.1]
    · have hle := inner_le_viGap hz₀_Q (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_hold u)
      rw [hinner z₀ hz₀_Q] at hle; simpa [z₀] using hle
  let wLit : (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    (((1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (1 + 1),
      stochUMPW Q gStoch 1 z₀ (Real.sqrt 2)
        (fun j ↦ radStream (2 * j + 1) ω) (fun j ↦ radStream (2 * j + 2) ω) i
  have hwLit_bounds : ∀ ω, 200 ≤ (wLit ω) 0 ∧ (wLit ω) 0 ≤ 202 := fun ω ↦ by
    have hw0 := stochUMPW_mem hQ_comp hQ_conv ⟨z₀, hz₀_Q⟩
      (gStoch := gStoch) (D := 1) (z₀ := z₀) (L₀ := Real.sqrt 2)
      (ξZ := fun j ↦ radStream (2 * j + 1) ω) (ξW := fun j ↦ radStream (2 * j + 2) ω) 0
    have hw1 := stochUMPW_mem hQ_comp hQ_conv ⟨z₀, hz₀_Q⟩
      (gStoch := gStoch) (D := 1) (z₀ := z₀) (L₀ := Real.sqrt 2)
      (ξZ := fun j ↦ radStream (2 * j + 1) ω) (ξW := fun j ↦ radStream (2 * j + 2) ω) 1
    simp only [wLit, Nat.cast_one, inv_one, one_smul, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, PiLp.add_apply]
    exact ⟨by linarith [hw0.1, hw1.1], by linarith [hw0.2.1, hw1.2.1]⟩
  refine ⟨Q, g, gStoch, unifBool, inferInstance, radSpace, inferInstance, radStream,
    z₀, 1, 1 / 2, 1, 1, Real.sqrt 2, 1, le_rfl, hQ_comp, hQ_conv, hz₀_Q, hz₀_min,
    zero_lt_one, hD_bdd, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    Real.sqrt_pos.mpr zero_lt_two, fun ω ↦ hinit_L (radStream 0 ω),
    hg_mono, hg_hold, continuousOn_const, horacle, iIndepFun_radStream, identDistrib_radStream,
    fun ω hmem ↦ ?_, ?_⟩
  · have hmem' : wLit ω ∈ Q := hmem
    linarith [hmem'.2.1, (hwLit_bounds ω).1]
  · change 32 * ((1 : ℝ) ^ 2 / (8 * ((1 : ℕ) : ℝ))) ^ ((1 + (1 / 2 : ℝ)) / 2) * 1 +
        (32 * 1 / Real.sqrt (8 * ((1 : ℕ) : ℝ))) * 1 + 2 * 1 ^ 2 * Real.sqrt 2 / ((1 : ℕ) : ℝ) <
      ∫ ω, viGap Q g (wLit ω) ∂radSpace
    have hwLit_m : Measurable wLit := by
      simp only [wLit, Nat.cast_one, inv_one, one_smul]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_stochUMPW hQ_comp hQ_conv ⟨z₀, hz₀_Q⟩
        horacle.measurable_uncurry 1 z₀ measurable_const
        (fun j ↦ measurable_pi_apply _) (fun j ↦ measurable_pi_apply _) i
    have hgap_m : Measurable (fun ω ↦ viGap Q g (wLit ω)) := by
      simp only [hgap_eq]
      exact ((PiLp.continuous_apply 2 _ 0).measurable.comp hwLit_m).sub measurable_const
    have hgap_int : Integrable (fun ω ↦ viGap Q g (wLit ω)) radSpace :=
      (integrable_const (102 : ℝ)).mono' hgap_m.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [hgap_eq, Real.norm_of_nonneg (by linarith [(hwLit_bounds ω).1])]
          linarith [(hwLit_bounds ω).2])
    have hint_ge : (100 : ℝ) ≤ ∫ ω, viGap Q g (wLit ω) ∂radSpace := by
      have hle := integral_mono (integrable_const (100 : ℝ)) hgap_int fun ω ↦ by
        rw [hgap_eq]; linarith [(hwLit_bounds ω).1]
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    have hrpow_le : ((1 : ℝ) ^ 2 / (8 * ((1 : ℕ) : ℝ))) ^ ((1 + (1 / 2 : ℝ)) / 2) ≤ 1 :=
      (Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)).trans_eq (Real.one_rpow _)
    have hsqrt8_ge : (1 : ℝ) ≤ Real.sqrt (8 * ((1 : ℕ) : ℝ)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hdiv_le : 32 * 1 / Real.sqrt (8 * ((1 : ℕ) : ℝ)) ≤ 32 :=
      (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hsqrt8_ge).trans_eq (by norm_num)
    have hsqrt2_le : 2 * 1 ^ 2 * Real.sqrt 2 / ((1 : ℕ) : ℝ) ≤ 4 := by
      have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
      rw [Nat.cast_one, one_pow, mul_one, div_one]; linarith
    linarith

private noncomputable def stochWitnessOpFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (x 0 + 1) - x 1, x 0]

/-- Non-degenerate two-dimensional intended-domain witness on the closed unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` (`D = 2 > 0`, `z₀ = 0`) with the genuinely
non-Lipschitz `(1 / 2, 3)`-Hölder non-symmetric monotone operator
`g(x_0, x_1) = (√(x_0 + 1) - x_1, x_0)` and infinite-horizon i.i.d. Rademacher noise (`σ = 1 > 0`,
`L₀ = 1 > 0`), jointly verifying all domain, operator, and stochastic-oracle hypotheses together
with explicit finite-time expected gap rates and asymptotic convergence to `0` for both
deterministic `L₀` and sampled `stochUMPInitL`. -/
theorem exists_stochasticUMP_witness_fin2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gStoch : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (νξ : Measure Bool) (_ : IsProbabilityMeasure νξ)
      (μ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ)
      (ξ : ℕ → (ℕ → Bool) → Bool)
      (z₀ : EuclideanSpace ℝ (Fin 2)) (D ν Lν σ L₀ : ℝ),
      Q = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsCompact Q ∧ Convex ℝ Q ∧ z₀ ∈ Q ∧
      IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ ∧ g z₀ ≠ 0 ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      0 < ν ∧ ν < 1 ∧ 0 < Lν ∧ 0 < σ ∧ 0 < L₀ ∧
      (∃ u ∈ Q, ∃ v ∈ Q, ⟪g u, v⟫_ℝ ≠ ⟪u, g v⟫_ℝ) ∧
      IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧
      (∀ L : ℝ, ¬ IsHolderOn Q 1 L g) ∧
      (∃ xStar, IsMintyVISolution Q g xStar ∧ IsStampacchiaVISolution Q g xStar ∧ z₀ ≠ xStar) ∧
      IsStochasticVIOracle Q νξ g gStoch σ ∧
      iIndepFun ξ μ ∧ (∀ m, IdentDistrib (ξ m) id μ νξ) ∧
      (∀ k : ℕ,
        ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ L₀
            (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ ≤
          16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
            33 * D * σ / Real.sqrt (k + 1 : ℝ) +
            2 * D ^ 2 * L₀ / (k + 1 : ℝ)) ∧
      Tendsto (fun k ↦ ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ L₀
          (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ) atTop (𝓝 0) ∧
      (∀ k : ℕ,
        ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
            (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ ≤
          16 * D ^ (1 + ν) * Lν / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
            33 * D * σ / Real.sqrt (k + 1 : ℝ) +
            2 * D ^ 2 * (‖g z₀‖ + σ) / (k + 1 : ℝ)) ∧
      Tendsto (fun k ↦ ∫ ω, viGap Q g (stochUMPAvg Q gStoch D z₀ (stochUMPInitL gStoch z₀ (ξ 0 ω))
          (fun i ↦ ξ (2 * i + 1) ω) (fun i ↦ ξ (2 * i + 2) ω) k) ∂μ) atTop (𝓝 0) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let gStoch : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun x b ↦ stochWitnessOpFin2 x + radSign b • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
  have hz₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := Metric.mem_closedBall_self zero_le_one
  have hD_bdd : IsDiameterBounded Q 2 := by
    simpa only [mul_one] using isDiameterBounded_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hgz₀_ne : stochWitnessOpFin2 0 ≠ 0 := fun h0 ↦ by
    have hc : (stochWitnessOpFin2 0) 0 = 0 := by rw [h0]; simp
    simp [stochWitnessOpFin2] at hc
  let yNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hyNeg_Q : yNeg ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, yNeg]
  have hg_mono : IsMonotoneOn Q stochWitnessOpFin2 := fun x _ y _ ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, PiLp.sub_apply, stochWitnessOpFin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (x 0 - y 0) * ((Real.sqrt (x 0 + 1) - x 1) - (Real.sqrt (y 0 + 1) - y 1)) +
        (x 1 - y 1) * (x 0 - y 0) =
        (x 0 - y 0) * (Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1)) by ring]
    rcases le_total (y 0) (x 0) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.sqrt_le_sqrt (by linarith)))
  have hg_hold : IsHolderOn Q (1 / 2) 3 stochWitnessOpFin2 := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun x hx y hy ↦ ?_⟩
    let r : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1), 0]
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(x 1 - y 1), x 0 - y 0]
    have hsplit : stochWitnessOpFin2 x - stochWitnessOpFin2 y = r + s := by
      ext i
      fin_cases i <;> simp [stochWitnessOpFin2, r, s]; ring
    have hr_norm : ‖r‖ ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := by
      have hr_sq : ‖r‖ ^ 2 = (Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, r]
      rw [← Real.sqrt_sq (norm_nonneg r), hr_sq, Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      have hx0 : 0 ≤ x 0 + 1 := by
        have h1 : |x 0| ≤ 1 := le_trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)
          (by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hx)
        linarith [(abs_le.mp h1).1]
      have hy0 : 0 ≤ y 0 + 1 := by
        have h1 : |y 0| ≤ 1 := le_trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0)
          (by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hy)
        linarith [(abs_le.mp h1).1]
      exact (abs_sqrt_sub_sqrt_le hx0 hy0).trans
        ((show |(x 0 + 1) - (y 0 + 1)| = |x 0 - y 0| by ring_nf) ▸ Real.sqrt_le_sqrt hcoord)
    have hs_norm : ‖s‖ ≤ 2 * ‖x - y‖ ^ (1 / 2 : ℝ) := by
      have hs_eq : ‖s‖ = ‖x - y‖ := (sq_eq_sq₀ (norm_nonneg s) (norm_nonneg (x - y))).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        ring
      rw [hs_eq, ← Real.sqrt_eq_rpow]
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      nlinarith [norm_nonneg (x - y), hD_bdd.norm_sub_le hx hy]
    linarith [hsplit ▸ norm_add_le r s]
  have hg_not_lip : ∀ L : ℝ, ¬ IsHolderOn Q 1 L stochWitnessOpFin2 := fun L hL ↦ by
    have hL0 : 0 ≤ L := hL.const_nonneg
    let t : ℝ := 1 / (L + 1) ^ 2
    have ht_pos : 0 < t := by positivity
    have ht_le_one : t ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 + t, 0]
    have hxQ : x ∈ Q := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hxy_norm : ‖x - yNeg‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp <| by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, x, yNeg]
    have hg_lb : Real.sqrt t ≤ ‖stochWitnessOpFin2 x - stochWitnessOpFin2 yNeg‖ := by
      simpa [stochWitnessOpFin2, x, yNeg, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t)] using
        PiLp.norm_apply_le (stochWitnessOpFin2 x - stochWitnessOpFin2 yNeg) 0
    have hbound := hL.norm_sub_le hxQ hyNeg_Q
    rw [hxy_norm, Real.rpow_one] at hbound
    have hsqrt_t : Real.sqrt t = 1 / (L + 1) := by
      simp only [t, one_div, Real.sqrt_inv]
      rw [Real.sqrt_sq (by linarith : 0 ≤ L + 1)]
    have hmul := mul_le_mul_of_nonneg_left (hsqrt_t ▸ hg_lb.trans hbound) (sq_nonneg (L + 1))
    have hpos : (L + 1) ≠ 0 := by linarith
    linarith [show (L + 1) ^ 2 * (1 / (L + 1)) = L + 1 by field_simp [hpos],
      show (L + 1) ^ 2 * (L * (1 / (L + 1) ^ 2)) = L by field_simp [hpos]]
  have hg_cont : Continuous stochWitnessOpFin2 := by
    refine PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) |>.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (((PiLp.continuous_apply 2 _ 0).add continuous_const).sqrt).sub
        (PiLp.continuous_apply 2 _ 1)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact PiLp.continuous_apply 2 _ 0
  have horacle : IsStochasticVIOracle Q unifBool stochWitnessOpFin2 gStoch 1 := by
    refine ⟨zero_le_one, ?_, fun _ _ ↦ Integrable.of_finite, ?_,
      fun _ _ ↦ Integrable.of_finite, ?_⟩
    · have hrad : Continuous (fun b : Bool ↦ radSign b • e₀) := continuous_of_discreteTopology
      exact ((hg_cont.comp continuous_fst).add (hrad.comp continuous_snd)).measurable
    · intro x _
      rw [integral_unifBool]
      ext i
      fin_cases i <;> simp [gStoch, radSign, e₀] <;> ring
    · intro x _
      rw [integral_unifBool]
      simp only [gStoch, radSign, ↓reduceIte, one_smul, add_sub_cancel_left, Bool.false_eq_true,
        neg_one_smul, norm_neg, he₀_norm, smul_eq_mul]
      norm_num
  obtain ⟨xStar, hxStar_st⟩ := exists_isStampacchiaVISolution ⟨0, hz₀⟩ hQ_comp hQ_conv
    hg_cont.continuousOn
  have hxStar_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ xStar := by
    rintro rfl
    have hvi := hxStar_st.inner_le_zero hyNeg_Q
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.zero_apply, stochWitnessOpFin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, yNeg] at hvi
    norm_num at hvi
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu₀_Q : u₀ ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, u₀]
  have hv₀_Q : v₀ ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, v₀]
  have hnonsym : ⟪stochWitnessOpFin2 u₀, v₀⟫_ℝ ≠ ⟪u₀, stochWitnessOpFin2 v₀⟫_ℝ := by
    simp [stochWitnessOpFin2, u₀, v₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  refine ⟨Q, stochWitnessOpFin2, gStoch, unifBool, inferInstance, radSpace, inferInstance,
    radStream, 0, 2, 1 / 2, 3, 1, 1, rfl, hQ_comp, hQ_conv, hz₀, isMinOn_half_norm_sq_zero Q,
    hgz₀_ne, zero_lt_two, hD_bdd, by norm_num, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    ⟨u₀, hu₀_Q, v₀, hv₀_Q, hnonsym⟩, hg_mono, hg_hold, hg_not_lip,
    ⟨xStar, hxStar_st.isMintyVISolution hg_mono, hxStar_st, hxStar_ne⟩,
    horacle, iIndepFun_radStream, identDistrib_radStream,
    fun k ↦ integral_viGap_stochUMPAvg_le hQ_comp hQ_conv hz₀ zero_lt_two hD_bdd zero_le_one
      hg_mono hg_hold horacle iIndepFun_radStream_pair
      (fun i ↦ identDistrib_radStream (2 * i + 1)) (fun i ↦ identDistrib_radStream (2 * i + 2)) k,
    tendsto_integral_viGap_stochUMPAvg_zero hQ_comp hQ_conv hz₀ zero_lt_two hD_bdd zero_le_one
      hg_mono hg_hold horacle iIndepFun_radStream_pair
      (fun i ↦ identDistrib_radStream (2 * i + 1)) (fun i ↦ identDistrib_radStream (2 * i + 2)),
    fun k ↦ integral_viGap_stochUMPAvg_init_le_norm_add_sigma hQ_comp hQ_conv hz₀ zero_lt_two
      hD_bdd hg_mono hg_hold horacle iIndepFun_radStream identDistrib_radStream k,
    tendsto_integral_viGap_stochUMPAvg_init_zero hQ_comp hQ_conv hz₀ zero_lt_two hD_bdd hg_mono
      hg_hold horacle iIndepFun_radStream identDistrib_radStream⟩

end CounterexamplesAndWitness

end Papers.arxiv_2407_17519
