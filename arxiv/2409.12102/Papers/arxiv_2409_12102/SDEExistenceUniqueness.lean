module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12102.SDEMarkov

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.ODE.Gronwall

/-!
# Pathwise Uniqueness, Existence-and-Uniqueness (Theorem 2.5), and Eq. (2.23) Counterexample

This module completes the formalization of Theorem 2.5 of Vivek Kaushik, *Cyclicity Analysis of
the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`, §2.4):

1. **Pathwise uniqueness (`sde_solution_indist`)**: any two strong $L^2$ solutions `X` and `Y` of
   $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t$ with the same initial vector `X₀` under the
   repaired joint drift-diffusion Lipschitz condition (`HasSDELipschitz`) are coordinatewise
   indistinguishable, proved via $L^2$ Grönwall stability
   (`TauCeti.le_mul_exp_of_le_add_mul_integral`).
2. **Existence, uniqueness, and diffusion property (`sde_solution_exists_unique`)**: combines
   `sde_solution_exists` (including $\mathbb{E}[\int_0^T \|X_s\|^2\,ds] < \infty$ via
   `IsSDESolution.integrable_integral_sum_sq`), `sde_solution_indist`, and the Markov /
   diffusion-process theorems `isDiffusionProcess_of_isSDESolution` and
   `isDiffusionProcess_natural_of_isDiffusionProcess`.
3. **Counterexample to literal eq. (2.23) (`sde_literal_lipschitz_nonunique_counterexample`)**: on
   the canonical one-dimensional Wiener space `MultiWienerSpace (Fin 1)`, the 1D SDE
   $dX_t = \mathbf{1}_{\{X_t \ne 0\}}\,dW_t$, $X_0 = 0$, satisfies joint measurability, linear
   growth (`HasSDELinearGrowth`), and literal drift-only Lipschitz regularity
   (`HasSDELiteralLipschitz`), yet admits both $X^{(1)}_t \equiv 0$ and $X^{(2)}_t = W_t$ as
   distinguishable strong $L^2$ solutions.

## Main declarations

- `sde_solution_indist`
- `sde_solution_exists_unique`
- `sde_literal_lipschitz_nonunique_counterexample`

## Source correspondence

Corresponds to `Chapter2/ch2-preliminaries.tex`
(`arXiv:2409.12102v1`, §2.4, eqs. (2.20)–(2.23) and Theorem 2.5).

## Formalization notes

In `arXiv:2409.12102v1`, Theorem 2.5 eq. (2.23) omits the diffusion Lipschitz term
`‖σ(t, z) - σ(t, y)‖_F`. Theorem `sde_literal_lipschitz_nonunique_counterexample` proves that
pathwise uniqueness fails under the literal drift-only condition `HasSDELiteralLipschitz`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

section Uniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}

/-- Difference of two coordinate `IsMultiItoProcess` decompositions with identical initial value
is an `IsMultiItoProcess` starting at `0`. -/
private lemma isMultiItoProcess_sub_zero_init [IsProbabilityMeasure P]
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {X Y : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {aX aY : ℝ≥0 → Ω → ℝ} {bX bY : Fin M → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ aX bX)
    (hY : IsMultiItoProcess ℱ W P hW Y X₀ aY bY) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ X t ω - Y t ω) (fun _ ↦ 0)
      (fun s ω ↦ aX s ω - aY s ω) (fun m s ω ↦ bX m s ω - bY m s ω) := by
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const 0,
    hX.isStronglyPredictable_X.sub hY.isStronglyPredictable_X, ?_,
    fun t ↦ (hX.memLp_X t).sub (hY.memLp_X t),
    hX.brownianIntegrable_drift.sub hY.brownianIntegrable_drift,
    fun m ↦ (hX.brownianIntegrable_diff m).sub (hY.brownianIntegrable_diff m), fun t ↦ ?_⟩
  · filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with ω hx hy
    exact hx.sub hy
  · filter_upwards [hX.ae_eq t, hY.ae_eq t,
      ae_integrableOn_and_continuous_Ioc hX.brownianIntegrable_drift,
      ae_integrableOn_and_continuous_Ioc hY.brownianIntegrable_drift,
      ae_all_iff.mpr fun m : Fin M ↦ ((hW m).itoIntegral_sub_indist (hW_cont m)
        (hX.brownianIntegrable_diff m) (hY.brownianIntegrable_diff m)).ae_eq_eval t]
      with ω hx hy hax hay hito
    have hint_sub :
        (∫ s in Set.Ioc 0 t, aX s ω ∂nnvolume) - (∫ s in Set.Ioc 0 t, aY s ω ∂nnvolume) =
          ∫ s in Set.Ioc 0 t, (aX s ω - aY s ω) ∂nnvolume :=
      (integral_sub (hax.1 t) (hay.1 t)).symm
    have hsum_sub :
        (∑ j : Fin M, (hW j).itoIntegral (bX j) t ω) -
          (∑ j : Fin M, (hW j).itoIntegral (bY j) t ω) =
          ∑ j : Fin M, ((hW j).itoIntegral (bX j) t ω - (hW j).itoIntegral (bY j) t ω) := by
      rw [Finset.sum_sub_distrib]
    have hito' (j : Fin M) :
        (hW j).itoIntegral (fun s ω ↦ bX j s ω - bY j s ω) t ω =
          (hW j).itoIntegral (bX j) t ω - (hW j).itoIntegral (bY j) t ω :=
      hito j
    rw [hx, hy]
    simp_rw [hito']
    linarith

/-- **Pathwise uniqueness for multidimensional Itô SDEs**: under the repaired joint
drift-diffusion Lipschitz condition (`HasSDELipschitz`), any two strong `L²` solutions `X` and `Y`
with the same initial vector `X₀` are coordinatewise indistinguishable. -/
theorem sde_solution_indist [IsProbabilityMeasure P]
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {X Y : ℝ≥0 → Ω → Fin N → ℝ} {D : ℝ}
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hlip : HasSDELipschitz b σ D)
    (hX : IsSDESolution ℱ W P hW b σ X₀ X)
    (hY : IsSDESolution ℱ W P hW b σ X₀ Y) :
    ∀ i : Fin N, (fun t ω ↦ X t ω i) ≡ᵐ[P] (fun t ω ↦ Y t ω i) := by
  have hdiff (i : Fin N) :=
    isMultiItoProcess_sub_zero_init (hW := hW) hW_cont
      (hX.isMultiItoProcess i) (hY.isMultiItoProcess i)
  intro i
  refine (indist_iff_forall_ae_eq (hX.ae_continuous i) (hY.ae_continuous i)).mpr fun t ↦ ?_
  let T : ℝ≥0 := t
  let φ (r : ℝ) : ℝ := ∑ j : Fin N, ∫ ω, (X r.toNNReal ω j - Y r.toNNReal ω j) ^ 2 ∂P
  let K : ℝ := 3 * ((T : ℝ) + (M : ℝ)) * D ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hcoord_cont (j : Fin N) :
      ContinuousOn (fun r : ℝ ↦ ∫ ω, (X r.toNNReal ω j - Y r.toNNReal ω j) ^ 2 ∂P)
        (Set.Icc 0 (T : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let S (ω : Ω) : ℝ := sSup ((fun s ↦ |X s ω j - Y s ω j|) '' Set.Icc 0 T)
    refine continuous_of_dominated (bound := fun ω ↦ (S ω) ^ 2)
      (fun r ↦ ((hdiff j).memLp_X r.1.toNNReal).integrable_sq.aestronglyMeasurable)
      (fun r ↦ ?_) ((hdiff j).memLp_sSup_abs_Icc hW_cont T).integrable_sq ?_
    · filter_upwards [(hdiff j).ae_continuous_X] with ω hω
      have hr_le : r.1.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.2.1]; exact r.2.2
      have hle : |X r.1.toNNReal ω j - Y r.1.toNNReal ω j| ≤ S ω :=
        le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨r.1.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X r.1.toNNReal ω j - Y r.1.toNNReal ω j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    · filter_upwards [(hdiff j).ae_continuous_X] with ω hω
      exact (hω.comp (continuous_real_toNNReal.comp continuous_subtype_val)).pow 2
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (T : ℝ)) := by
    have hsum_cont (s : Finset (Fin N)) :
        ContinuousOn (fun r : ℝ ↦ ∑ j ∈ s, ∫ ω, (X r.toNNReal ω j - Y r.toNNReal ω j) ^ 2 ∂P)
          (Set.Icc 0 (T : ℝ)) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s _ ih =>
        simp_rw [Finset.sum_insert ‹j ∉ s›]
        exact (hcoord_cont j).add ih
    exact hsum_cont Finset.univ
  have hφ_ineq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ 0 + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    let s : ℝ≥0 := r.toNNReal
    have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
    have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2
    let μs : Measure (ℝ≥0 × Ω) := (timeMeasure s).prod P
    have hcoord (j : Fin N) :
        ∫ ω, (X s ω j - Y s ω j) ^ 2 ∂P ≤
          3 * (T : ℝ) * (∫ p, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2 ∂μs) +
          3 * (M : ℝ) *
            ∑ m : Fin M, ∫ p, (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2 ∂μs := by
      have hstep := (hdiff j).integral_sq_le_of_le hW_cont (T := s) le_rfl
      have hzero_int : ∫ _ω : Ω, (0 : ℝ) ^ 2 ∂P = 0 := by simp
      rw [hzero_int, Fintype.card_fin] at hstep
      have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
      have ha_nn : 0 ≤ ∫ p, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2 ∂μs :=
        integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    have ha_int (j : Fin N) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2) μs :=
      ((hdiff j).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq
    have hb_int (j : Fin N) (m : Fin M) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2) μs :=
      (((hdiff j).brownianIntegrable_diff m).memLp_timeMeasure s).integrable_sq
    have hX_int (j : Fin N) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2 j - Y p.1 p.2 j) ^ 2) μs :=
      ((hdiff j).memLp_timeMeasure hW_cont s).integrable_sq
    have hsum_b_int :
        Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin N, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2)
          μs :=
      integrable_finsetSum Finset.univ fun j _ ↦ ha_int j
    have hsum_σ_int :
        Integrable (fun p : ℝ≥0 × Ω ↦
          ∑ j : Fin N, ∑ m : Fin M, (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2) μs :=
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦ hb_int j m
    have hsum_X_int :
        Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin N, (X p.1 p.2 j - Y p.1 p.2 j) ^ 2) μs :=
      integrable_finsetSum Finset.univ fun j _ ↦ hX_int j
    have hstep_prod :
        φ r ≤ 3 * ((T : ℝ) + (M : ℝ)) *
          ∫ p : ℝ≥0 × Ω,
            ((∑ j : Fin N, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2) +
              ∑ j : Fin N, ∑ m : Fin M, (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2)
            ∂μs := by
      have ha_nn :
          0 ≤ ∫ p, (∑ j : Fin N, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2) ∂μs :=
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb_nn :
          0 ≤ ∫ p, (∑ j : Fin N, ∑ m : Fin M,
            (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2) ∂μs :=
        integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : φ r ≤
          3 * (T : ℝ) *
            (∫ p, (∑ j : Fin N, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2) ∂μs) +
          3 * (M : ℝ) *
            (∫ p, (∑ j : Fin N, ∑ m : Fin M,
              (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2) ∂μs) := by
        rw [integral_finsetSum Finset.univ fun j _ ↦ ha_int j,
          integral_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun m _ ↦ hb_int j m]
        simp_rw [integral_finsetSum Finset.univ fun m _ ↦ hb_int _ m]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hcoord j
      rw [integral_add hsum_b_int hsum_σ_int]
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      nlinarith [T.coe_nonneg]
    have hlip_prod :
        ∫ p : ℝ≥0 × Ω,
          ((∑ j : Fin N, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2) +
            ∑ j : Fin N, ∑ m : Fin M, (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2)
          ∂μs ≤ D ^ 2 * ∫ u in (0 : ℝ)..r, φ u := by
      have h1 :
          ∫ p : ℝ≥0 × Ω,
            ((∑ j : Fin N, (b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j) ^ 2) +
              ∑ j : Fin N, ∑ m : Fin M, (σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m) ^ 2)
            ∂μs ≤ D ^ 2 * ∫ p : ℝ≥0 × Ω, ∑ j : Fin N, (X p.1 p.2 j - Y p.1 p.2 j) ^ 2 ∂μs := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hsum_b_int.add hsum_σ_int) (hsum_X_int.const_mul _)
          (.of_forall fun p ↦ ?_)
        beta_reduce
        exact hlip.sq_sum_le p.1 (Y p.1 p.2) (X p.1 p.2)
      have h2 :
          ∫ p : ℝ≥0 × Ω, ∑ j : Fin N, (X p.1 p.2 j - Y p.1 p.2 j) ^ 2 ∂μs =
            ∫ u in (0 : ℝ)..r, φ u := by
        have hprod_j (j : Fin N) :
            ∫ p : ℝ≥0 × Ω, (X p.1 p.2 j - Y p.1 p.2 j) ^ 2 ∂μs =
              ∫ u : ℝ≥0, ∫ ω, (X u ω j - Y u ω j) ^ 2 ∂P ∂(timeMeasure s) :=
          integral_prod _ (hX_int j)
        rw [integral_finsetSum Finset.univ fun j _ ↦ hX_int j,
          Finset.sum_congr rfl fun j _ ↦ hprod_j j,
          ← integral_finsetSum Finset.univ fun j _ ↦ (hX_int j).integral_prod_left,
          intervalIntegral.integral_of_le hr.1, ← hs_coe, ← map_coe_timeMeasure s,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
        simp only [φ, Real.toNNReal_coe]
      rwa [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left hlip_prod
      (by positivity : (0 : ℝ) ≤ 3 * ((T : ℝ) + (M : ℝ)))
    have hKeq : 3 * ((T : ℝ) + (M : ℝ)) * (D ^ 2 * ∫ u in (0 : ℝ)..r, φ u) =
        K * ∫ u in (0 : ℝ)..r, φ u := by dsimp only [K]; ring
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_nn hφ_ineq
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr le_rfl⟩
  simp only [zero_mul] at hgron
  have hφt_nn : 0 ≤ φ (t : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hφt_zero : φ (t : ℝ) = 0 := le_antisymm hgron hφt_nn
  have hi_zero : ∫ ω, (X t ω i - Y t ω i) ^ 2 ∂P = 0 := by
    have hle : ∫ ω, (X t ω i - Y t ω i) ^ 2 ∂P ≤ φ (t : ℝ) := by
      simpa only [φ, Real.toNNReal_coe] using
        Finset.single_le_sum (f := fun j ↦ ∫ ω, (X t ω j - Y t ω j) ^ 2 ∂P)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact le_antisymm (hle.trans hφt_zero.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((hdiff i).memLp_X t).integrable_sq).mp hi_zero] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- **Theorem 2.5 (Strong Existence, Pathwise Uniqueness, and Diffusion Property of Itô SDE
Solutions)**: under joint measurability of `b, σ`, linear growth (`HasSDELinearGrowth`, eq. (2.22)),
repaired joint drift-diffusion Lipschitz regularity (`HasSDELipschitz`, eq. (2.23)),
square-integrable initial data $X_0 \in L^2(\mathcal{F}_0, P)$, and joint future-increment Brownian
independence `hW_indep` (automatic for $M = 1$ via `indep_multiBrownianFutureSigma_fin_one` and
unconditional on `MultiWienerSpace (Fin M)` via `indep_multiBrownianFutureSigma_multiWiener`),
there exists a strong $L^2$ solution `X` (`IsSDESolution`, hence a.s. continuous and strongly
predictable) that is a diffusion process both with respect to `ℱ` and with respect to its natural
filtration (`IsDiffusionProcess ℱ X P` and `IsDiffusionProcess (Filtration.natural X _) X P`),
satisfies $\mathbb{E}[\int_0^T \|X_s\|^2\,ds] < \infty$ for every $T \ge 0$, and is pathwise
unique (every strong $L^2$ solution `Y` with the same initial vector `X₀` is coordinatewise
indistinguishable from `X`). -/
theorem sde_solution_exists_unique [IsProbabilityMeasure P]
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {C D : ℝ}
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hW_indep : ∀ s : ℝ≥0, Indep (multiBrownianFutureSigma W s) (ℱ s) P)
    (hb_meas : Measurable (Function.uncurry b)) (hσ_meas : Measurable (Function.uncurry σ))
    (hgrowth : HasSDELinearGrowth b σ C) (hlip : HasSDELipschitz b σ D)
    (hX₀ : ∀ i : Fin N, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) :
    ∃ X : ℝ≥0 → Ω → Fin N → ℝ,
      IsSDESolution ℱ W P hW b σ X₀ X ∧
      IsDiffusionProcess ℱ X P ∧
      (∀ (hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (X t)),
        IsDiffusionProcess (Filtration.natural X hX_meas) X P) ∧
      (∀ T : ℝ≥0, Integrable
        (fun ω ↦ ∫ s in Set.Ioc 0 T, ∑ i : Fin N, (X s ω i) ^ 2 ∂nnvolume) P) ∧
      (∀ Y : ℝ≥0 → Ω → Fin N → ℝ, IsSDESolution ℱ W P hW b σ X₀ Y →
        ∀ i : Fin N, (fun t ω ↦ Y t ω i) ≡ᵐ[P] (fun t ω ↦ X t ω i)) := by
  obtain ⟨X, hX⟩ := sde_solution_exists (hW := hW) hW_cont hb_meas hσ_meas hgrowth hlip hX₀
  exact ⟨X, hX,
    isDiffusionProcess_of_isSDESolution hW_cont hW_indep hb_meas hσ_meas hgrowth hlip hX,
    fun hX_meas ↦ isDiffusionProcess_natural_of_isDiffusionProcess
      (isDiffusionProcess_of_isSDESolution hW_cont hW_indep hb_meas hσ_meas hgrowth hlip hX)
      hX_meas,
    fun T ↦ hX.integrable_integral_sum_sq hW_cont T,
    fun Y hY ↦ sde_solution_indist hW_cont hlip hY hX⟩

end Uniqueness

section Counterexample

/-- **Counterexample to literal eq. (2.23) of `arXiv:2409.12102v1`**: on the canonical
one-dimensional Wiener space `MultiWienerSpace (Fin 1)` with Brownian motion $W_t$, the
one-dimensional SDE $dX_t = \mathbf{1}_{\{X_t \ne 0\}}\,dW_t$, $X_0 = 0$, satisfies joint
measurability of $b, \sigma$, linear growth (`HasSDELinearGrowth b σ 1`), literal drift-only
Lipschitz regularity (`HasSDELiteralLipschitz b σ 0`), and $X_0 \in L^2(\mathcal{F}_0, P)$, yet
both $X^{(1)}_t \equiv 0$ and $X^{(2)}_t = W_t$ are strong `L²` solutions (`IsSDESolution`) that
are not indistinguishable. -/
theorem sde_literal_lipschitz_nonunique_counterexample :
    let Ω := MultiWienerSpace (Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let ℱ := multiWienerFiltration (Fin 1)
    let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun m ↦ multiWienerCoord (κ := Fin 1) m
    let hW : ∀ m : Fin 1, IsFilteredPreBrownianReal ℱ (W m) P :=
      fun m ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) m
    let b : ℝ≥0 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let σ : ℝ≥0 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ y ↦ Matrix.of fun _ _ ↦ if y 0 = 0 then 0 else 1
    let X₀ : Ω → Fin 1 → ℝ := fun _ _ ↦ 0
    Measurable (Function.uncurry b) ∧
    Measurable (Function.uncurry σ) ∧
    HasSDELinearGrowth b σ 1 ∧
    HasSDELiteralLipschitz b σ 0 ∧
    (∀ i : Fin 1, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P) ∧
    ∃ X₁ X₂ : ℝ≥0 → Ω → Fin 1 → ℝ,
      IsSDESolution ℱ W P hW b σ X₀ X₁ ∧
      IsSDESolution ℱ W P hW b σ X₀ X₂ ∧
      ¬ ((fun t ω ↦ X₁ t ω 0) ≡ᵐ[P] (fun t ω ↦ X₂ t ω 0)) := by
  intro Ω P ℱ W hW b σ X₀
  have hW_cont : ∀ m : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω) :=
    fun m ↦ Filter.Eventually.of_forall fun ω ↦ continuous_multiWienerCoord (κ := Fin 1) m ω
  have hb_meas : Measurable (Function.uncurry b) := measurable_const
  have hσ_meas : Measurable (Function.uncurry σ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hset : MeasurableSet {p : ℝ≥0 × (Fin 1 → ℝ) | p.2 0 = 0} :=
      (isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage
        ((measurable_pi_apply 0).comp measurable_snd)
    exact Measurable.ite hset measurable_const measurable_const
  have hgrowth : HasSDELinearGrowth b σ 1 := by
    refine hasSDELinearGrowth_iff.mpr fun t y ↦ ?_
    have hb0 : vecEuclidNorm (b t y) = 0 := by simp [b]
    have hσ_le : matFrobNorm (σ t y) ≤ 1 := by
      rw [matFrobNorm_def, Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp only [σ, Matrix.of_apply]
      split_ifs <;> norm_num
    linarith [vecEuclidNorm_nonneg y]
  have hlit : HasSDELiteralLipschitz b σ 0 :=
    hasSDELiteralLipschitz_iff.mpr fun t y z ↦ by simp [b]
  have hX₀ : ∀ i : Fin 1, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P :=
    fun _ ↦ ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hpred_const (c : ℝ) : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ c) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const)
  have hbi0 : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    brownianIntegrable_of_bound (hpred_const 0) (K := 0) fun _ _ ↦ by simp
  refine ⟨hb_meas, hσ_meas, hgrowth, hlit, hX₀,
    fun _ _ _ ↦ 0, fun t ω _ ↦ W 0 t ω, ?_, ?_, ?_⟩
  · refine isSDESolution_iff.mpr fun i ↦ ?_
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hσ0 : (fun s ω ↦ σ s (fun _ ↦ (0 : ℝ)) 0 0) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext s ω; simp [σ]
    have hb0 : (fun s ω ↦ b s (fun _ ↦ (0 : ℝ)) 0) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext s ω; simp [b]
    refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const 0,
      hpred_const 0, Filter.Eventually.of_forall fun _ ↦ continuous_const,
      fun _ ↦ memLp_const 0, by rw [hb0]; exact hbi0,
      fun m ↦ by
        have hm : m = 0 := Fin.eq_zero m
        subst hm; rw [hσ0]; exact hbi0,
      fun t ↦ ?_⟩
    simp only [b, σ, X₀, Matrix.of_apply, Pi.zero_apply, ↓reduceIte, integral_zero, add_zero,
      zero_add, Fin.sum_univ_one]
    filter_upwards [((hW 0).itoIntegral_zero_indist (hW_cont 0)).ae_eq_eval t] with ω h0
    have h0' : (hW 0).itoIntegral (fun _ _ ↦ 0) t ω = 0 := h0
    rw [h0']
  · refine isSDESolution_iff.mpr fun i ↦ ?_
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hpredW : IsStronglyPredictable ℱ (fun t ω ↦ W 0 t ω) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable)
        (fun ω ↦ continuous_multiWienerCoord (κ := Fin 1) 0 ω)
    have hmemW (t : ℝ≥0) : MemLp (fun ω ↦ W 0 t ω) 2 P := by
      have h := memLp_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le (a := t)) 2
      simp only [multiWienerCoord_zero, sub_zero] at h
      exact h
    have hb0 : (fun s ω ↦ b s (fun _ ↦ W 0 s ω) 0) = (0 : ℝ≥0 → Ω → ℝ) := by
      ext s ω; simp [b]
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ s (fun _ ↦ W 0 s ω) 0 0
    have hH_pred : IsStronglyPredictable ℱ H := by
      have hσ00_meas : Measurable (fun p : ℝ≥0 × (Fin 1 → ℝ) ↦ σ p.1 p.2 0 0) :=
        (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hσ_meas)
      exact isStronglyPredictable_comp_vec (X := fun s ω (_ : Fin 1) ↦ W 0 s ω)
        (fun _ ↦ hpredW) hσ00_meas
    have hH_bi : BrownianIntegrable ℱ P H :=
      brownianIntegrable_of_bound hH_pred (K := 1) fun s ω ↦ by
        dsimp only [H, σ, Matrix.of_apply]
        split_ifs <;> norm_num
    have heq_one (T : ℝ≥0) : Function.uncurry H =ᵐ[(timeMeasure T).prod P] (1 : ℝ≥0 × Ω → ℝ) := by
      have hzero_set : ((timeMeasure T).prod P) {p : ℝ≥0 × Ω | H p.1 p.2 ≠ 1} = 0 := by
        have hsub : {p : ℝ≥0 × Ω | H p.1 p.2 ≠ 1} ⊆
            ({(0 : ℝ≥0)} ×ˢ Set.univ) ∪ {p : ℝ≥0 × Ω | p.1 ≠ 0 ∧ W 0 p.1 p.2 = 0} := by
          rintro ⟨s, ω⟩ hp
          simp only [Set.mem_ofPred_eq, H, σ, Matrix.of_apply, ne_eq] at hp
          split_ifs at hp with hw
          · by_cases hs : s = 0
            · exact Or.inl ⟨hs, trivial⟩
            · exact Or.inr ⟨hs, hw⟩
          · exact False.elim (hp rfl)
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · rw [Measure.prod_prod]
          have ht0 : (timeMeasure T) {(0 : ℝ≥0)} = 0 := by
            rw [timeMeasure_eq_nnvolume_restrict,
              Measure.restrict_apply (measurableSet_singleton 0),
              Set.singleton_inter_of_notMem (by simp), measure_empty]
          rw [ht0, zero_mul]
        · have hm_set : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≠ 0 ∧ W 0 p.1 p.2 = 0} := by
            have hW_meas : Measurable (fun p : ℝ≥0 × Ω ↦ W 0 p.1 p.2) :=
              (hpredW.mono ℱ.predictable_le_prod).measurable
            exact (isClosed_singleton (x := (0 : ℝ≥0))).measurableSet.preimage
              measurable_fst |>.compl.inter
              ((isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage hW_meas)
          rw [Measure.prod_apply hm_set]
          have hfiber (s : ℝ≥0) :
              P (Prod.mk s ⁻¹' {p : ℝ≥0 × Ω | p.1 ≠ 0 ∧ W 0 p.1 p.2 = 0}) = 0 := by
            by_cases hs : s = 0
            · subst hs
              have hemp : Prod.mk (0 : ℝ≥0) ⁻¹' {p : ℝ≥0 × Ω | p.1 ≠ 0 ∧ W 0 p.1 p.2 = 0} = ∅ := by
                ext ω; simp
              rw [hemp, measure_empty]
            · have hlaw : HasLaw (fun ω ↦ W 0 s ω) (gaussianReal 0 s) P := by
                have h := hasLaw_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le (a := s))
                have heq_fn :
                    multiWienerCoord (κ := Fin 1) 0 s - multiWienerCoord (κ := Fin 1) 0 0 =
                      fun ω ↦ multiWienerCoord (κ := Fin 1) 0 s ω := by
                  ext ω; simp [multiWienerCoord_zero]
                rw [heq_fn, tsub_zero] at h
                exact h
              have hnull : gaussianReal 0 s {(0 : ℝ)} = 0 :=
                (gaussianReal_absolutelyContinuous 0 hs) (measure_singleton 0)
              have hpre : Prod.mk s ⁻¹' {p : ℝ≥0 × Ω | p.1 ≠ 0 ∧ W 0 p.1 p.2 = 0} =
                  (fun ω ↦ W 0 s ω) ⁻¹' {(0 : ℝ)} := by
                ext ω; simp [hs]
              have hmap : P ((fun ω ↦ W 0 s ω) ⁻¹' {(0 : ℝ)}) = gaussianReal 0 s {(0 : ℝ)} := by
                rw [← hlaw.map_eq, Measure.map_apply
                  ((hpredW.stronglyAdapted s).mono (ℱ.le s)).measurable (measurableSet_singleton 0)]
              rw [hpre]
              exact hmap.trans hnull
          simp_rw [hfiber]
          exact lintegral_zero
      exact ae_iff.mpr hzero_set
    have hito_eq : (hW 0).itoIntegral H ≡ᵐ[P] W 0 :=
      ((hW 0).itoIntegral_congr_indist (hW_cont 0) hH_bi (hpred_const 1) heq_one).trans
        ((hW 0).itoIntegral_one_indist (hW_cont 0))
    refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const 0,
      hpredW, hW_cont 0, hmemW, by rw [hb0]; exact hbi0,
      fun m ↦ by
        have hm : m = 0 := Fin.eq_zero m
        subst hm; exact hH_bi,
      fun t ↦ ?_⟩
    simp only [b, X₀, Pi.zero_apply, integral_zero, add_zero, zero_add, Fin.sum_univ_one]
    filter_upwards [hito_eq.ae_eq_eval t] with ω hω
    exact hω.symm
  · intro hind
    have hae1 : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[P] fun ω ↦ W 0 1 ω := hind.ae_eq_eval 1
    have hsq0 : ∫ ω, (W 0 1 ω) ^ 2 ∂P = 0 := by
      have h0 : ∫ _ω : Ω, (0 : ℝ) ^ 2 ∂P = ∫ ω, (W 0 1 ω) ^ 2 ∂P :=
        integral_congr_ae (hae1.mono fun ω hω ↦ by dsimp only; rw [show (0 : ℝ) = W 0 1 ω from hω])
      have hz : ∫ _ω : Ω, (0 : ℝ) ^ 2 ∂P = 0 := by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rw [integral_zero]
      exact h0.symm.trans hz
    have hsq1 : ∫ ω, (W 0 1 ω) ^ 2 ∂P = 1 := by
      have h := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le (a := 1)) 1
      change ∫ ω, (multiWienerCoord (κ := Fin 1) 0 1 ω) ^ 2 ∂(multiWienerMeasure (Fin 1)) = 1
      simp only [multiWienerCoord_zero, sub_zero, NNReal.coe_one, NNReal.coe_zero, pow_one,
        Nat.mul_one] at h
      norm_num at h
      exact h
    linarith

end Counterexample

end Papers.arxiv_2409_12102

end
end
