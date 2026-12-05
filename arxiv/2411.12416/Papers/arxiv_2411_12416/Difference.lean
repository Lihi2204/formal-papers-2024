/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo M. Colombo, Luca Giuzzi, Francesca
   Marcellini, "Nash Equilibria in Traffic Networks with Multiple Populations and
   Origins-Destinations", arXiv:2411.12416, https://arxiv.org/abs/2411.12416, DOI:
   https://doi.org/10.1007/s10957-025-02706-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12416.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Matrix.Diagonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Mean-Value Travel-Time Differences, Permutation Invariance, and Equilibrium Monotonicity

Formalizes the integral mean-value difference identities, road/route permutation invariance, and
two-population Nash equilibrium inner-product inequality of Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
Sections 2 and 4):

1. Road-level segment-integral partial derivatives (`hatQEntry`, `hatPEntry`, `checkPEntry`,
   `checkQEntry`), their diagonal `N × N` matrices (`hatQMatrix`, `hatPMatrix`, `checkPMatrix`,
   `checkQMatrix`), endpoint-swap symmetry (`hatPEntry_comm`, `checkPEntry_comm`), nonnegativity,
   and the four vector travel-time difference identities (`hatTravelTime_sub_hat_eq`,
   `hatTravelTime_sub_check_eq`, `checkTravelTime_sub_check_eq`, `checkTravelTime_sub_hat_eq`).
2. Invariance and equivariance of incidence-weighted matrices `Γ₁ᵀ * M * Γ₂` under permutations of
   roads and routes (`matrix_submatrix_perm_eq`, `matrix_submatrix_routes_eq`).
3. Repaired equilibrium monotonicity inequalities
   `(\widehat\theta'' - \widehat\theta')^\intercal (\widehat T(\theta'') - \widehat T(\theta')) ≤ 0`
   and
   `(\widecheck\theta'' - \widecheck\theta')^\intercal`
   `(\widecheck T(\theta'') - \widecheck T(\theta')) ≤ 0`
   (`IsNashEquilibrium.dotProduct_hatTravelTime_sub_nonpos`,
   `IsNashEquilibrium.dotProduct_checkTravelTime_sub_nonpos`), uncoupled `= 0` specializations
   (`IsNashEquilibrium.dotProduct_hatTravelTime_sub_eq_zero_of_uncoupled`,
   `IsNashEquilibrium.dotProduct_checkTravelTime_sub_eq_zero_of_uncoupled`), and a coupled two-road
   counterexample to literal equality `= 0` (`exists_counterexample_prop_unique0`).

## Main declarations

In `namespace Papers.arxiv_2411_12416`:
- `Papers.arxiv_2411_12416.TrafficNetwork.hatQEntry`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatPEntry`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkPEntry`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkQEntry`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatPEntry_comm`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkPEntry_comm`.
- `Papers.arxiv_2411_12416.TrafficNetwork.hatQMatrix`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatPMatrix`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkPMatrix`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkQMatrix`.
- `Papers.arxiv_2411_12416.TrafficNetwork.hatTravelTime_sub_hat_eq`,
  `Papers.arxiv_2411_12416.TrafficNetwork.hatTravelTime_sub_check_eq`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkTravelTime_sub_check_eq`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkTravelTime_sub_hat_eq`.
- `Papers.arxiv_2411_12416.matrix_submatrix_perm_eq`,
  `Papers.arxiv_2411_12416.matrix_submatrix_routes_eq`.
- `Papers.arxiv_2411_12416.TrafficNetwork.IsNashEquilibrium.dotProduct_hatTravelTime_sub_nonpos`,
  `TrafficNetwork.IsNashEquilibrium.dotProduct_checkTravelTime_sub_nonpos`,
  `TrafficNetwork.IsNashEquilibrium.dotProduct_hatTravelTime_sub_eq_zero_of_uncoupled`,
  `TrafficNetwork.IsNashEquilibrium.dotProduct_checkTravelTime_sub_eq_zero_of_uncoupled`,
  `Papers.arxiv_2411_12416.exists_counterexample_prop_unique0`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
- `\label{prop:unique0}` (`\eqref{eq:1}`, lines 725–741, proof lines 2629–2785);
- `\label{lem:diff}` (`\eqref{eq:26}`, lines 1781–1891);
- `\label{rem:perm}` (lines 1895–1913).

## Formalization Notes

In Proposition `\ref{prop:unique0}` (`\eqref{eq:1}`, lines 725–741 and proof lines 2759–2772 of
`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`), multiplying the inequality
`\widehat T_j(\theta'') > \widehat T_M(\theta'')` by `-\widehat\theta'_j \le 0` reverses direction,
yielding `≤ 0` rather than `≥ 0` in the second case of the proof. Consequently, the inner products
in `\eqref{eq:1}` satisfy `≤ 0` in general (`dotProduct_hatTravelTime_sub_nonpos`,
`dotProduct_checkTravelTime_sub_nonpos`), equal `0` when the population's road costs are uncoupled
from the other population's load (`dotProduct_hatTravelTime_sub_eq_zero_of_uncoupled`,
`dotProduct_checkTravelTime_sub_eq_zero_of_uncoupled`), and can be strictly negative (`-6`) on a
coupled two-road network satisfying `(IR)`, `(C1)`, and `(C2)`
(`exists_counterexample_prop_unique0`). Also note minor notation typos on line 1823 of
`\eqref{eq:26}` (`\widecheck\Gamma \widehat\theta` for `\widehat\Gamma \widehat\theta` inside
`\widecheck Q`).
-/

public section

open Filter Finset Matrix Set
open scoped Topology ENNReal

namespace Papers.arxiv_2411_12416

/-! ### 1. Mean-Value Derivative Matrices and Travel-Time Difference Identities -/

section MeanValueMatrices

private lemma deriv_segment_toReal_hat {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC1RoadCost τ)
    {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hfinA : τ (a, c) ≠ ⊤) (hfinB : τ (b, c) ≠ ⊤) :
    ((τ (b, c)).toReal - (τ (a, c)).toReal) =
      (b - a) * ∫ s in (0 : ℝ)..1,
        fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (s * b + (1 - s) * a, c) (1, 0) := by
  let p : ℝ → ℝ × ℝ := fun s ↦ (s * b + (1 - s) * a, c)
  have hp_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, p s ∈ unitSquare := fun s hs ↦
    ⟨⟨by nlinarith [hs.1, hs.2, ha.1, hb.1], by nlinarith [hs.1, hs.2, ha.2, hb.2]⟩, hc⟩
  have hm_mem : (max a b, c) ∈ unitSquare :=
    ⟨⟨le_trans ha.1 (le_max_left a b), max_le ha.2 hb.2⟩, hc⟩
  have hfin_max : τ (max a b, c) ≠ ⊤ := by
    rcases le_total a b with hab | hba
    · simpa [max_eq_right hab] using hfinB
    · simpa [max_eq_left hba] using hfinA
  have hp_fin : ∀ s ∈ Set.Icc (0 : ℝ) 1, τ (p s) ≠ ⊤ := fun s hs ↦ by
    have hle : (p s).1 ≤ max a b := by
      have h1 : s * b ≤ s * max a b := mul_le_mul_of_nonneg_left (le_max_right a b) hs.1
      have h2 : (1 - s) * a ≤ (1 - s) * max a b :=
        mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hs.2)
      dsimp only [p]; linarith
    exact ne_top_of_le_ne_top hfin_max
      (hτ.isRoadCost.isWeaklyIncreasingBoth.mono_fst (hp_mem s hs).1 hm_mem.1 hc hle)
  let g : ℝ → ℝ := fun s ↦ (τ (p s)).toReal
  let g' : ℝ → ℝ := fun s ↦
    (b - a) * fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (p s) (1, 0)
  have hp_cont : Continuous p := by fun_prop
  have hp_deriv : ∀ s : ℝ, HasDerivAt p (b - a, 0) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * b + (1 - t) * a) (1 * b + (0 - 1) * a) s := by
      have ha_fn : HasDerivAt (fun t : ℝ ↦ (1 - t) * a) ((0 - 1) * a) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const a
      exact ((hasDerivAt_id s).mul_const b).add ha_fn
    have h1' : HasDerivAt (fun t : ℝ ↦ t * b + (1 - t) * a) (b - a) s := by
      convert h1 using 1; ring
    exact h1'.prodMk (hasDerivAt_const s c)
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Set.Icc 0 1) s := by
    intro s hs
    have hfderiv : HasFDerivWithinAt (fun q ↦ (τ q).toReal)
        (fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (p s)) unitSquare (p s) :=
      ((hτ.contDiffWithinAt (hp_mem s hs) (hp_fin s hs)).differentiableWithinAt
        one_ne_zero).hasFDerivWithinAt
    have hc' := hfderiv.comp_hasDerivWithinAt s (hp_deriv s).hasDerivWithinAt
      (fun t ht ↦ hp_mem t ht)
    have hdir : ((fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (p s)) (b - a, 0)) = g' s := by
      have hsmul : (b - a, (0 : ℝ)) = (b - a) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hsmul, map_smul, smul_eq_mul]
    rw [hdir] at hc'
    exact hc'
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  have hfderiv_cont : ContinuousOn
      (fun s ↦ fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (p s)) (Set.Icc 0 1) :=
    fun s hs ↦ (hτ.continuousWithinAt_fderivWithin (hp_mem s hs) (hp_fin s hs)).comp
      hp_cont.continuousWithinAt (fun t ht ↦ hp_mem t ht)
  have hg'_cont : ContinuousOn g' (Set.Icc 0 1) :=
    continuousOn_const.mul fun s hs ↦ (hfderiv_cont s hs).clm_apply continuousWithinAt_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hg_cont
    (fun s hs ↦ (hg_deriv s (Set.Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨hs.1.le, hs.2⟩))
    (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hg0 : g 0 = (τ (a, c)).toReal := by simp [g, p]
  have hg1 : g 1 = (τ (b, c)).toReal := by simp [g, p]
  rw [hg0, hg1] at hFTC
  rw [← hFTC]
  simp [g', p, intervalIntegral.integral_const_mul]

private lemma deriv_segment_toReal_check {τ : ℝ × ℝ → ℝ≥0∞} (hτ : IsC1RoadCost τ)
    {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hfinA : τ (a, b) ≠ ⊤) (hfinC : τ (a, c) ≠ ⊤) :
    ((τ (a, c)).toReal - (τ (a, b)).toReal) =
      (c - b) * ∫ s in (0 : ℝ)..1,
        fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (a, s * c + (1 - s) * b) (0, 1) := by
  let swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ swap q) unitSquare unitSquare := fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hτ' : IsC1RoadCost (fun q ↦ τ (swap q)) :=
    ⟨⟨hτ.isRoadCost.continuousOn.comp swap.continuous.continuousOn hmaps,
      ⟨fun _ ha' _ hb₁ _ hb₂ hle ↦ hτ.isRoadCost.isWeaklyIncreasingBoth.mono_fst hb₁ hb₂ ha' hle,
       fun _ ha₁ _ ha₂ _ hb' hle ↦ hτ.isRoadCost.isWeaklyIncreasingBoth.mono_snd hb' ha₁ ha₂ hle⟩⟩,
      fun q hq hqfin ↦ (hτ.contDiffWithinAt (hmaps hq) hqfin).comp q
        swap.contDiff.contDiffWithinAt hmaps⟩
  have hres := deriv_segment_toReal_hat hτ' hb hc ha hfinA hfinC
  have hint_eq : ∫ s in (0 : ℝ)..1,
      fderivWithin ℝ (fun q ↦ (τ (swap q)).toReal) unitSquare (s * c + (1 - s) * b, a) (1, 0) =
      ∫ s in (0 : ℝ)..1,
        fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (a, s * c + (1 - s) * b) (0, 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    let q₀ : ℝ × ℝ := (s * c + (1 - s) * b, a)
    have hq₀ : q₀ ∈ unitSquare := ⟨⟨by nlinarith [hs.1, hs.2, hb.1, hc.1],
      by nlinarith [hs.1, hs.2, hb.2, hc.2]⟩, ha⟩
    by_cases hdiff : DifferentiableWithinAt ℝ (fun q ↦ (τ q).toReal) unitSquare (swap q₀)
    · have heq := (hdiff.hasFDerivWithinAt.comp q₀ swap.hasFDerivWithinAt hmaps).fderivWithin
        (uniqueDiffOn_unitSquare _ hq₀)
      change fderivWithin ℝ ((fun q ↦ (τ q).toReal) ∘ ⇑swap) unitSquare q₀ (1, 0) = _
      rw [heq]; simp [swap, q₀]
    · have hdiff' : ¬ DifferentiableWithinAt ℝ (fun q ↦ (τ (swap q)).toReal) unitSquare q₀ := by
        intro h
        let swapInv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).symm.toContinuousLinearMap
        have hmapsInv : Set.MapsTo (fun q : ℝ × ℝ ↦ swapInv q) unitSquare unitSquare :=
          fun _ hq ↦ ⟨hq.2, hq.1⟩
        have hcomp := (h.hasFDerivWithinAt.comp (swap q₀) swapInv.hasFDerivWithinAt hmapsInv)
        have hfun : (fun q ↦ (τ (swap q)).toReal) ∘ ⇑swapInv = fun q ↦ (τ q).toReal := by
          ext q; simp [swap, swapInv]
        rw [hfun] at hcomp
        exact hdiff (by simpa [swap, swapInv, q₀] using hcomp.differentiableWithinAt)
      have hzero1 := fderivWithin_zero_of_not_differentiableWithinAt hdiff
      have hzero2 := fderivWithin_zero_of_not_differentiableWithinAt hdiff'
      change fderivWithin ℝ (fun q ↦ (τ (swap q)).toReal) unitSquare q₀ (1, 0) =
        fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare (swap q₀) (0, 1)
      rw [hzero1, hzero2]; simp
  simpa [swap] using hres.trans (by rw [hint_eq])

private lemma roadLoad_fst_seg_nonneg_aux {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (τ : ℝ × ℝ → ℝ≥0∞) (hτ : IsC1RoadCost τ) (h : Fin N)
    {θHat' θHat'' : Fin nHat → ℝ} {θCheck : Fin nCheck → ℝ}
    (hθ' : θHat' ∈ simplex nHat) (hθ'' : θHat'' ∈ simplex nHat) (hθc : θCheck ∈ simplex nCheck)
    (hfin' : τ ((net.hatIncidence *ᵥ θHat') h, (net.checkIncidence *ᵥ θCheck) h) ≠ ⊤)
    (hfin'' : τ ((net.hatIncidence *ᵥ θHat'') h, (net.checkIncidence *ᵥ θCheck) h) ≠ ⊤) :
    0 ≤ ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare
      ((net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h,
        (net.checkIncidence *ᵥ θCheck) h) (1, 0) := by
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
  have hseg : s • θHat'' + (1 - s) • θHat' ∈ simplex nHat :=
    convex_simplex nHat hθ'' hθ' hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
  have hmem := net.roadLoad_mem_unitSquare (θ := (s • θHat'' + (1 - s) • θHat', θCheck))
    ⟨hseg, hθc⟩ h
  have hfin_max : τ (max ((net.hatIncidence *ᵥ θHat') h) ((net.hatIncidence *ᵥ θHat'') h),
      (net.checkIncidence *ᵥ θCheck) h) ≠ ⊤ := by
    rcases le_total ((net.hatIncidence *ᵥ θHat') h) ((net.hatIncidence *ᵥ θHat'') h) with hle | hle
    · simpa [max_eq_right hle] using hfin''
    · simpa [max_eq_left hle] using hfin'
  have hm1 : max ((net.hatIncidence *ᵥ θHat') h) ((net.hatIncidence *ᵥ θHat'') h) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (net.hatIncidence_mulVec_mem_Icc hθ' h).1 (le_max_left _ _),
      max_le (net.hatIncidence_mulVec_mem_Icc hθ' h).2 (net.hatIncidence_mulVec_mem_Icc hθ'' h).2⟩
  have hle : (net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h ≤
      max ((net.hatIncidence *ᵥ θHat') h) ((net.hatIncidence *ᵥ θHat'') h) := by
    rw [show (net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h =
        s * (net.hatIncidence *ᵥ θHat'') h + (1 - s) * (net.hatIncidence *ᵥ θHat') h by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]]
    have h1 : s * (net.hatIncidence *ᵥ θHat'') h ≤
        s * max ((net.hatIncidence *ᵥ θHat') h) ((net.hatIncidence *ᵥ θHat'') h) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1
    have h2 : (1 - s) * (net.hatIncidence *ᵥ θHat') h ≤
        (1 - s) * max ((net.hatIncidence *ᵥ θHat') h) ((net.hatIncidence *ᵥ θHat'') h) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hs.2)
    linarith
  exact hτ.fderivWithin_fst_nonneg hmem (ne_top_of_le_ne_top hfin_max
    (hτ.isRoadCost.isWeaklyIncreasingBoth.mono_fst hmem.1 hm1
      (net.checkIncidence_mulVec_mem_Icc hθc h) hle))

private lemma roadLoad_snd_seg_nonneg_aux {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (τ : ℝ × ℝ → ℝ≥0∞) (hτ : IsC1RoadCost τ) (h : Fin N)
    {θHat : Fin nHat → ℝ} {θCheck' θCheck'' : Fin nCheck → ℝ}
    (hθ : θHat ∈ simplex nHat) (hθ' : θCheck' ∈ simplex nCheck) (hθ'' : θCheck'' ∈ simplex nCheck)
    (hfin' : τ ((net.hatIncidence *ᵥ θHat) h, (net.checkIncidence *ᵥ θCheck') h) ≠ ⊤)
    (hfin'' : τ ((net.hatIncidence *ᵥ θHat) h, (net.checkIncidence *ᵥ θCheck'') h) ≠ ⊤) :
    0 ≤ ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (τ q).toReal) unitSquare
      ((net.hatIncidence *ᵥ θHat) h,
        (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1) := by
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
  have hseg : s • θCheck'' + (1 - s) • θCheck' ∈ simplex nCheck :=
    convex_simplex nCheck hθ'' hθ' hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
  have hmem := net.roadLoad_mem_unitSquare (θ := (θHat, s • θCheck'' + (1 - s) • θCheck'))
    ⟨hθ, hseg⟩ h
  have hfin_max : τ ((net.hatIncidence *ᵥ θHat) h,
      max ((net.checkIncidence *ᵥ θCheck') h) ((net.checkIncidence *ᵥ θCheck'') h)) ≠ ⊤ := by
    rcases le_total ((net.checkIncidence *ᵥ θCheck') h)
        ((net.checkIncidence *ᵥ θCheck'') h) with hle | hle
    · simpa [max_eq_right hle] using hfin''
    · simpa [max_eq_left hle] using hfin'
  have hm2 : max ((net.checkIncidence *ᵥ θCheck') h) ((net.checkIncidence *ᵥ θCheck'') h) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (net.checkIncidence_mulVec_mem_Icc hθ' h).1 (le_max_left _ _),
      max_le (net.checkIncidence_mulVec_mem_Icc hθ' h).2
        (net.checkIncidence_mulVec_mem_Icc hθ'' h).2⟩
  have hle : (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h ≤
      max ((net.checkIncidence *ᵥ θCheck') h) ((net.checkIncidence *ᵥ θCheck'') h) := by
    rw [show (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h =
        s * (net.checkIncidence *ᵥ θCheck'') h + (1 - s) * (net.checkIncidence *ᵥ θCheck') h by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]]
    have h1 : s * (net.checkIncidence *ᵥ θCheck'') h ≤
        s * max ((net.checkIncidence *ᵥ θCheck') h) ((net.checkIncidence *ᵥ θCheck'') h) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1
    have h2 : (1 - s) * (net.checkIncidence *ᵥ θCheck') h ≤
        (1 - s) * max ((net.checkIncidence *ᵥ θCheck') h) ((net.checkIncidence *ᵥ θCheck'') h) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hs.2)
    linarith
  exact hτ.fderivWithin_snd_nonneg hmem (ne_top_of_le_ne_top hfin_max
    (hτ.isRoadCost.isWeaklyIncreasingBoth.mono_snd (net.hatIncidence_mulVec_mem_Icc hθ h)
      hmem.2 hm2 hle))

namespace TrafficNetwork

variable {J N nHat nCheck : ℕ}

/-- Road-level hat self-derivative segment integral `\widehat Q_h`. -/
noncomputable def hatQEntry (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
    ((net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h,
      (net.checkIncidence *ᵥ θCheck) h) (1, 0)

/-- Definitional unfolding of `TrafficNetwork.hatQEntry`. -/
theorem hatQEntry_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) :
    net.hatQEntry costs h θHat' θHat'' θCheck =
      ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
        ((net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h,
          (net.checkIncidence *ᵥ θCheck) h) (1, 0) := by rfl

/-- Road-level hat cross-derivative segment integral `\widehat P_h`. -/
noncomputable def hatPEntry (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
    ((net.hatIncidence *ᵥ θHat) h,
      (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1)

/-- Definitional unfolding of `TrafficNetwork.hatPEntry`. -/
theorem hatPEntry_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) :
    net.hatPEntry costs h θHat θCheck' θCheck'' =
      ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
        ((net.hatIncidence *ᵥ θHat) h,
          (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1) := by rfl

/-- Road-level check cross-derivative segment integral `\widecheck P_h`. -/
noncomputable def checkPEntry (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
    ((net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h,
      (net.checkIncidence *ᵥ θCheck) h) (1, 0)

/-- Definitional unfolding of `TrafficNetwork.checkPEntry`. -/
theorem checkPEntry_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) :
    net.checkPEntry costs h θHat' θHat'' θCheck =
      ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
        ((net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h,
          (net.checkIncidence *ᵥ θCheck) h) (1, 0) := by rfl

/-- Road-level check self-derivative segment integral `\widecheck Q_h`. -/
noncomputable def checkQEntry (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
    ((net.hatIncidence *ᵥ θHat) h,
      (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1)

/-- Definitional unfolding of `TrafficNetwork.checkQEntry`. -/
theorem checkQEntry_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) :
    net.checkQEntry costs h θHat θCheck' θCheck'' =
      ∫ s in (0 : ℝ)..1, fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
        ((net.hatIncidence *ᵥ θHat) h,
          (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1) := by rfl

/-- Symmetry of `hatPEntry` under swapping its two varying simplex arguments. -/
theorem hatPEntry_comm (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) :
    net.hatPEntry costs h θHat θCheck' θCheck'' =
      net.hatPEntry costs h θHat θCheck'' θCheck' := by
  rw [hatPEntry_def, hatPEntry_def]
  let f : ℝ → ℝ := fun s ↦ fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
    ((net.hatIncidence *ᵥ θHat) h,
      (net.checkIncidence *ᵥ (s • θCheck' + (1 - s) • θCheck'')) h) (0, 1)
  have hswap : ∀ s : ℝ, f (1 - s) = fderivWithin ℝ (fun q ↦ (costs.hat h q).toReal) unitSquare
      ((net.hatIncidence *ᵥ θHat) h,
        (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h) (0, 1) := fun s ↦ by
    dsimp only [f]
    rw [show (1 - s) • θCheck' + (1 - (1 - s)) • θCheck'' = s • θCheck'' + (1 - s) • θCheck'
      from funext fun i ↦ by simp; ring]
  simp_rw [← hswap]
  have hcomp := (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ)) f 1).symm
  simp only [sub_zero, sub_self] at hcomp
  exact hcomp.symm

/-- Symmetry of `checkPEntry` under swapping its two varying simplex arguments. -/
theorem checkPEntry_comm (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (h : Fin N) (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) :
    net.checkPEntry costs h θHat' θHat'' θCheck =
      net.checkPEntry costs h θHat'' θHat' θCheck := by
  rw [checkPEntry_def, checkPEntry_def]
  let f : ℝ → ℝ := fun s ↦ fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
    ((net.hatIncidence *ᵥ (s • θHat' + (1 - s) • θHat'')) h,
      (net.checkIncidence *ᵥ θCheck) h) (1, 0)
  have hswap : ∀ s : ℝ, f (1 - s) = fderivWithin ℝ (fun q ↦ (costs.check h q).toReal) unitSquare
      ((net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h,
        (net.checkIncidence *ᵥ θCheck) h) (1, 0) := fun s ↦ by
    dsimp only [f]
    rw [show (1 - s) • θHat' + (1 - (1 - s)) • θHat'' = s • θHat'' + (1 - s) • θHat'
      from funext fun i ↦ by simp; ring]
  simp_rw [← hswap]
  have hcomp := (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ)) f 1).symm
  simp only [sub_zero, sub_self] at hcomp
  exact hcomp.symm

/-- Diagonal `N × N` matrix `\widehat Q` with road entries `hatQEntry`. -/
noncomputable def hatQMatrix (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun h ↦ net.hatQEntry costs h θHat' θHat'' θCheck

/-- Definitional unfolding of `TrafficNetwork.hatQMatrix`. -/
theorem hatQMatrix_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) :
    net.hatQMatrix costs θHat' θHat'' θCheck =
      Matrix.diagonal fun h ↦ net.hatQEntry costs h θHat' θHat'' θCheck := by rfl

/-- Entrywise evaluation of `TrafficNetwork.hatQMatrix`. -/
@[simp, grind =]
theorem hatQMatrix_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) (h₁ h₂ : Fin N) :
    net.hatQMatrix costs θHat' θHat'' θCheck h₁ h₂ =
      if h₁ = h₂ then net.hatQEntry costs h₁ θHat' θHat'' θCheck else 0 := by
  exact Matrix.diagonal_apply _ h₁ h₂

/-- Diagonal `N × N` matrix `\widehat P` with road entries `hatPEntry`. -/
noncomputable def hatPMatrix (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun h ↦ net.hatPEntry costs h θHat θCheck' θCheck''

/-- Definitional unfolding of `TrafficNetwork.hatPMatrix`. -/
theorem hatPMatrix_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) :
    net.hatPMatrix costs θHat θCheck' θCheck'' =
      Matrix.diagonal fun h ↦ net.hatPEntry costs h θHat θCheck' θCheck'' := by rfl

/-- Entrywise evaluation of `TrafficNetwork.hatPMatrix`. -/
@[simp, grind =]
theorem hatPMatrix_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h₁ h₂ : Fin N) :
    net.hatPMatrix costs θHat θCheck' θCheck'' h₁ h₂ =
      if h₁ = h₂ then net.hatPEntry costs h₁ θHat θCheck' θCheck'' else 0 := by
  exact Matrix.diagonal_apply _ h₁ h₂

/-- Diagonal `N × N` matrix `\widecheck P` with road entries `checkPEntry`. -/
noncomputable def checkPMatrix (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun h ↦ net.checkPEntry costs h θHat' θHat'' θCheck

/-- Definitional unfolding of `TrafficNetwork.checkPMatrix`. -/
theorem checkPMatrix_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) :
    net.checkPMatrix costs θHat' θHat'' θCheck =
      Matrix.diagonal fun h ↦ net.checkPEntry costs h θHat' θHat'' θCheck := by rfl

/-- Entrywise evaluation of `TrafficNetwork.checkPMatrix`. -/
@[simp, grind =]
theorem checkPMatrix_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat' θHat'' : Fin nHat → ℝ) (θCheck : Fin nCheck → ℝ) (h₁ h₂ : Fin N) :
    net.checkPMatrix costs θHat' θHat'' θCheck h₁ h₂ =
      if h₁ = h₂ then net.checkPEntry costs h₁ θHat' θHat'' θCheck else 0 := by
  exact Matrix.diagonal_apply _ h₁ h₂

/-- Diagonal `N × N` matrix `\widecheck Q` with road entries `checkQEntry`. -/
noncomputable def checkQMatrix (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun h ↦ net.checkQEntry costs h θHat θCheck' θCheck''

/-- Definitional unfolding of `TrafficNetwork.checkQMatrix`. -/
theorem checkQMatrix_def (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) :
    net.checkQMatrix costs θHat θCheck' θCheck'' =
      Matrix.diagonal fun h ↦ net.checkQEntry costs h θHat θCheck' θCheck'' := by rfl

/-- Entrywise evaluation of `TrafficNetwork.checkQMatrix`. -/
@[simp, grind =]
theorem checkQMatrix_apply (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (θHat : Fin nHat → ℝ) (θCheck' θCheck'' : Fin nCheck → ℝ) (h₁ h₂ : Fin N) :
    net.checkQMatrix costs θHat θCheck' θCheck'' h₁ h₂ =
      if h₁ = h₂ then net.checkQEntry costs h₁ θHat θCheck' θCheck'' else 0 := by
  exact Matrix.diagonal_apply _ h₁ h₂

/-- Nonnegativity of `hatQEntry` when `costs.hat h` is finite at both endpoints on `[0, 1]²`. -/
theorem hatQEntry_nonneg (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) (h : Fin N) {θHat' θHat'' : Fin nHat → ℝ}
    {θCheck : Fin nCheck → ℝ} (hθ' : θHat' ∈ simplex nHat) (hθ'' : θHat'' ∈ simplex nHat)
    (hθc : θCheck ∈ simplex nCheck)
    (hfin' : costs.hat h ((net.hatIncidence *ᵥ θHat') h, (net.checkIncidence *ᵥ θCheck) h) ≠ ⊤)
    (hfin'' : costs.hat h ((net.hatIncidence *ᵥ θHat'') h, (net.checkIncidence *ᵥ θCheck) h) ≠ ⊤) :
    0 ≤ net.hatQEntry costs h θHat' θHat'' θCheck := by
  exact roadLoad_fst_seg_nonneg_aux net (costs.hat h) (hC1 h).1 h hθ' hθ'' hθc hfin' hfin''

/-- Nonnegativity of `hatPEntry` whenever `costs.hat h` is finite at both endpoints. -/
theorem hatPEntry_nonneg (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) (h : Fin N) {θHat : Fin nHat → ℝ}
    {θCheck' θCheck'' : Fin nCheck → ℝ} (hθ : θHat ∈ simplex nHat)
    (hθ' : θCheck' ∈ simplex nCheck) (hθ'' : θCheck'' ∈ simplex nCheck)
    (hfin' : costs.hat h ((net.hatIncidence *ᵥ θHat) h, (net.checkIncidence *ᵥ θCheck') h) ≠ ⊤)
    (hfin'' : costs.hat h ((net.hatIncidence *ᵥ θHat) h, (net.checkIncidence *ᵥ θCheck'') h) ≠ ⊤) :
    0 ≤ net.hatPEntry costs h θHat θCheck' θCheck'' := by
  exact roadLoad_snd_seg_nonneg_aux net (costs.hat h) (hC1 h).1 h hθ hθ' hθ'' hfin' hfin''

/-- Nonnegativity of `checkPEntry` whenever `costs.check h` is finite at both endpoints. -/
theorem checkPEntry_nonneg (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) (h : Fin N) {θHat' θHat'' : Fin nHat → ℝ}
    {θCheck : Fin nCheck → ℝ} (hθ' : θHat' ∈ simplex nHat) (hθ'' : θHat'' ∈ simplex nHat)
    (hθc : θCheck ∈ simplex nCheck)
    (hfin' : costs.check h ((net.hatIncidence *ᵥ θHat') h, (net.checkIncidence *ᵥ θCheck) h) ≠ ⊤)
    (hfin'' :
      costs.check h ((net.hatIncidence *ᵥ θHat'') h, (net.checkIncidence *ᵥ θCheck) h) ≠ ⊤) :
    0 ≤ net.checkPEntry costs h θHat' θHat'' θCheck := by
  exact roadLoad_fst_seg_nonneg_aux net (costs.check h) (hC1 h).2 h hθ' hθ'' hθc hfin' hfin''

/-- Nonnegativity of `checkQEntry` whenever `costs.check h` is finite at both endpoints. -/
theorem checkQEntry_nonneg (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) (h : Fin N) {θHat : Fin nHat → ℝ}
    {θCheck' θCheck'' : Fin nCheck → ℝ} (hθ : θHat ∈ simplex nHat)
    (hθ' : θCheck' ∈ simplex nCheck) (hθ'' : θCheck'' ∈ simplex nCheck)
    (hfin' : costs.check h ((net.hatIncidence *ᵥ θHat) h, (net.checkIncidence *ᵥ θCheck') h) ≠ ⊤)
    (hfin'' :
      costs.check h ((net.hatIncidence *ᵥ θHat) h, (net.checkIncidence *ᵥ θCheck'') h) ≠ ⊤) :
    0 ≤ net.checkQEntry costs h θHat θCheck' θCheck'' := by
  exact roadLoad_snd_seg_nonneg_aux net (costs.check h) (hC1 h).2 h hθ hθ' hθ'' hfin' hfin''

/-- Mean-value difference identity for hat route travel times as the hat strategy varies at fixed
check strategy under Condition `(C1)`. -/
theorem hatTravelTime_sub_hat_eq (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) {θHat' θHat'' : Fin nHat → ℝ} {θCheck : Fin nCheck → ℝ}
    (hθ' : θHat' ∈ simplex nHat) (hθ'' : θHat'' ∈ simplex nHat) (hθc : θCheck ∈ simplex nCheck)
    (hfin : ∀ i : Fin nHat,
      net.hatTravelTime costs (θHat'', θCheck) i ≠ ⊤ ∧
        net.hatTravelTime costs (θHat', θCheck) i ≠ ⊤) :
    (fun i ↦ (net.hatTravelTime costs (θHat'', θCheck) i).toReal -
      (net.hatTravelTime costs (θHat', θCheck) i).toReal) =
      (net.hatIncidenceᵀ * net.hatQMatrix costs θHat' θHat'' θCheck * net.hatIncidence) *ᵥ
        (θHat'' - θHat') := by
  ext i
  rw [net.hatTravelTime_toReal_eq_sum costs (hfin i).1,
    net.hatTravelTime_toReal_eq_sum costs (hfin i).2, ← Finset.sum_sub_distrib]
  have hrhs : ((net.hatIncidenceᵀ * net.hatQMatrix costs θHat' θHat'' θCheck * net.hatIncidence) *ᵥ
      (θHat'' - θHat')) i =
      ∑ h : Fin N, net.hatIncidence h i *
        (net.hatQEntry costs h θHat' θHat'' θCheck *
          ((net.hatIncidence *ᵥ θHat'') h - (net.hatIncidence *ᵥ θHat') h)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.transpose_apply, hatQMatrix_def, Matrix.mulVec_diagonal, Matrix.mulVec_sub]; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hh : h ∈ (net.hatRoutes i).roads
  · have hfin'' := (net.hatTravelTime_ne_top_iff costs (θHat'', θCheck) i).mp (hfin i).1 h hh
    have hfin' := (net.hatTravelTime_ne_top_iff costs (θHat', θCheck) i).mp (hfin i).2 h hh
    have hdiff := deriv_segment_toReal_hat (hC1 h).1
      (net.hatIncidence_mulVec_mem_Icc hθ' h) (net.hatIncidence_mulVec_mem_Icc hθ'' h)
      (net.checkIncidence_mulVec_mem_Icc hθc h) hfin' hfin''
    have heq_seg : ∀ s : ℝ, s * (net.hatIncidence *ᵥ θHat'') h +
        (1 - s) * (net.hatIncidence *ᵥ θHat') h =
        (net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h := fun s ↦ by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    simp_rw [heq_seg] at hdiff
    rw [← mul_sub, hdiff, hatQEntry_def]; ring
  · simp [hh]

/-- Mean-value difference identity for hat route travel times as the check strategy varies at fixed
hat strategy under Condition `(C1)`. -/
theorem hatTravelTime_sub_check_eq (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) {θHat : Fin nHat → ℝ} {θCheck' θCheck'' : Fin nCheck → ℝ}
    (hθ : θHat ∈ simplex nHat) (hθ' : θCheck' ∈ simplex nCheck) (hθ'' : θCheck'' ∈ simplex nCheck)
    (hfin : ∀ i : Fin nHat,
      net.hatTravelTime costs (θHat, θCheck'') i ≠ ⊤ ∧
        net.hatTravelTime costs (θHat, θCheck') i ≠ ⊤) :
    (fun i ↦ (net.hatTravelTime costs (θHat, θCheck'') i).toReal -
      (net.hatTravelTime costs (θHat, θCheck') i).toReal) =
      (net.hatIncidenceᵀ * net.hatPMatrix costs θHat θCheck' θCheck'' * net.checkIncidence) *ᵥ
        (θCheck'' - θCheck') := by
  ext i
  rw [net.hatTravelTime_toReal_eq_sum costs (hfin i).1,
    net.hatTravelTime_toReal_eq_sum costs (hfin i).2, ← Finset.sum_sub_distrib]
  have hrhs : ((net.hatIncidenceᵀ * net.hatPMatrix costs θHat θCheck' θCheck'' *
      net.checkIncidence) *ᵥ (θCheck'' - θCheck')) i =
      ∑ h : Fin N, net.hatIncidence h i *
        (net.hatPEntry costs h θHat θCheck' θCheck'' *
          ((net.checkIncidence *ᵥ θCheck'') h - (net.checkIncidence *ᵥ θCheck') h)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.transpose_apply, hatPMatrix_def, Matrix.mulVec_diagonal, Matrix.mulVec_sub]; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hh : h ∈ (net.hatRoutes i).roads
  · have hfin'' := (net.hatTravelTime_ne_top_iff costs (θHat, θCheck'') i).mp (hfin i).1 h hh
    have hfin' := (net.hatTravelTime_ne_top_iff costs (θHat, θCheck') i).mp (hfin i).2 h hh
    have hdiff := deriv_segment_toReal_check (hC1 h).1
      (net.hatIncidence_mulVec_mem_Icc hθ h) (net.checkIncidence_mulVec_mem_Icc hθ' h)
      (net.checkIncidence_mulVec_mem_Icc hθ'' h) hfin' hfin''
    have heq_seg : ∀ s : ℝ, s * (net.checkIncidence *ᵥ θCheck'') h +
        (1 - s) * (net.checkIncidence *ᵥ θCheck') h =
        (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h := fun s ↦ by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    simp_rw [heq_seg] at hdiff
    rw [← mul_sub, hdiff, hatPEntry_def]; ring
  · simp [hh]

/-- Mean-value difference identity for check route travel times as the check strategy varies at
fixed hat strategy under Condition `(C1)`. -/
theorem checkTravelTime_sub_check_eq (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) {θHat : Fin nHat → ℝ} {θCheck' θCheck'' : Fin nCheck → ℝ}
    (hθ : θHat ∈ simplex nHat) (hθ' : θCheck' ∈ simplex nCheck) (hθ'' : θCheck'' ∈ simplex nCheck)
    (hfin : ∀ i : Fin nCheck,
      net.checkTravelTime costs (θHat, θCheck'') i ≠ ⊤ ∧
        net.checkTravelTime costs (θHat, θCheck') i ≠ ⊤) :
    (fun i ↦ (net.checkTravelTime costs (θHat, θCheck'') i).toReal -
      (net.checkTravelTime costs (θHat, θCheck') i).toReal) =
      (net.checkIncidenceᵀ * net.checkQMatrix costs θHat θCheck' θCheck'' * net.checkIncidence) *ᵥ
        (θCheck'' - θCheck') := by
  ext i
  rw [net.checkTravelTime_toReal_eq_sum costs (hfin i).1,
    net.checkTravelTime_toReal_eq_sum costs (hfin i).2, ← Finset.sum_sub_distrib]
  have hrhs : ((net.checkIncidenceᵀ * net.checkQMatrix costs θHat θCheck' θCheck'' *
      net.checkIncidence) *ᵥ (θCheck'' - θCheck')) i =
      ∑ h : Fin N, net.checkIncidence h i *
        (net.checkQEntry costs h θHat θCheck' θCheck'' *
          ((net.checkIncidence *ᵥ θCheck'') h - (net.checkIncidence *ᵥ θCheck') h)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.transpose_apply, checkQMatrix_def, Matrix.mulVec_diagonal, Matrix.mulVec_sub]; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hh : h ∈ (net.checkRoutes i).roads
  · have hfin'' := (net.checkTravelTime_ne_top_iff costs (θHat, θCheck'') i).mp (hfin i).1 h hh
    have hfin' := (net.checkTravelTime_ne_top_iff costs (θHat, θCheck') i).mp (hfin i).2 h hh
    have hdiff := deriv_segment_toReal_check (hC1 h).2
      (net.hatIncidence_mulVec_mem_Icc hθ h) (net.checkIncidence_mulVec_mem_Icc hθ' h)
      (net.checkIncidence_mulVec_mem_Icc hθ'' h) hfin' hfin''
    have heq_seg : ∀ s : ℝ, s * (net.checkIncidence *ᵥ θCheck'') h +
        (1 - s) * (net.checkIncidence *ᵥ θCheck') h =
        (net.checkIncidence *ᵥ (s • θCheck'' + (1 - s) • θCheck')) h := fun s ↦ by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    simp_rw [heq_seg] at hdiff
    rw [← mul_sub, hdiff, checkQEntry_def]; ring
  · simp [hh]

/-- Mean-value difference identity for check route travel times as the hat strategy varies at fixed
check strategy under Condition `(C1)`. -/
theorem checkTravelTime_sub_hat_eq (net : TrafficNetwork J N nHat nCheck) {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs) {θHat' θHat'' : Fin nHat → ℝ} {θCheck : Fin nCheck → ℝ}
    (hθ' : θHat' ∈ simplex nHat) (hθ'' : θHat'' ∈ simplex nHat) (hθc : θCheck ∈ simplex nCheck)
    (hfin : ∀ i : Fin nCheck,
      net.checkTravelTime costs (θHat'', θCheck) i ≠ ⊤ ∧
        net.checkTravelTime costs (θHat', θCheck) i ≠ ⊤) :
    (fun i ↦ (net.checkTravelTime costs (θHat'', θCheck) i).toReal -
      (net.checkTravelTime costs (θHat', θCheck) i).toReal) =
      (net.checkIncidenceᵀ * net.checkPMatrix costs θHat' θHat'' θCheck * net.hatIncidence) *ᵥ
        (θHat'' - θHat') := by
  ext i
  rw [net.checkTravelTime_toReal_eq_sum costs (hfin i).1,
    net.checkTravelTime_toReal_eq_sum costs (hfin i).2, ← Finset.sum_sub_distrib]
  have hrhs : ((net.checkIncidenceᵀ * net.checkPMatrix costs θHat' θHat'' θCheck *
      net.hatIncidence) *ᵥ (θHat'' - θHat')) i =
      ∑ h : Fin N, net.checkIncidence h i *
        (net.checkPEntry costs h θHat' θHat'' θCheck *
          ((net.hatIncidence *ᵥ θHat'') h - (net.hatIncidence *ᵥ θHat') h)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.transpose_apply, checkPMatrix_def, Matrix.mulVec_diagonal, Matrix.mulVec_sub]; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hh : h ∈ (net.checkRoutes i).roads
  · have hfin'' := (net.checkTravelTime_ne_top_iff costs (θHat'', θCheck) i).mp (hfin i).1 h hh
    have hfin' := (net.checkTravelTime_ne_top_iff costs (θHat', θCheck) i).mp (hfin i).2 h hh
    have hdiff := deriv_segment_toReal_hat (hC1 h).2
      (net.hatIncidence_mulVec_mem_Icc hθ' h) (net.hatIncidence_mulVec_mem_Icc hθ'' h)
      (net.checkIncidence_mulVec_mem_Icc hθc h) hfin' hfin''
    have heq_seg : ∀ s : ℝ, s * (net.hatIncidence *ᵥ θHat'') h +
        (1 - s) * (net.hatIncidence *ᵥ θHat') h =
        (net.hatIncidence *ᵥ (s • θHat'' + (1 - s) • θHat')) h := fun s ↦ by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    simp_rw [heq_seg] at hdiff
    rw [← mul_sub, hdiff, checkPEntry_def]; ring
  · simp [hh]

end TrafficNetwork

end MeanValueMatrices

/-! ### 2. Road and Route Permutation Invariance -/

section Permutations

/-- Invariance of `Γ₁ᵀ * M * Γ₂` under renumbering the `N` roads by a permutation `σ`. -/
theorem matrix_submatrix_perm_eq {N m₁ m₂ : ℕ} (Γ₁ : Matrix (Fin N) (Fin m₁) ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Γ₂ : Matrix (Fin N) (Fin m₂) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    (Γ₁.submatrix σ id)ᵀ * M.submatrix σ σ * (Γ₂.submatrix σ id) = Γ₁ᵀ * M * Γ₂ := by
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

/-- Equivariance of `Γ₁ᵀ * M * Γ₂` under renumbering routes by permutations `τ₁, τ₂`. -/
theorem matrix_submatrix_routes_eq {N m₁ m₂ : ℕ} (Γ₁ : Matrix (Fin N) (Fin m₁) ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Γ₂ : Matrix (Fin N) (Fin m₂) ℝ)
    (τ₁ : Equiv.Perm (Fin m₁)) (τ₂ : Equiv.Perm (Fin m₂)) :
    (Γ₁.submatrix id τ₁)ᵀ * M * (Γ₂.submatrix id τ₂) = (Γ₁ᵀ * M * Γ₂).submatrix τ₁ τ₂ := by
  rw [Matrix.transpose_submatrix]; ext i j; simp [Matrix.mul_apply]

end Permutations

/-! ### 3. Equilibrium Monotonicity Inequality and Coupled Counterexample -/

section PropUnique0

private lemma nash_dotProduct_sub_nonpos_aux {m : ℕ} {w' w'' : Fin m → ℝ}
    (hw' : w' ∈ simplex m) (hw'' : w'' ∈ simplex m) {T' T'' : Fin m → ℝ≥0∞} {M' M'' : ℝ≥0∞}
    (hfin' : ∀ i : Fin m, T' i ≠ ⊤) (hfin'' : ∀ i : Fin m, T'' i ≠ ⊤)
    (hle' : ∀ i : Fin m, M' ≤ T' i) (hle'' : ∀ i : Fin m, M'' ≤ T'' i)
    (heq' : ∀ i : Fin m, w' i ≠ 0 → T' i = M') (heq'' : ∀ i : Fin m, w'' i ≠ 0 → T'' i = M'') :
    dotProduct (w'' - w') (fun i ↦ (T'' i).toReal - (T' i).toReal) ≤ 0 := by
  have hterm : ∀ i : Fin m,
      (w'' i - w' i) * ((T'' i).toReal - (T' i).toReal) ≤
        (w'' i - w' i) * (M''.toReal - M'.toReal) := fun i ↦ by
    have hT'le : M'.toReal ≤ (T' i).toReal := ENNReal.toReal_mono (hfin' i) (hle' i)
    have hT''le : M''.toReal ≤ (T'' i).toReal := ENNReal.toReal_mono (hfin'' i) (hle'' i)
    by_cases hwi' : w' i = 0 <;> by_cases hwi'' : w'' i = 0
    · simp [hwi', hwi'']
    · have hT''eq : (T'' i).toReal = M''.toReal := congrArg ENNReal.toReal (heq'' i hwi'')
      rw [hwi', sub_zero, hT''eq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hT'le _) (nonneg_of_mem_simplex hw'' i)
    · have hT'eq : (T' i).toReal = M'.toReal := congrArg ENNReal.toReal (heq' i hwi')
      rw [hwi'', zero_sub, hT'eq]
      nlinarith [nonneg_of_mem_simplex hw' i, hT''le]
    · have hT'eq : (T' i).toReal = M'.toReal := congrArg ENNReal.toReal (heq' i hwi')
      have hT''eq : (T'' i).toReal = M''.toReal := congrArg ENNReal.toReal (heq'' i hwi'')
      rw [hT'eq, hT''eq]
  calc dotProduct (w'' - w') (fun i ↦ (T'' i).toReal - (T' i).toReal)
      = ∑ i : Fin m, (w'' i - w' i) * ((T'' i).toReal - (T' i).toReal) := rfl
    _ ≤ ∑ i : Fin m, (w'' i - w' i) * (M''.toReal - M'.toReal) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin m, w'' i - ∑ i : Fin m, w' i) * (M''.toReal - M'.toReal) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = 0 := by
        rw [sum_eq_one_of_mem_simplex hw'', sum_eq_one_of_mem_simplex hw', sub_self, zero_mul]

namespace TrafficNetwork

variable {J N nHat nCheck : ℕ}

/-- For any two Nash equilibria with finite hat route travel times,
`(\widehat\theta'' - \widehat\theta')^\intercal`
`(\widehat T(\theta'') - \widehat T(\theta')) ≤ 0`. -/
theorem IsNashEquilibrium.dotProduct_hatTravelTime_sub_nonpos
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ' θ'' : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (h' : net.IsNashEquilibrium costs θ') (h'' : net.IsNashEquilibrium costs θ'')
    (hfin : ∀ i : Fin nHat,
      net.hatTravelTime costs θ' i ≠ ⊤ ∧ net.hatTravelTime costs θ'' i ≠ ⊤) :
    dotProduct (θ''.1 - θ'.1)
      (fun i ↦
        (net.hatTravelTime costs θ'' i).toReal - (net.hatTravelTime costs θ' i).toReal) ≤ 0 := by
  exact nash_dotProduct_sub_nonpos_aux h'.1.hat_mem_simplex h''.1.hat_mem_simplex
    (fun i ↦ (hfin i).1) (fun i ↦ (hfin i).2)
    h'.hatMeanTravelTime_le h''.hatMeanTravelTime_le
    (fun _ hi ↦ h'.1.hatTravelTime_eq_hatMeanTravelTime hi)
    (fun _ hi ↦ h''.1.hatTravelTime_eq_hatMeanTravelTime hi)

/-- For any two Nash equilibria with finite check route travel times,
`(\widecheck\theta'' - \widecheck\theta')^\intercal`
`(\widecheck T(\theta'') - \widecheck T(\theta')) ≤ 0`. -/
theorem IsNashEquilibrium.dotProduct_checkTravelTime_sub_nonpos
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ' θ'' : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (h' : net.IsNashEquilibrium costs θ') (h'' : net.IsNashEquilibrium costs θ'')
    (hfin : ∀ i : Fin nCheck,
      net.checkTravelTime costs θ' i ≠ ⊤ ∧ net.checkTravelTime costs θ'' i ≠ ⊤) :
    dotProduct (θ''.2 - θ'.2)
      (fun i ↦
        (net.checkTravelTime costs θ'' i).toReal - (net.checkTravelTime costs θ' i).toReal) ≤
        0 := by
  exact nash_dotProduct_sub_nonpos_aux h'.1.check_mem_simplex h''.1.check_mem_simplex
    (fun i ↦ (hfin i).1) (fun i ↦ (hfin i).2)
    h'.checkMeanTravelTime_le h''.checkMeanTravelTime_le
    (fun _ hi ↦ h'.1.checkTravelTime_eq_checkMeanTravelTime hi)
    (fun _ hi ↦ h''.1.checkTravelTime_eq_checkMeanTravelTime hi)

/-- Under Condition `(C1)`, when hat road costs do not depend on check loads, the hat equilibrium
inner product vanishes (`= 0`). -/
theorem IsNashEquilibrium.dotProduct_hatTravelTime_sub_eq_zero_of_uncoupled
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs)
    (hunc : ∀ h x y₁ y₂, costs.hat h (x, y₁) = costs.hat h (x, y₂))
    {θ' θ'' : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (h' : net.IsNashEquilibrium costs θ') (h'' : net.IsNashEquilibrium costs θ'')
    (hfin : ∀ i : Fin nHat,
      net.hatTravelTime costs θ' i ≠ ⊤ ∧ net.hatTravelTime costs θ'' i ≠ ⊤) :
    dotProduct (θ''.1 - θ'.1)
      (fun i ↦ (net.hatTravelTime costs θ'' i).toReal - (net.hatTravelTime costs θ' i).toReal) =
      0 := by
  have hle := h'.dotProduct_hatTravelTime_sub_nonpos h'' hfin
  have hT'eq : ∀ i, net.hatTravelTime costs (θ'.1, θ''.2) i = net.hatTravelTime costs θ' i := by
    intro i; simp only [hatTravelTime_apply]; exact Finset.sum_congr rfl fun h _ ↦ by rw [hunc]
  have hfin_mid : ∀ i : Fin nHat,
      net.hatTravelTime costs (θ''.1, θ''.2) i ≠ ⊤ ∧
        net.hatTravelTime costs (θ'.1, θ''.2) i ≠ ⊤ := fun i ↦
    ⟨(hfin i).2, by rw [hT'eq i]; exact (hfin i).1⟩
  have hdiff := net.hatTravelTime_sub_hat_eq hC1 h'.1.hat_mem_simplex h''.1.hat_mem_simplex
    h''.1.check_mem_simplex hfin_mid
  have hge : 0 ≤ dotProduct (θ''.1 - θ'.1)
      (fun i ↦ (net.hatTravelTime costs θ'' i).toReal - (net.hatTravelTime costs θ' i).toReal) := by
    have hfun : (fun i ↦ (net.hatTravelTime costs θ'' i).toReal -
        (net.hatTravelTime costs θ' i).toReal) =
        fun i ↦ (net.hatTravelTime costs (θ''.1, θ''.2) i).toReal -
          (net.hatTravelTime costs (θ'.1, θ''.2) i).toReal := by
      ext i; rw [hT'eq i]
    rw [hfun, hdiff, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      hatQMatrix_def]
    have hquad : dotProduct
        ((net.hatIncidence *ᵥ (θ''.1 - θ'.1)) ᵥ*
          Matrix.diagonal (fun h ↦ net.hatQEntry costs h θ'.1 θ''.1 θ''.2))
        (net.hatIncidence *ᵥ (θ''.1 - θ'.1)) =
        ∑ h : Fin N, net.hatQEntry costs h θ'.1 θ''.1 θ''.2 *
          ((net.hatIncidence *ᵥ (θ''.1 - θ'.1)) h) ^ 2 := by
      rw [dotProduct]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.vecMul_diagonal]; ring
    rw [hquad]
    refine Finset.sum_nonneg fun h _ ↦ ?_
    by_cases hused : ∃ i : Fin nHat, h ∈ (net.hatRoutes i).roads
    · obtain ⟨i, hi⟩ := hused
      exact mul_nonneg (net.hatQEntry_nonneg hC1 h h'.1.hat_mem_simplex h''.1.hat_mem_simplex
        h''.1.check_mem_simplex
        ((net.hatTravelTime_ne_top_iff costs (θ'.1, θ''.2) i).mp (hfin_mid i).2 h hi)
        ((net.hatTravelTime_ne_top_iff costs (θ''.1, θ''.2) i).mp (hfin_mid i).1 h hi))
        (sq_nonneg _)
    · push Not at hused
      have h0 : (net.hatIncidence *ᵥ (θ''.1 - θ'.1)) h = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hused i]
      rw [h0]; simp
  exact le_antisymm hle hge

/-- Under Condition `(C1)`, when check road costs do not depend on hat loads, the check equilibrium
inner product vanishes (`= 0`). -/
theorem IsNashEquilibrium.dotProduct_checkTravelTime_sub_eq_zero_of_uncoupled
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    (hC1 : IsC1RoadCostPair costs)
    (hunc : ∀ h x₁ x₂ y, costs.check h (x₁, y) = costs.check h (x₂, y))
    {θ' θ'' : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (h' : net.IsNashEquilibrium costs θ') (h'' : net.IsNashEquilibrium costs θ'')
    (hfin : ∀ i : Fin nCheck,
      net.checkTravelTime costs θ' i ≠ ⊤ ∧ net.checkTravelTime costs θ'' i ≠ ⊤) :
    dotProduct (θ''.2 - θ'.2)
      (fun i ↦
        (net.checkTravelTime costs θ'' i).toReal - (net.checkTravelTime costs θ' i).toReal) =
      0 := by
  have hle := h'.dotProduct_checkTravelTime_sub_nonpos h'' hfin
  have hT'eq :
      ∀ i, net.checkTravelTime costs (θ''.1, θ'.2) i = net.checkTravelTime costs θ' i := by
    intro i; simp only [checkTravelTime_apply]; exact Finset.sum_congr rfl fun h _ ↦ by rw [hunc]
  have hfin_mid : ∀ i : Fin nCheck,
      net.checkTravelTime costs (θ''.1, θ''.2) i ≠ ⊤ ∧
        net.checkTravelTime costs (θ''.1, θ'.2) i ≠ ⊤ := fun i ↦
    ⟨(hfin i).2, by rw [hT'eq i]; exact (hfin i).1⟩
  have hdiff := net.checkTravelTime_sub_check_eq hC1 h''.1.hat_mem_simplex
    h'.1.check_mem_simplex h''.1.check_mem_simplex hfin_mid
  have hge : 0 ≤ dotProduct (θ''.2 - θ'.2)
      (fun i ↦
        (net.checkTravelTime costs θ'' i).toReal - (net.checkTravelTime costs θ' i).toReal) := by
    have hfun : (fun i ↦ (net.checkTravelTime costs θ'' i).toReal -
        (net.checkTravelTime costs θ' i).toReal) =
        fun i ↦ (net.checkTravelTime costs (θ''.1, θ''.2) i).toReal -
          (net.checkTravelTime costs (θ''.1, θ'.2) i).toReal := by
      ext i; rw [hT'eq i]
    rw [hfun, hdiff, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      checkQMatrix_def]
    have hquad : dotProduct
        ((net.checkIncidence *ᵥ (θ''.2 - θ'.2)) ᵥ*
          Matrix.diagonal (fun h ↦ net.checkQEntry costs h θ''.1 θ'.2 θ''.2))
        (net.checkIncidence *ᵥ (θ''.2 - θ'.2)) =
        ∑ h : Fin N, net.checkQEntry costs h θ''.1 θ'.2 θ''.2 *
          ((net.checkIncidence *ᵥ (θ''.2 - θ'.2)) h) ^ 2 := by
      rw [dotProduct]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.vecMul_diagonal]; ring
    rw [hquad]
    refine Finset.sum_nonneg fun h _ ↦ ?_
    by_cases hused : ∃ i : Fin nCheck, h ∈ (net.checkRoutes i).roads
    · obtain ⟨i, hi⟩ := hused
      exact mul_nonneg (net.checkQEntry_nonneg hC1 h h''.1.hat_mem_simplex h'.1.check_mem_simplex
        h''.1.check_mem_simplex
        ((net.checkTravelTime_ne_top_iff costs (θ''.1, θ'.2) i).mp (hfin_mid i).2 h hi)
        ((net.checkTravelTime_ne_top_iff costs (θ''.1, θ''.2) i).mp (hfin_mid i).1 h hi))
        (sq_nonneg _)
    · push Not at hused
      have h0 : (net.checkIncidence *ᵥ (θ''.2 - θ'.2)) h = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hused i]
      rw [h0]; simp
  exact le_antisymm hle hge

end TrafficNetwork

private lemma isC1C2_linear_roadCost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let τ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (1 + a * p.1 + b * p.2)
    IsC1RoadCost τ ∧ IsC2RoadCost τ := by
  intro τ
  let L : (ℝ × ℝ) → ℝ := fun p ↦ 1 + a * p.1 + b * p.2
  have hLpos : ∀ p ∈ unitSquare, 0 ≤ L p := fun p hp ↦ by
    dsimp only [L]; nlinarith [hp.1.1, hp.2.1, ha, hb]
  have hC : IsRoadCost τ :=
    ⟨(ENNReal.continuous_ofReal.comp (by fun_prop : Continuous L)).continuousOn,
      ⟨fun x _ y₁ _ y₂ _ hle ↦ ENNReal.ofReal_le_ofReal (by dsimp; nlinarith),
       fun x₁ _ x₂ _ y _ hle ↦ ENNReal.ofReal_le_ofReal (by dsimp; nlinarith)⟩⟩
  refine ⟨⟨hC, fun p hp _ ↦ ?_⟩, ⟨hC, fun p hp q hq u v hu hv huv ↦ ?_⟩⟩
  · have hcd : ContDiffAt ℝ 1 L p :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).add
        (contDiffAt_const.mul contDiffAt_snd)
    exact hcd.contDiffWithinAt.congr (fun q hq ↦ ENNReal.toReal_ofReal (hLpos q hq))
      (ENNReal.toReal_ofReal (hLpos p hp))
  · have hconv : L (u • p + v • q) ≤ u * L p + v * L q := by
      dsimp only [L]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      nlinarith [show u * 1 + v * 1 = 1 from by linarith]
    calc τ (u • p + v • q)
        ≤ ENNReal.ofReal (u * L p + v * L q) := ENNReal.ofReal_le_ofReal hconv
      _ = ENNReal.ofReal u * τ p + ENNReal.ofReal v * τ q := by
          rw [ENNReal.ofReal_add (mul_nonneg hu (hLpos p hp)) (mul_nonneg hv (hLpos q hq)),
            ENNReal.ofReal_mul hu, ENNReal.ofReal_mul hv]

/-- Coupled two-road network with finite linear `(C1)`/`(C2)` costs satisfying Condition `(IR)` that
admits two Nash equilibria `θ', θ''` with strictly negative inner product
`(\widehat\theta'' - \widehat\theta')^\intercal`
`(\widehat T(\theta'') - \widehat T(\theta')) = -6`. -/
theorem exists_counterexample_prop_unique0 :
    ∃ (net : TrafficNetwork 2 2 2 2) (costs : RoadCostPair 2)
      (θ' θ'' : (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      net.ConditionIR ∧ IsC1RoadCostPair costs ∧ IsC2RoadCostPair costs ∧
        net.IsNashEquilibrium costs θ' ∧ net.IsNashEquilibrium costs θ'' ∧
        (∀ i : Fin 2, net.hatTravelTime costs θ' i ≠ ⊤ ∧ net.hatTravelTime costs θ'' i ≠ ⊤) ∧
        dotProduct (θ''.1 - θ'.1)
          (fun i ↦ (net.hatTravelTime costs θ'' i).toReal -
            (net.hatTravelTime costs θ' i).toReal) = -6 := by
  let routes : Fin 2 → RoadRoute (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (1 : Fin 2)) :=
    ![⟨[0], by simp, List.isChain_singleton 0, by simp⟩,
      ⟨[1], by simp, List.isChain_singleton 1, by simp⟩]
  let net : TrafficNetwork 2 2 2 2 :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, 0, 1, 0, 1, by decide, by decide, routes, routes,
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl,
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  let costs : RoadCostPair 2 :=
    { hat := fun _ p ↦ ENNReal.ofReal (1 + p.1 + 4 * p.2)
      check := fun _ p ↦ ENNReal.ofReal (1 + 4 * p.1 + p.2) }
  let θ' : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![0, 1])
  let θ'' : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, 1], ![1, 0])
  have h1 := isC1C2_linear_roadCost (a := 1) (b := 4) (by norm_num) (by norm_num)
  have h2 := isC1C2_linear_roadCost (a := 4) (b := 1) (by norm_num) (by norm_num)
  have hIR_side : ∀ i : Fin 2, ∃ h : Fin 2,
      h ∈ (routes i).roads ∧ ∀ j : Fin 2, h ∈ (routes j).roads → j = i := by
    intro i
    fin_cases i
    · refine ⟨0, by simp [routes], fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exfalso; revert hj; decide
    · refine ⟨1, by simp [routes], fun j hj ↦ ?_⟩
      fin_cases j
      · exfalso; revert hj; decide
      · rfl
  refine ⟨net, costs, θ', θ'', ⟨hIR_side, hIR_side⟩,
    fun _ ↦ ⟨by simpa [costs] using h1.1, by simpa [costs] using h2.1⟩,
    fun _ ↦ ⟨by simpa [costs] using h1.2, by simpa [costs] using h2.2⟩, ?_, ?_, ?_, ?_⟩
  · refine (net.isNashEquilibrium_iff_forall_le costs θ').mpr ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · refine mem_simplex_iff.mpr ⟨fun i ↦ ?_, by simp [θ']⟩
      fin_cases i <;> simp [θ']
    · refine mem_simplex_iff.mpr ⟨fun i ↦ ?_, by simp [θ']⟩
      fin_cases i <;> simp [θ']
    · intro i; fin_cases i
      · simp [net, routes, costs, θ', Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      · simp [net, routes, costs, θ', Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
    · intro i; fin_cases i
      · simp [net, routes, costs, θ', Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
      · simp [net, routes, costs, θ', Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  · refine (net.isNashEquilibrium_iff_forall_le costs θ'').mpr ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · refine mem_simplex_iff.mpr ⟨fun i ↦ ?_, by simp [θ'']⟩
      fin_cases i <;> simp [θ'']
    · refine mem_simplex_iff.mpr ⟨fun i ↦ ?_, by simp [θ'']⟩
      fin_cases i <;> simp [θ'']
    · intro i; fin_cases i
      · simp [net, routes, costs, θ'', Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
      · simp [net, routes, costs, θ'', Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    · intro i; fin_cases i
      · simp [net, routes, costs, θ'', Fin.sum_univ_two, Matrix.mulVec, dotProduct]
      · simp [net, routes, costs, θ'', Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
  · intro i; fin_cases i <;>
      simp [net, routes, costs, θ', θ'', Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  · simp [net, routes, costs, θ', θ'', Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num

end PropUnique0

end Papers.arxiv_2411_12416
