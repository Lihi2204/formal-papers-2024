module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17084.LowerBounds
public import Papers.arxiv_2411_17084.PairChainMarkov

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Subgeometric Upper Bounds for Adaptive MCMC

This module formalizes the fixed-parameter Douc–Fort–Moulines–Soulier subgeometric coupling
bound (`probTVDist_kernelAt_pow_le_of_drift`, `probTVDist_kernelAt_pow_invariant_le`), the
main quantitative subgeometric convergence rate upper bound for adaptive MCMC
(`theorem_adapt_ub_uniform`, `theorem_adapt_ub_of_witness`, `theorem_adapt_ub`), and the
combined two-sided total-variation and bounded-Wasserstein sandwich bounds
(`probTVDist_sandwich_of_adapt_ub`, `boundedWassersteinDist_sandwich_of_adapt_ub`) in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2411_17084.probTVDist_kernelAt_pow_le_of_drift`,
  `Papers.arxiv_2411_17084.probTVDist_kernelAt_pow_invariant_le`: fixed-parameter coupling and
  stationary TV upper bounds under simultaneous subgeometric drift and local contraction.
* `Papers.arxiv_2411_17084.theorem_adapt_ub_uniform`,
  `Papers.arxiv_2411_17084.theorem_adapt_ub_of_witness`,
  `Papers.arxiv_2411_17084.theorem_adapt_ub`: quantitative subgeometric upper bound for adaptive
  MCMC (Theorem 8).
* `Papers.arxiv_2411_17084.probTVDist_sandwich_of_adapt_ub`,
  `Papers.arxiv_2411_17084.boundedWassersteinDist_sandwich_of_adapt_ub`: combined two-sided
  total-variation and bounded-Wasserstein convergence rate bounds.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 4
  (`\label{theorem:adapt_ub}`, lines 551–573 and 706–818).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2411_17084

/-! ### Fixed-Parameter Coupling Bound and Quantitative Adaptive Upper Bound -/

section FixedParamCoupling

private lemma monotoneOn_dfmsShift {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioi 0) ψ)
    (hpos : ∀ v > 0, 0 < ψ v) (s : ℝ) :
    MonotoneOn (dfmsShift ψ s) (Ici 1) := by
  intro w₁ hw₁ w₂ hw₂ h₁₂
  have hH_mono := (lemma_H_one_properties hconc hpos).2.1.monotoneOn
  exact monotone_subgeomRateInv one_pos hconc hpos (add_le_add (hH_mono hw₁ hw₂ h₁₂) le_rfl)

private lemma one_le_dfmsShift {ψ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioi 0) ψ)
    (hpos : ∀ v > 0, 0 < ψ v) {s w : ℝ} (hs : 0 ≤ s) (hw : 1 ≤ w) :
    1 ≤ dfmsShift ψ s w := by
  calc (1 : ℝ) = dfmsShift ψ 0 1 := (dfmsShift_zero hconc hpos le_rfl).symm
    _ ≤ dfmsShift ψ s 1 := by
        rw [dfmsShift_def, dfmsShift_def, subgeomRateIntegral_self]
        exact monotone_subgeomRateInv one_pos hconc hpos (by linarith)
    _ ≤ dfmsShift ψ s w := monotoneOn_dfmsShift hconc hpos s le_rfl hw hw

private lemma dfms_pair_step_ennreal {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Kernel (Y × X) X} {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    {γ : Y} {κ : Kernel (X × X) (X × X)} [IsMarkovKernel κ]
    (hκ : ∀ p : X × X, TauCeti.IsCoupling (κ p) (P (γ, p.1)) (P (γ, p.2)))
    {R : ℝ} (hR : R = genInv φ (2 * K / (1 - δ))) (s : ℕ) (u : X × X)
    (hs_out : s = 0 ∨ V u.1 + V u.2 > R) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let W : X × X → ℝ := fun p ↦ V p.1 + V p.2
    ∫⁻ q, ENNReal.ofReal (dfmsShift ψ (s + 1) (W q)) ∂κ u ≤
      ENNReal.ofReal (dfmsShift ψ s (W u) + (if s = 0 then 2 * K * (r 1 / r 0) else 0)) := by
  intro ψ r W
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1
  have hposψ : ∀ v > 0, 0 < ψ v :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2
  have hr0_pos : 0 < r 0 := subgeomRateDeriv_pos hconcψ hposψ 0
  have hWu_ge : 1 ≤ W u := by linarith [hdrift.one_le_V u.1, hdrift.one_le_V u.2]
  have hW_int : ∀ p : X × X, Integrable W (κ p) := fun p ↦ by
    have hm1 : (κ p).map Prod.fst = P (γ, p.1) := (hκ p).1
    have hi1 : Integrable (fun q : X × X ↦ V q.1) (κ p) := by
      have h1 := (hdrift.drift γ p.1).1; rw [← hm1] at h1
      exact (integrable_map_measure hdrift.measurable_V.aestronglyMeasurable
        measurable_fst.aemeasurable).mp h1
    have hm2 : (κ p).map Prod.snd = P (γ, p.2) := (hκ p).2
    have hi2 : Integrable (fun q : X × X ↦ V q.2) (κ p) := by
      have h2 := (hdrift.drift γ p.2).1; rw [← hm2] at h2
      exact (integrable_map_measure hdrift.measurable_V.aestronglyMeasurable
        measurable_snd.aemeasurable).mp h2
    exact hi1.add hi2
  have hW_drift_all : ∀ (_ : Unit) (p : X × X),
      Integrable W (κ p) ∧ ∫ q, W q ∂κ p - W p ≤ -φ (W p) + 2 * K := fun _ p ↦ by
    refine ⟨hW_int p, ?_⟩
    have hm1 : (κ p).map Prod.fst = P (γ, p.1) := (hκ p).1
    have hm2 : (κ p).map Prod.snd = P (γ, p.2) := (hκ p).2
    have h1i : Integrable (fun q : X × X ↦ V q.1) (κ p) := by
      have ha := (hdrift.drift γ p.1).1; rw [← hm1] at ha
      exact (integrable_map_measure hdrift.measurable_V.aestronglyMeasurable
        measurable_fst.aemeasurable).mp ha
    have h2i : Integrable (fun q : X × X ↦ V q.2) (κ p) := by
      have ha := (hdrift.drift γ p.2).1; rw [← hm2] at ha
      exact (integrable_map_measure hdrift.measurable_V.aestronglyMeasurable
        measurable_snd.aemeasurable).mp ha
    have h1 : ∫ q : X × X, V q.1 ∂κ p = ∫ y, V y ∂P (γ, p.1) := by
      rw [← hm1, integral_map measurable_fst.aemeasurable
        hdrift.measurable_V.aestronglyMeasurable]
    have h2 : ∫ q : X × X, V q.2 ∂κ p = ∫ y, V y ∂P (γ, p.2) := by
      rw [← hm2, integral_map measurable_snd.aemeasurable
        hdrift.measurable_V.aestronglyMeasurable]
    rw [show (∫ q, W q ∂κ p) = (∫ q, V q.1 ∂κ p) + ∫ q, V q.2 ∂κ p from integral_add h1i h2i,
      h1, h2]
    have hsub := subadditive_of_concaveOn_nonneg hdrift.concaveOn_Ici hdrift.phi_zero_nonneg
      (le_trans zero_le_one (hdrift.one_le_V p.1)) (le_trans zero_le_one (hdrift.one_le_V p.2))
    linarith [(hdrift.drift γ p.1).2, (hdrift.drift γ p.2).2]
  let S : Set (X × X) := {p | W p ≤ R}
  have hsimult := lemma_simult_subgeo_drift_family (fun _ : Unit ↦ κ)
    (fun p ↦ by linarith [hdrift.one_le_V p.1, hdrift.one_le_V p.2])
    hdrift.strictMonoOn (fun v hv ↦ hdrift.phi_nonneg hv) hdrift.tendsto_phi_atTop
    (mul_nonneg (by norm_num) hdrift.K_nonneg) hδ hW_drift_all u ()
  have hS_eq : {x' : X × X | W x' ≤ genInv φ (2 * K / (1 - δ))} = S := by simp [S, hR]
  rw [hS_eq] at hsimult
  let Hu : ℝ := subgeomRateIntegral 1 ψ (W u)
  have hHu_nonneg : 0 ≤ Hu := by
    rw [← subgeomRateIntegral_self 1 ψ]
    exact (lemma_H_one_properties hconcψ hposψ).2.1.monotoneOn le_rfl hWu_ge hWu_ge
  let c : ℝ := subgeomRateDeriv ψ (Hu + s + 1) / ψ (W u)
  have hc_pos : 0 < c := div_pos (subgeomRateDeriv_pos hconcψ hposψ _) (hposψ _ (by linarith))
  have hc_le : c ≤ r (s + 1) / r 0 := by
    have hψu_eq : ψ (W u) = r Hu := by
      simp [r, subgeomRateDeriv_def, Hu,
        subgeomRateInv_subgeomRateIntegral one_pos hconcψ hposψ hWu_ge]
    have hadd := subgeomRateDeriv_add_le hconcψ hposψ hHu_nonneg (by positivity : 0 ≤ (s : ℝ) + 1)
    change subgeomRateDeriv ψ (Hu + s + 1) / ψ (W u) ≤ r (s + 1) / r 0
    rw [hψu_eq, div_le_div_iff₀ (subgeomRateDeriv_pos hconcψ hposψ Hu) hr0_pos]
    calc subgeomRateDeriv ψ (Hu + s + 1) * r 0
        = subgeomRateDeriv ψ (Hu + ((s : ℝ) + 1)) * r 0 := by rw [add_assoc Hu (s : ℝ) 1]
      _ ≤ (subgeomRateDeriv ψ Hu * subgeomRateDeriv ψ ((s : ℝ) + 1) / r 0) * r 0 :=
          mul_le_mul_of_nonneg_right hadd hr0_pos.le
      _ = r ((s : ℝ) + 1) * r Hu := by rw [div_mul_cancel₀ _ hr0_pos.ne']; ring
  have htan : ∀ q : X × X,
      dfmsShift ψ ((s : ℝ) + 1) (W q) ≤
        dfmsShift ψ ((s : ℝ) + 1) (W u) + c * (W q - W u) := fun q ↦
    dfmsShift_add_one_le_tangent hconcψ hposψ (Nat.cast_nonneg s) hWu_ge
      (by linarith [hdrift.one_le_V q.1, hdrift.one_le_V q.2])
  have hW_meas : Measurable W :=
    (hdrift.measurable_V.comp measurable_fst).add (hdrift.measurable_V.comp measurable_snd)
  have hshift_meas : Measurable (fun q : X × X ↦ dfmsShift ψ ((s : ℝ) + 1) (W q)) := by
    have hmono : Monotone (fun x : ℝ ↦ dfmsShift ψ ((s : ℝ) + 1) (max 1 x)) := fun a b hab ↦
      monotoneOn_dfmsShift hconcψ hposψ ((s : ℝ) + 1) (le_max_left 1 a) (le_max_left 1 b)
        (max_le_max le_rfl hab)
    have heq : (fun q : X × X ↦ dfmsShift ψ ((s : ℝ) + 1) (W q)) =
        (fun x : ℝ ↦ dfmsShift ψ ((s : ℝ) + 1) (max 1 x)) ∘ W := by
      ext q; congr 1
      exact (max_eq_right (by linarith [hdrift.one_le_V q.1, hdrift.one_le_V q.2])).symm
    rw [heq]; exact hmono.measurable.comp hW_meas
  have htan_int : Integrable (fun q : X × X ↦ dfmsShift ψ ((s : ℝ) + 1) (W u) + c * (W q - W u))
      (κ u) :=
    (integrable_const _).add (((hW_int u).sub (integrable_const _)).const_mul c)
  have hshift_int : Integrable (fun q : X × X ↦ dfmsShift ψ ((s : ℝ) + 1) (W q)) (κ u) := by
    refine htan_int.mono hshift_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have h1 : 0 ≤ dfmsShift ψ ((s : ℝ) + 1) (W q) :=
      zero_le_one.trans (one_le_dfmsShift hconcψ hposψ (by positivity)
        (by linarith [hdrift.one_le_V q.1, hdrift.one_le_V q.2]))
    rw [Real.norm_of_nonneg h1]
    exact (htan q).trans (le_abs_self _)
  have hstep_le : dfmsShift ψ ((s : ℝ) + 1) (W u) + c * (∫ q, W q ∂κ u - W u) ≤
      dfmsShift ψ s (W u) + (if s = 0 then 2 * K * (r 1 / r 0) else 0) := by
    have hback := dfmsShift_add_one_sub_le hconcψ hposψ (Nat.cast_nonneg s) hWu_ge
    have hc_prod : c * (-ψ (W u)) = -subgeomRateDeriv ψ (Hu + s + 1) := by
      change (subgeomRateDeriv ψ (Hu + s + 1) / ψ (W u)) * (-ψ (W u)) = _
      rw [mul_neg, div_mul_cancel₀ _ (hposψ _ (by linarith)).ne']
    have hc_mul := mul_le_mul_of_nonneg_left hsimult hc_pos.le
    have hsimult' : c * (∫ q, W q ∂κ u - W u) ≤ c * (-ψ (W u) + 2 * K * S.indicator 1 u) := by
      simpa [ψ, neg_mul] using hc_mul
    rw [mul_add, hc_prod] at hsimult'
    have hind_bound : c * (2 * K * S.indicator 1 u) ≤
        if s = 0 then 2 * K * (r 1 / r 0) else 0 := by
      rcases hs_out with rfl | hout
      · simp only [↓reduceIte]
        by_cases huS : u ∈ S
        · rw [indicator_of_mem huS, Pi.one_apply, mul_one]
          have h1 : c * (2 * K) ≤ (r 1 / r 0) * (2 * K) :=
            mul_le_mul_of_nonneg_right (by simpa using hc_le) (by linarith [hdrift.K_nonneg])
          linarith
        · rw [indicator_of_notMem huS, mul_zero, mul_zero]
          exact mul_nonneg (by linarith [hdrift.K_nonneg])
            (div_nonneg (subgeomRateDeriv_pos hconcψ hposψ 1).le hr0_pos.le)
      · have hnot : u ∉ S := not_le.mpr hout
        rw [indicator_of_notMem hnot, mul_zero, mul_zero]
        split_ifs
        · exact mul_nonneg (by linarith [hdrift.K_nonneg])
            (div_nonneg (subgeomRateDeriv_pos hconcψ hposψ 1).le hr0_pos.le)
        · exact le_rfl
    linarith
  have hint_le : ∫ q, dfmsShift ψ ((s : ℝ) + 1) (W q) ∂κ u ≤
      dfmsShift ψ s (W u) + (if s = 0 then 2 * K * (r 1 / r 0) else 0) := by
    refine (integral_mono hshift_int htan_int htan).trans ?_
    have hW_sub : Integrable (fun q ↦ W q - W u) (κ u) := (hW_int u).sub (integrable_const _)
    rw [integral_add (integrable_const _) (hW_sub.const_mul c),
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul, integral_sub (hW_int u) (integrable_const _), integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    exact hstep_le
  rw [← ofReal_integral_eq_lintegral_ofReal hshift_int (ae_of_all _ fun q ↦
    zero_le_one.trans (one_le_dfmsShift hconcψ hposψ (by positivity)
      (by linarith [hdrift.one_le_V q.1, hdrift.one_le_V q.2])))]
  exact ENNReal.ofReal_le_ofReal hint_le

private lemma pairSubgeomSetup {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Kernel (Y × X) X} {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) {δ : ℝ} (hδ : δ ∈ Ioo 0 1) (R : ℝ) :
    ConcaveOn ℝ (Ioi 0) (fun v ↦ δ * φ v) ∧ (∀ v > 0, 0 < δ * φ v) ∧
      MeasurableSet {p : X × X | V p.1 + V p.2 ≤ R} :=
  ⟨(concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1,
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2,
    ((hdrift.measurable_V.comp measurable_fst).add
      (hdrift.measurable_V.comp measurable_snd)) measurableSet_Iic⟩

private lemma lintegral_truncHit_le {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Kernel (Y × X) X} {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    {γ : Y} {κ : Kernel (X × X) (X × X)} [IsMarkovKernel κ]
    (hκ : ∀ p : X × X, TauCeti.IsCoupling (κ p) (P (γ, p.1)) (P (γ, p.2)))
    {R : ℝ} (hR : R = genInv φ (2 * K / (1 - δ))) (z : X × X) {N : ℕ} (hN : 1 ≤ N) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let W : X × X → ℝ := fun p ↦ V p.1 + V p.2
    let S : Set (X × X) := {p | W p ≤ R}
    ∫⁻ ω, ENNReal.ofReal (subgeomRateInv 1 ψ (truncHit 1 S ω N)) ∂homogTraj κ z ≤
      ENNReal.ofReal (W z + 2 * K * (r 1 / r 0)) := by
  intro ψ r W S
  obtain ⟨hconcψ, hposψ, hS_meas⟩ := pairSubgeomSetup hdrift hδ R
  have hW_meas : Measurable W :=
    (hdrift.measurable_V.comp measurable_fst).add (hdrift.measurable_V.comp measurable_snd)
  have hshift_meas : ∀ k : ℕ, Measurable (fun q : X × X ↦ ENNReal.ofReal (dfmsShift ψ k (W q))) :=
    fun k ↦ by
      have hmono : Monotone (fun x : ℝ ↦ dfmsShift ψ k (max 1 x)) := fun a b hab ↦
        monotoneOn_dfmsShift hconcψ hposψ k (le_max_left 1 a) (le_max_left 1 b)
          (max_le_max le_rfl hab)
      have heq : (fun q : X × X ↦ dfmsShift ψ k (W q)) =
          (fun x : ℝ ↦ dfmsShift ψ k (max 1 x)) ∘ W := by
        ext q; congr 1
        exact (max_eq_right (by linarith [hdrift.one_le_V q.1, hdrift.one_le_V q.2])).symm
      exact ENNReal.continuous_ofReal.measurable.comp (heq ▸ hmono.measurable.comp hW_meas)
  let Z : ℕ → (ℕ → X × X) → ℝ≥0∞ := fun n ω ↦
    let k := min n (truncHit 1 S ω N)
    ENNReal.ofReal (dfmsShift ψ k (W (ω k)))
  have hZ_step : ∀ n : ℕ, 1 ≤ n → n < N →
      ∫⁻ ω, Z (n + 1) ω ∂homogTraj κ z ≤ ∫⁻ ω, Z n ω ∂homogTraj κ z := by
    intro n hn1 hnN
    let τN : (ℕ → X × X) → ℕ := fun ω ↦ truncHit 1 S ω N
    have hm_le : MeasurableSet {ω : ℕ → X × X | τN ω ≤ n} :=
      (measurable_truncHit 1 N hS_meas) measurableSet_Iic
    have hcompl : {ω : ℕ → X × X | τN ω ≤ n}ᶜ = {ω | n < τN ω} := by ext ω; simp
    have hsplit : ∀ m : ℕ,
        ∫⁻ ω, Z m ω ∂homogTraj κ z =
          (∫⁻ ω, {ω | τN ω ≤ n}.indicator (Z m) ω ∂homogTraj κ z) +
          (∫⁻ ω, {ω | n < τN ω}.indicator (Z m) ω ∂homogTraj κ z) := fun m ↦ by
      rw [← lintegral_add_compl (Z m) hm_le, ← lintegral_indicator hm_le,
        ← lintegral_indicator hm_le.compl, hcompl]
    rw [hsplit (n + 1), hsplit n]
    have hle_eq : (∫⁻ ω, {ω | τN ω ≤ n}.indicator (Z (n + 1)) ω ∂homogTraj κ z) =
        ∫⁻ ω, {ω | τN ω ≤ n}.indicator (Z n) ω ∂homogTraj κ z :=
      lintegral_congr fun ω ↦ by
        by_cases hω : τN ω ≤ n
        · have hm1 : min (n + 1) (τN ω) = τN ω := min_eq_right (hω.trans (Nat.le_succ n))
          have hm2 : min n (τN ω) = τN ω := min_eq_right hω
          rw [indicator_of_mem hω, indicator_of_mem hω]; dsimp only [Z]; rw [hm1, hm2]
        · simp [hω]
    rw [hle_eq]
    refine add_le_add le_rfl ?_
    have hgt_eq : {ω : ℕ → X × X | n < τN ω} = ⋂ j ∈ Finset.Icc 1 n, {ω | ω j ∉ S} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_Icc]
      refine ⟨fun h j hj ↦ notMem_of_lt_truncHit hj.1 (hj.2.trans_lt h), fun h ↦ ?_⟩
      by_contra! hle
      have hne : min (nextHit 1 S ω) (N : ℕ∞) ≠ ⊤ :=
        (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top N)).ne
      have hltN : min (nextHit 1 S ω) (N : ℕ∞) < (N : ℕ∞) := by
        rw [← ENat.natCast_toNat hne]; exact Nat.cast_lt.mpr (hle.trans_lt hnN)
      have hnext_lt : nextHit 1 S ω < (N : ℕ∞) := by
        by_contra! hge; rw [min_eq_right hge] at hltN; exact lt_irrefl _ hltN
      have hnext_eq : nextHit 1 S ω = (τN ω : ℕ∞) := by
        dsimp only [τN]; rw [truncHit_def, ENat.natCast_toNat hne, min_eq_left hnext_lt.le]
      exact h (τN ω) ⟨(nextHit_eq_nat_iff.mp hnext_eq).1, hle⟩ (nextHit_eq_nat_iff.mp hnext_eq).2.1
    have hgt_meas : MeasurableSet {ω : ℕ → X × X | n < τN ω} := by
      rw [← hcompl]; exact hm_le.compl
    have hgt_dep : ∀ ω ω' : ℕ → X × X, frestrictLe n ω = frestrictLe n ω' →
        (n < τN ω ↔ n < τN ω') := fun ω ω' h ↦ by
      have heq : ∀ j ∈ Finset.Icc 1 n, ω j = ω' j := fun j hj ↦ by
        have := congrFun h ⟨j, Finset.mem_Iic.2 (Finset.mem_Icc.1 hj).2⟩
        simpa [frestrictLe_apply] using this
      change ω ∈ {ω | n < τN ω} ↔ ω' ∈ {ω | n < τN ω}
      simp only [hgt_eq, mem_iInter, Finset.mem_Icc]
      exact forall₂_congr fun j hj ↦ by simp [heq j (Finset.mem_Icc.2 hj)]
    have hlhs_gt : (∫⁻ ω, {ω | n < τN ω}.indicator (Z (n + 1)) ω ∂homogTraj κ z) =
        ∫⁻ ω, {ω | n < τN ω}.indicator
          (fun ω ↦ ENNReal.ofReal (dfmsShift ψ (n + 1 : ℕ) (W (ω (n + 1))))) ω ∂homogTraj κ z :=
      lintegral_congr fun ω ↦ by
        by_cases hω : n < τN ω
        · rw [indicator_of_mem hω, indicator_of_mem hω]
          dsimp only [Z]; rw [min_eq_left (Nat.succ_le_of_lt hω)]
        · simp [hω]
    have hrhs_gt : (∫⁻ ω, {ω | n < τN ω}.indicator (Z n) ω ∂homogTraj κ z) =
        ∫⁻ ω, {ω | n < τN ω}.indicator
          (fun ω ↦ ENNReal.ofReal (dfmsShift ψ n (W (ω n)))) ω ∂homogTraj κ z :=
      lintegral_congr fun ω ↦ by
        by_cases hω : n < τN ω
        · rw [indicator_of_mem hω, indicator_of_mem hω]
          dsimp only [Z]; rw [min_eq_left hω.le]
        · simp [hω]
    rw [hlhs_gt, hrhs_gt,
      lintegral_indicator_frestrictLe_succ_homogTraj κ z n hgt_meas hgt_dep (hshift_meas (n + 1))]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : n < τN ω
    · rw [indicator_of_mem hω, indicator_of_mem hω]
      have hstep := dfms_pair_step_ennreal hdrift hδ hκ hR n (ω n)
        (Or.inr (not_le.mp (notMem_of_lt_truncHit hn1 hω)))
      dsimp only at hstep
      simp only [show n ≠ 0 from by omega, ↓reduceIte, add_zero] at hstep
      simpa only [Nat.cast_add, Nat.cast_one] using hstep
    · simp [hω]
  have hZN_le_Z1 : ∫⁻ ω, Z N ω ∂homogTraj κ z ≤ ∫⁻ ω, Z 1 ω ∂homogTraj κ z := by
    have hdec : ∀ k : ℕ, 1 + k ≤ N →
        ∫⁻ ω, Z (1 + k) ω ∂homogTraj κ z ≤ ∫⁻ ω, Z 1 ω ∂homogTraj κ z := fun k ↦ by
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro hk; exact (hZ_step (1 + k) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_cancel' hN] using hdec (N - 1) (by omega)
  have hZ1_le : ∫⁻ ω, Z 1 ω ∂homogTraj κ z ≤ ENNReal.ofReal (W z + 2 * K * (r 1 / r 0)) := by
    have hZ1_eq : (∫⁻ ω, Z 1 ω ∂homogTraj κ z) =
        ∫⁻ ω, ENNReal.ofReal (dfmsShift ψ (1 : ℕ) (W (ω 1))) ∂homogTraj κ z :=
      lintegral_congr fun ω ↦ by simp only [Z, min_eq_left (le_truncHit hN S ω)]
    rw [hZ1_eq, ← lintegral_map (hshift_meas 1) (measurable_pi_apply 1), map_eval_homogTraj,
      pow_one]
    have hstep0 := dfms_pair_step_ennreal hdrift hδ hκ hR 0 z (Or.inl rfl)
    have hWz : 1 ≤ W z := by linarith [hdrift.one_le_V z.1, hdrift.one_le_V z.2]
    dsimp only at hstep0
    rw [Nat.cast_zero, zero_add, dfmsShift_zero hconcψ hposψ hWz] at hstep0
    simp only [↓reduceIte] at hstep0
    simpa only [Nat.cast_one] using hstep0
  refine le_trans (lintegral_mono fun ω ↦ ?_) (hZN_le_Z1.trans hZ1_le)
  dsimp only [Z]; rw [min_eq_right (truncHit_le 1 S ω N)]
  refine ENNReal.ofReal_le_ofReal
    (subgeomRateInv_le_dfmsShift hconcψ hposψ (truncHit 1 S ω N : ℝ) ?_)
  linarith [hdrift.one_le_V (ω (truncHit 1 S ω N)).1, hdrift.one_le_V (ω (truncHit 1 S ω N)).2]

private lemma lintegral_nextHit_le {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Kernel (Y × X) X} {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    {γ : Y} {κ : Kernel (X × X) (X × X)} [IsMarkovKernel κ]
    (hκ : ∀ p : X × X, TauCeti.IsCoupling (κ p) (P (γ, p.1)) (P (γ, p.2)))
    {R : ℝ} (hR : R = genInv φ (2 * K / (1 - δ))) (z : X × X) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let W : X × X → ℝ := fun p ↦ V p.1 + V p.2
    let S : Set (X × X) := {p | W p ≤ R}
    homogTraj κ z {ω | nextHit 1 S ω = ⊤} = 0 ∧
      ∫⁻ ω, ENNReal.ofReal (subgeomRateInv 1 ψ (nextHit 1 S ω).toNat) ∂homogTraj κ z ≤
        ENNReal.ofReal (W z + 2 * K * (r 1 / r 0)) := by
  intro ψ r W S
  obtain ⟨hconcψ, hposψ, hS_meas⟩ := pairSubgeomSetup hdrift hδ R
  let f : ℕ → (ℕ → X × X) → ℝ≥0∞ := fun N ω ↦
    ENNReal.ofReal (subgeomRateInv 1 ψ (truncHit 1 S ω (N + 1)))
  have hf_meas : ∀ N, Measurable (f N) := fun N ↦
    ENNReal.continuous_ofReal.measurable.comp
      ((monotone_subgeomRateInv one_pos hconcψ hposψ).measurable.comp
        (measurable_from_nat.comp (measurable_truncHit 1 (N + 1) hS_meas)))
  have hf_mono : Monotone f := fun _ _ hNM ω ↦
    ENNReal.ofReal_le_ofReal ((monotone_subgeomRateInv one_pos hconcψ hposψ)
      (Nat.cast_le.mpr (monotone_truncHit 1 S ω (Nat.add_le_add_right hNM 1))))
  have hsup_le : ∫⁻ ω, (⨆ N, f N ω) ∂homogTraj κ z ≤
      ENNReal.ofReal (W z + 2 * K * (r 1 / r 0)) := by
    rw [lintegral_iSup hf_meas hf_mono]
    exact iSup_le fun N ↦ lintegral_truncHit_le hdrift hδ hκ hR z (Nat.le_add_left 1 N)
  have hnull : homogTraj κ z {ω | nextHit 1 S ω = ⊤} = 0 := by
    have hae := ae_lt_top (Measurable.iSup hf_meas)
      (lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top).ne
    rw [ae_iff] at hae
    refine measure_mono_null (fun ω htop ↦ ?_) hae
    change ¬ (⨆ N, f N ω) < ⊤
    have htend : Tendsto (fun N : ℕ ↦ f N ω) atTop (𝓝 ⊤) := by
      have heq_f : (fun N : ℕ ↦ f N ω) =
          ENNReal.ofReal ∘ subgeomRateInv 1 ψ ∘ Nat.cast ∘ fun N : ℕ ↦ N + 1 := by
        ext N; dsimp only [f]; rw [truncHit_of_top (N + 1) htop]; rfl
      rw [heq_f]
      exact ENNReal.tendsto_ofReal_atTop.comp ((tendsto_subgeomRateInv_atTop (w₀ := 1) one_pos
        hconcψ hposψ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hsup_top : (⨆ N, f N ω) = ⊤ := top_unique
      (le_of_tendsto_of_tendsto' htend tendsto_const_nhds fun N ↦ le_iSup (fun M ↦ f M ω) N)
    simp [hsup_top]
  refine ⟨hnull, ?_⟩
  have hae_eq : (fun ω : ℕ → X × X ↦ ENNReal.ofReal (subgeomRateInv 1 ψ (nextHit 1 S ω).toNat))
      =ᵐ[homogTraj κ z] (fun ω ↦ ⨆ N, f N ω) := by
    have hae_ne : ∀ᵐ ω ∂homogTraj κ z, nextHit 1 S ω ≠ ⊤ := by rw [ae_iff]; simpa using hnull
    filter_upwards [hae_ne] with ω hω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hω
    have hfn : ∀ N, f N ω ≤ ENNReal.ofReal (subgeomRateInv 1 ψ n) := fun N ↦
      ENNReal.ofReal_le_ofReal (monotone_subgeomRateInv one_pos hconcψ hposψ
        (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast ((min_le_left _ _).trans_eq hn.symm))))
    have hge : ENNReal.ofReal (subgeomRateInv 1 ψ n) ≤ ⨆ N, f N ω :=
      le_iSup_of_le n (le_of_eq (by
        have htr : truncHit 1 S ω (n + 1) = n := truncHit_of_coe_le hn.symm (Nat.le_succ n)
        simp [f, htr]))
    rw [← hn, ENat.toNat_natCast]; exact (le_antisymm (iSup_le hfn) hge).symm
  rwa [lintegral_congr_ae hae_eq]

private lemma visitTime_eq_top_null_and_lintegral_gapTime_le {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] {P : Kernel (Y × X) X} {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    {γ : Y} {κ : Kernel (X × X) (X × X)} [IsMarkovKernel κ]
    (hκ : ∀ p : X × X, TauCeti.IsCoupling (κ p) (P (γ, p.1)) (P (γ, p.2)))
    {R : ℝ} (hR : R = genInv φ (2 * K / (1 - δ))) (z : X × X) (k : ℕ) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let W : X × X → ℝ := fun p ↦ V p.1 + V p.2
    let S : Set (X × X) := {p | W p ≤ R}
    homogTraj κ z {ω | visitTime S k ω = ⊤} = 0 ∧
      ∫⁻ ω, ENNReal.ofReal (subgeomRateInv 1 ψ (gapTime S k ω).toNat) ∂homogTraj κ z ≤
        ENNReal.ofReal ((if k = 0 then W z else R) + 2 * K * (r 1 / r 0)) := by
  intro ψ r W S
  obtain ⟨hconcψ, hposψ, hS_meas⟩ := pairSubgeomSetup hdrift hδ R
  induction k with
  | zero =>
    obtain ⟨hnull, hle⟩ := lintegral_nextHit_le hdrift hδ hκ hR z
    have hsub : {ω : ℕ → X × X | visitTime S 0 ω = ⊤} ⊆ {ω | nextHit 1 S ω = ⊤} :=
      fun ω hω ↦ top_le_iff.mp (hω ▸ nextHit_mono_start S ω)
    refine ⟨measure_mono_null hsub hnull, (lintegral_mono_ae ?_).trans hle⟩
    have hae_ne : ∀ᵐ ω ∂homogTraj κ z, nextHit 1 S ω ≠ ⊤ := by rw [ae_iff]; simpa using hnull
    filter_upwards [hae_ne] with ω hω
    exact ENNReal.ofReal_le_ofReal (monotone_subgeomRateInv one_pos hconcψ hposψ
      (Nat.cast_le.mpr (ENat.toNat_le_toNat (nextHit_mono_start S ω) hω)))
  | succ k ih =>
    let A (n : ℕ) : Set (ℕ → X × X) := {ω | visitTime S k ω = (n : ℕ∞)}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_visitTime_eq hS_meas k n
    have hA_disj : Pairwise (fun n m ↦ Disjoint (A n) (A m)) := fun n m hnm ↦
      Set.disjoint_left.2 fun ω h1 h2 ↦
        hnm (Nat.cast_injective ((h1 : visitTime S k ω = n).symm.trans h2))
    have hstep_n : ∀ n : ℕ,
        homogTraj κ z (A n ∩ {ω | nextHit 1 S (fun i ↦ ω (n + i)) = ⊤}) = 0 ∧
        ∫⁻ ω, (A n).indicator (fun ω ↦
          ENNReal.ofReal (subgeomRateInv 1 ψ (nextHit 1 S (fun i ↦ ω (n + i))).toNat)) ω
            ∂homogTraj κ z ≤
          ENNReal.ofReal (R + 2 * K * (r 1 / r 0)) * homogTraj κ z (A n) := fun n ↦ by
      let f : ℕ → (ℕ → X × X) → ℝ≥0∞ := fun M ω ↦
        (A n).indicator (fun ω ↦ ENNReal.ofReal (subgeomRateInv 1 ψ
          (truncHit 1 S (fun i ↦ ω (n + i)) (M + 1)))) ω
      have hf_mono : Monotone f := fun M₁ M₂ hM ω ↦ by
        dsimp only [f]
        by_cases hω : ω ∈ A n
        · rw [indicator_of_mem hω, indicator_of_mem hω]
          exact ENNReal.ofReal_le_ofReal ((monotone_subgeomRateInv one_pos hconcψ hposψ)
            (Nat.cast_le.mpr (monotone_truncHit 1 S _ (Nat.add_le_add_right hM 1))))
        · simp [hω]
      have hg_meas : ∀ M, Measurable (fun η : ℕ → X × X ↦
          ENNReal.ofReal (subgeomRateInv 1 ψ (truncHit 1 S η (M + 1)))) := fun M ↦
        ENNReal.continuous_ofReal.measurable.comp
          ((monotone_subgeomRateInv one_pos hconcψ hposψ).measurable.comp
            (measurable_from_nat.comp (measurable_truncHit 1 (M + 1) hS_meas)))
      have hf_meas : ∀ M, Measurable (f M) := fun M ↦ Measurable.indicator
        ((hg_meas M).comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (n + i))) (hA_meas n)
      have hM_bound : ∀ M : ℕ, ∫⁻ ω, f M ω ∂homogTraj κ z ≤
          ENNReal.ofReal (R + 2 * K * (r 1 / r 0)) * homogTraj κ z (A n) := fun M ↦ by
        have hshift := lintegral_indicator_frestrictLe_shift_homogTraj κ z n (M + 1) (hA_meas n)
          (fun _ _ h ↦ visitTime_eq_nat_of_frestrictLe_eq S k n h) (hg_meas M)
          (fun _ _ h ↦ by rw [truncHit_eq_of_frestrictLe_eq 1 (M + 1) S h])
        dsimp only [f]; rw [hshift]
        refine (lintegral_mono fun ω ↦ ?_).trans_eq (by
          rw [lintegral_indicator (hA_meas n), lintegral_const, Measure.restrict_apply_univ,
            mul_comm])
        by_cases hω : ω ∈ A n
        · rw [indicator_of_mem hω, indicator_of_mem hω]
          have hW_le : W (ω n) ≤ R := visitTime_eq_nat_mem_S k n hω
          exact (lintegral_truncHit_le hdrift hδ hκ hR (ω n) (Nat.le_add_left 1 M)).trans
            (ENNReal.ofReal_le_ofReal (by linarith))
        · simp [hω]
      have hsup_le : ∫⁻ ω, (⨆ M, f M ω) ∂homogTraj κ z ≤
          ENNReal.ofReal (R + 2 * K * (r 1 / r 0)) * homogTraj κ z (A n) := by
        rw [lintegral_iSup hf_meas hf_mono]; exact iSup_le hM_bound
      have hnull_n : homogTraj κ z (A n ∩ {ω | nextHit 1 S (fun i ↦ ω (n + i)) = ⊤}) = 0 := by
        have hae := ae_lt_top (Measurable.iSup hf_meas)
          (lt_of_le_of_lt hsup_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (measure_lt_top _ _))).ne
        rw [ae_iff] at hae
        refine measure_mono_null (fun ω ⟨hωA, htop⟩ ↦ ?_) hae
        change ¬ (⨆ M, f M ω) < ⊤
        have htend : Tendsto (fun M : ℕ ↦ f M ω) atTop (𝓝 ⊤) := by
          have heq_f : (fun M : ℕ ↦ f M ω) =
              ENNReal.ofReal ∘ subgeomRateInv 1 ψ ∘ Nat.cast ∘ fun M : ℕ ↦ M + 1 := by
            ext M; dsimp only [f]
            rw [indicator_of_mem hωA, truncHit_of_top (M + 1) htop]; rfl
          rw [heq_f]
          exact ENNReal.tendsto_ofReal_atTop.comp ((tendsto_subgeomRateInv_atTop (w₀ := 1) one_pos
            hconcψ hposψ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        have hsup_top : (⨆ M, f M ω) = ⊤ := top_unique
          (le_of_tendsto_of_tendsto' htend tendsto_const_nhds fun M ↦ le_iSup (fun L ↦ f L ω) M)
        simp [hsup_top]
      refine ⟨hnull_n, ?_⟩
      have hae_eq : (A n).indicator (fun ω ↦ ENNReal.ofReal (subgeomRateInv 1 ψ
            (nextHit 1 S (fun i ↦ ω (n + i))).toNat)) =ᵐ[homogTraj κ z]
          fun ω ↦ ⨆ M, f M ω := by
        have hae_n : ∀ᵐ ω ∂homogTraj κ z, ¬ (ω ∈ A n ∧ nextHit 1 S (fun i ↦ ω (n + i)) = ⊤) := by
          rw [ae_iff]; convert hnull_n using 2; ext ω; simp
        filter_upwards [hae_n] with ω hω
        by_cases hωA : ω ∈ A n
        · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp fun ht ↦ hω ⟨hωA, ht⟩
          rw [indicator_of_mem hωA, ← hd, ENat.toNat_natCast]
          refine (le_antisymm (iSup_le fun M ↦ ?_) (le_iSup_of_le d (le_of_eq ?_))).symm
          · simp only [f, indicator_of_mem hωA]
            exact ENNReal.ofReal_le_ofReal (monotone_subgeomRateInv one_pos hconcψ hposψ
              (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast ((min_le_left _ _).trans_eq hd.symm))))
          · have htr : truncHit 1 S (fun i ↦ ω (n + i)) (d + 1) = d :=
              truncHit_of_coe_le hd.symm (Nat.le_succ d)
            simp [f, indicator_of_mem hωA, htr]
        · simp [f, hωA]
      rwa [lintegral_congr_ae hae_eq]
    have hnull_succ : homogTraj κ z {ω | visitTime S (k + 1) ω = ⊤} = 0 := by
      have hsub : {ω : ℕ → X × X | visitTime S (k + 1) ω = ⊤} ⊆
          {ω | visitTime S k ω = ⊤} ∪
            ⋃ n : ℕ, (A n ∩ {ω | nextHit 1 S (fun i ↦ ω (n + i)) = ⊤}) := fun ω hω ↦ by
        by_cases hk : visitTime S k ω = ⊤
        · exact Or.inl hk
        · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hk
          refine Or.inr (mem_iUnion.2 ⟨n, hn.symm, ?_⟩)
          change visitTime S (k + 1) ω = ⊤ at hω
          rw [visitTime_succ_eq_add_gapTime] at hω
          change visitTime S k ω + gapTime S (k + 1) ω = ⊤ at hω
          rw [← hn] at hω
          have hgap_eq : gapTime S (k + 1) ω = nextHit 1 S (fun i ↦ ω (n + i)) :=
            gapTime_succ_coe hn.symm
          rw [hgap_eq] at hω
          change nextHit 1 S (fun i ↦ ω (n + i)) = ⊤
          by_contra hg
          obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hg
          rw [← hd, ← Nat.cast_add] at hω
          exact ENat.natCast_ne_top _ hω
      exact measure_mono_null hsub (measure_union_null ih.1
        (measure_iUnion_null fun n ↦ (hstep_n n).1))
    refine ⟨hnull_succ, ?_⟩
    have hae_sum : (fun ω : ℕ → X × X ↦ ENNReal.ofReal (subgeomRateInv 1 ψ
          (gapTime S (k + 1) ω).toNat)) =ᵐ[homogTraj κ z]
        fun ω ↦ ∑' n : ℕ, (A n).indicator (fun ω ↦ ENNReal.ofReal (subgeomRateInv 1 ψ
          (nextHit 1 S (fun i ↦ ω (n + i))).toNat)) ω := by
      have hae_ne : ∀ᵐ ω ∂homogTraj κ z, visitTime S k ω ≠ ⊤ := by rw [ae_iff]; simpa using ih.1
      filter_upwards [hae_ne] with ω hω
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hω
      rw [tsum_eq_single m]
      · rw [gapTime_succ_coe hm.symm, indicator_of_mem (hm.symm : ω ∈ A m)]
      · intro n hnm
        rw [indicator_of_notMem (fun ha ↦
          hnm (Nat.cast_injective ((mem_ofPred_eq.mp ha).symm.trans hm.symm)))]
    have hm_term : ∀ n : ℕ, Measurable (fun ω : ℕ → X × X ↦ (A n).indicator (fun ω ↦
        ENNReal.ofReal (subgeomRateInv 1 ψ (nextHit 1 S (fun i ↦ ω (n + i))).toNat)) ω) := fun n ↦
      Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp
        ((monotone_subgeomRateInv one_pos hconcψ hposψ).measurable.comp
          ((measurable_of_countable (fun x : ℕ∞ ↦ (x.toNat : ℝ))).comp
            ((measurable_nextHit 1 hS_meas).comp
              (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (n + i)))))) (hA_meas n)
    rw [lintegral_congr_ae hae_sum, lintegral_tsum fun n ↦ (hm_term n).aemeasurable]
    refine (tsum_le_tsum fun n ↦ (hstep_n n).2).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hsum_le_one : (∑' n : ℕ, homogTraj κ z (A n)) ≤ 1 := by
      rw [← measure_iUnion hA_disj hA_meas]; exact prob_le_one
    exact (mul_le_mul_of_nonneg_left hsum_le_one zero_le).trans (mul_one _).le

private lemma prob_visitTime_ge_le {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Kernel (Y × X) X} {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    {γ : Y} {κ : Kernel (X × X) (X × X)} [IsMarkovKernel κ]
    (hκ : ∀ p : X × X, TauCeti.IsCoupling (κ p) (P (γ, p.1)) (P (γ, p.2)))
    {R : ℝ} (hR : R = genInv φ (2 * K / (1 - δ))) (z : X × X) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let W : X × X → ℝ := fun p ↦ V p.1 + V p.2
    let S : Set (X × X) := {p | W p ≤ R}
    let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
    (homogTraj κ z).real {ω | (t : ℕ∞) ≤ visitTime S (m - 1) ω} ≤
      (1 + (r 1 / r 0) * W z + C) / subgeomRateInv 1 ψ (t / m) := by
  intro ψ r W S C
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1
  have hposψ : ∀ v > 0, 0 < ψ v :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2
  have hS_meas : MeasurableSet S :=
    ((hdrift.measurable_V.comp measurable_fst).add
      (hdrift.measurable_V.comp measurable_snd)) measurableSet_Iic
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hHinv_pos : 0 < subgeomRateInv 1 ψ ((t : ℝ) / m) :=
    subgeomRateInv_pos one_pos hconcψ hposψ _
  have hconv := convexOn_subgeomRateInv one_pos hconcψ hposψ
  have hR_nonneg : 0 ≤ R := by
    rw [hR]; exact genInv_nonneg (nonempty_genInv_set_of_tendsto_atTop hdrift.tendsto_phi_atTop _)
  have hratio_ge : 1 ≤ r 1 / r 0 := one_le_subgeomRateDeriv_one_div_zero hconcψ hposψ
  let f : (ℕ → X × X) → ℝ≥0∞ := fun ω ↦
    ∑ j ∈ Finset.range m, ENNReal.ofReal ((1 / (m : ℝ)) * subgeomRateInv 1 ψ (gapTime S j ω).toNat)
  have hf_term : ∀ j : ℕ, Measurable (fun ω : ℕ → X × X ↦
      ENNReal.ofReal ((1 / (m : ℝ)) * subgeomRateInv 1 ψ (gapTime S j ω).toNat)) := fun j ↦
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((monotone_subgeomRateInv one_pos hconcψ hposψ).measurable.comp
        ((measurable_of_countable (fun x : ℕ∞ ↦ (x.toNat : ℝ))).comp
          (measurable_gapTime hS_meas j))))
  have hf_meas : Measurable f := Finset.measurable_sum _ fun j _ ↦ hf_term j
  have hmarkov_set :
      {ω : ℕ → X × X | (t : ℕ∞) ≤ visitTime S (m - 1) ω ∧ visitTime S (m - 1) ω ≠ ⊤} ⊆
        {ω | ENNReal.ofReal (subgeomRateInv 1 ψ ((t : ℝ) / m)) ≤ f ω} := by
    intro ω ⟨ht_le, hne_top⟩
    have hsum_eq := visitTime_toNat_eq_sum_gapTime S ω (m - 1) (lt_top_iff_ne_top.mpr hne_top)
    rw [Nat.sub_add_cancel hm] at hsum_eq
    have ht_toNat : (t : ℝ) ≤ ∑ j ∈ Finset.range m, ((gapTime S j ω).toNat : ℝ) := by
      have h1 : t ≤ (visitTime S (m - 1) ω).toNat := by
        rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne_top]; exact ht_le
      exact_mod_cast h1.trans_eq hsum_eq
    have havg : (t : ℝ) / m ≤
        ∑ j ∈ Finset.range m, (1 / (m : ℝ)) * ((gapTime S j ω).toNat : ℝ) := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ht_toNat hm_pos.le
    have hjensen := hconv.map_sum_le (t := Finset.range m) (w := fun _ ↦ 1 / (m : ℝ))
      (p := fun j ↦ ((gapTime S j ω).toNat : ℝ))
      (fun _ _ ↦ by positivity) (by simp [hm_pos.ne']) (fun _ _ ↦ Nat.cast_nonneg _)
    simp only [smul_eq_mul] at hjensen
    refine (ENNReal.ofReal_le_ofReal (((monotone_subgeomRateInv one_pos hconcψ hposψ) havg).trans
      hjensen)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro j _; exact mul_nonneg (by positivity)
      (subgeomRateInv_pos one_pos hconcψ hposψ _).le
  have hnull_top : homogTraj κ z {ω | visitTime S (m - 1) ω = ⊤} = 0 :=
    (visitTime_eq_top_null_and_lintegral_gapTime_le hdrift hδ hκ hR z (m - 1)).1
  have hmeas_le : homogTraj κ z {ω | (t : ℕ∞) ≤ visitTime S (m - 1) ω} ≤
      homogTraj κ z {ω | ENNReal.ofReal (subgeomRateInv 1 ψ ((t : ℝ) / m)) ≤ f ω} := by
    have hsub : {ω : ℕ → X × X | (t : ℕ∞) ≤ visitTime S (m - 1) ω} ⊆
        {ω | visitTime S (m - 1) ω = ⊤} ∪
          {ω | (t : ℕ∞) ≤ visitTime S (m - 1) ω ∧ visitTime S (m - 1) ω ≠ ⊤} := fun ω hω ↦ by
      by_cases htop : visitTime S (m - 1) ω = ⊤
      · exact Or.inl htop
      · exact Or.inr ⟨hω, htop⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull_top, zero_add]; exact measure_mono hmarkov_set
  have hW0 : 0 ≤ W z := by linarith [hdrift.one_le_V z.1, hdrift.one_le_V z.2]
  have h2K : 0 ≤ 2 * K := by linarith [hdrift.K_nonneg]
  have hr0 : 0 ≤ r 1 / r 0 := div_nonneg (subgeomRateDeriv_pos hconcψ hposψ 1).le
    (subgeomRateDeriv_pos hconcψ hposψ 0).le
  have hlin_bound : ∫⁻ ω, f ω ∂homogTraj κ z ≤ ENNReal.ofReal (1 + (r 1 / r 0) * W z + C) := by
    have hlin_sum : ∫⁻ ω, f ω ∂homogTraj κ z =
        ∑ j ∈ Finset.range m, ENNReal.ofReal (1 / (m : ℝ)) *
          ∫⁻ ω, ENNReal.ofReal (subgeomRateInv 1 ψ (gapTime S j ω).toNat) ∂homogTraj κ z := by
      have hfin : ∀ s : Finset ℕ,
          ∫⁻ ω, (∑ j ∈ s, ENNReal.ofReal ((1 / (m : ℝ)) * subgeomRateInv 1 ψ (gapTime S j ω).toNat))
            ∂homogTraj κ z =
          ∑ j ∈ s, ENNReal.ofReal (1 / (m : ℝ)) *
            ∫⁻ ω, ENNReal.ofReal (subgeomRateInv 1 ψ (gapTime S j ω).toNat) ∂homogTraj κ z := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (hf_term a), ih]
          congr 1
          have hm_gap : Measurable (fun ω : ℕ → X × X ↦
              ENNReal.ofReal (subgeomRateInv 1 ψ (gapTime S a ω).toNat)) :=
            ENNReal.continuous_ofReal.measurable.comp
              ((monotone_subgeomRateInv one_pos hconcψ hposψ).measurable.comp
                ((measurable_of_countable (fun x : ℕ∞ ↦ (x.toNat : ℝ))).comp
                  (measurable_gapTime hS_meas a)))
          rw [← lintegral_const_mul _ hm_gap]
          exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_mul (by positivity)]
      exact hfin (Finset.range m)
    have hj_bound : ∀ j ∈ Finset.range m,
        ENNReal.ofReal (1 / (m : ℝ)) *
          ∫⁻ ω, ENNReal.ofReal (subgeomRateInv 1 ψ (gapTime S j ω).toNat) ∂homogTraj κ z ≤
        ENNReal.ofReal (1 / (m : ℝ)) *
          ENNReal.ofReal ((if j = 0 then W z else R) + 2 * K * (r 1 / r 0)) := fun j _ ↦
      mul_le_mul_of_nonneg_left
        (visitTime_eq_top_null_and_lintegral_gapTime_le hdrift hδ hκ hR z j).2 zero_le
    have hsum_eq : ∑ j ∈ Finset.range m, ((if j = 0 then W z else R) + 2 * K * (r 1 / r 0)) =
        (W z + 2 * K * (r 1 / r 0)) + ((m : ℝ) - 1) * (R + 2 * K * (r 1 / r 0)) := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [Finset.sum_range_succ']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
          Nat.cast_one, add_sub_cancel_right, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
    have hdiv_le : (1 / (m : ℝ)) *
        ((W z + 2 * K * (r 1 / r 0)) + ((m : ℝ) - 1) * (R + 2 * K * (r 1 / r 0))) ≤
        1 + (r 1 / r 0) * W z + C := by
      have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have h1 : (W z + 2 * K * (r 1 / r 0)) + ((m : ℝ) - 1) * (R + 2 * K * (r 1 / r 0)) ≤
          m * (W z + R + 2 * K * (r 1 / r 0)) := by nlinarith
      have h2 : (1 / (m : ℝ)) * (m * (W z + R + 2 * K * (r 1 / r 0))) =
          W z + R + 2 * K * (r 1 / r 0) := by field_simp [hm_pos.ne']
      have h3 : W z + (R + 2 * K * (r 1 / r 0)) ≤
          (r 1 / r 0) * W z + (r 1 / r 0) * (R + 2 * K * (r 1 / r 0)) :=
        add_le_add (le_mul_of_one_le_left hW0 hratio_ge)
          (le_mul_of_one_le_left (add_nonneg hR_nonneg (mul_nonneg h2K hr0)) hratio_ge)
      linarith [(mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq h2]
    rw [hlin_sum]
    refine (Finset.sum_le_sum hj_bound).trans ?_
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
        have : 0 ≤ (if j = 0 then W z else R) := by split_ifs <;> assumption
        linarith [mul_nonneg h2K hr0]), hsum_eq, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := homogTraj κ z) hf_meas.aemeasurable
    (ENNReal.ofReal (subgeomRateInv 1 ψ ((t : ℝ) / m)))
  have h1 : ENNReal.ofReal (subgeomRateInv 1 ψ ((t : ℝ) / m)) *
      homogTraj κ z {ω | (t : ℕ∞) ≤ visitTime S (m - 1) ω} ≤
      ENNReal.ofReal (1 + (r 1 / r 0) * W z + C) :=
    (mul_le_mul_of_nonneg_left hmeas_le zero_le).trans (hmarkov.trans hlin_bound)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have hC0 : 0 ≤ C := mul_nonneg hr0 (add_nonneg hR_nonneg (mul_nonneg h2K hr0))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hHinv_pos.le, ← measureReal_def,
    ENNReal.toReal_ofReal (by nlinarith)] at htr
  exact (le_div_iff₀ hHinv_pos).mpr (by linarith)

private lemma prob_badAll_le {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (κ : Kernel (X × X) (X × X)) [IsMarkovKernel κ]
    (hdiag_zero : ∀ x : X, κ (x, x) {p : X × X | p.1 ≠ p.2} = 0)
    {S : Set (X × X)} (hS_meas : MeasurableSet S) {α : ℝ}
    (hS_contr : ∀ p ∈ S, κ p {q : X × X | q.1 ≠ q.2} ≤ ENNReal.ofReal (1 - α))
    (hα : α ∈ Ioo (0 : ℝ) 1) (z : X × X) (k t : ℕ) :
    homogTraj κ z {ω | visitTime S k ω < (t : ℕ∞) ∧ (ω t).1 ≠ (ω t).2} ≤
      ENNReal.ofReal ((1 - α) ^ (k + 1)) := by
  let F : ℕ → Set (ℕ → X × X) := fun j ↦
    {ω | visitTime S j ω < (t : ℕ∞) ∧
      (ω ((visitTime S j ω).toNat + 1)).1 ≠ (ω ((visitTime S j ω).toNat + 1)).2}
  have hdiag_meas : MeasurableSet {p : X × X | p.1 ≠ p.2} := by
    have hd : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨x, y⟩; simp
    rw [hd]; exact measurableSet_diagonal.compl
  have hbad_sub_F : ∀ j,
      homogTraj κ z {ω | visitTime S j ω < (t : ℕ∞) ∧ (ω t).1 ≠ (ω t).2} ≤
        homogTraj κ z (F j) := fun j ↦ by
    have hsub : {ω : ℕ → X × X | visitTime S j ω < (t : ℕ∞) ∧ (ω t).1 ≠ (ω t).2} ⊆
        F j ∪ {ω | ∃ m ≤ t, (ω m).1 = (ω m).2 ∧ (ω t).1 ≠ (ω t).2} := fun ω ⟨hlt, hne_t⟩ ↦ by
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top t)).ne
      have hm_lt : m < t := Nat.cast_lt.mp (hm.symm ▸ hlt)
      by_cases hm1 : (ω (m + 1)).1 ≠ (ω (m + 1)).2
      · exact Or.inl ⟨hlt, by simpa [← hm] using hm1⟩
      · exact Or.inr ⟨m + 1, hm_lt, not_not.mp hm1, hne_t⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [homogTraj_diag_absorb κ hdiag_zero z t, add_zero]
  have hstep_ind : ∀ n : ℕ, ∀ {E : Set (ℕ → X × X)}, MeasurableSet E →
      (∀ ω ω', frestrictLe n ω = frestrictLe n ω' → (ω ∈ E ↔ ω' ∈ E)) →
      (∀ ω ∈ E, ω n ∈ S) →
      homogTraj κ z (E ∩ {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2}) ≤
        ENNReal.ofReal (1 - α) * homogTraj κ z E := fun n E hEm hEd hES ↦ by
    have hEq : homogTraj κ z (E ∩ {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2}) =
        ∫⁻ ω, E.indicator (fun ω ↦ {p : X × X | p.1 ≠ p.2}.indicator 1 (ω (n + 1))) ω
          ∂homogTraj κ z := by
      have hm_inter : MeasurableSet (E ∩ {ω : ℕ → X × X | (ω (n + 1)).1 ≠ (ω (n + 1)).2}) :=
        hEm.inter (hdiag_meas.preimage (measurable_pi_apply (n + 1)))
      rw [← lintegral_indicator_one hm_inter]
      exact lintegral_congr fun ω ↦ by
        by_cases h1 : ω ∈ E <;> by_cases h2 : (ω (n + 1)).1 ≠ (ω (n + 1)).2 <;> simp [h1, h2]
    rw [hEq, lintegral_indicator_frestrictLe_succ_homogTraj κ z n hEm hEd
      (F := {p : X × X | p.1 ≠ p.2}.indicator 1) (measurable_const.indicator hdiag_meas)]
    refine (lintegral_mono fun ω ↦ ?_).trans_eq (by
      rw [lintegral_indicator hEm, lintegral_const, Measure.restrict_apply_univ, mul_comm])
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, lintegral_indicator_one hdiag_meas]
      exact hS_contr (ω n) (hES ω hω)
    · simp [hω]
  have hF_bound : ∀ j : ℕ, homogTraj κ z (F j) ≤ ENNReal.ofReal ((1 - α) ^ (j + 1)) := by
    intro j; induction j with
    | zero =>
      have hsub : F 0 ⊆ ⋃ n ∈ Finset.range t,
          ({ω | visitTime S 0 ω = (n : ℕ∞)} ∩ {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2}) := by
        intro ω ⟨hlt, hne⟩
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top t)).ne
        refine mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (Nat.cast_lt.mp (hn.symm ▸ hlt)), hn.symm, ?_⟩
        simpa [← hn] using hne
      have hdisj : Pairwise (fun (n m : ℕ) ↦
          Disjoint ({ω : ℕ → X × X | visitTime S 0 ω = (n : ℕ∞)})
            {ω | visitTime S 0 ω = (m : ℕ∞)}) := fun n m hnm ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ by
        have h1' : visitTime S 0 ω = (n : ℕ∞) := h1
        have h2' : visitTime S 0 ω = (m : ℕ∞) := h2
        exact hnm (Nat.cast_inj.mp (h1'.symm.trans h2'))
      calc homogTraj κ z (F 0)
          ≤ ∑ n ∈ Finset.range t, homogTraj κ z ({ω | visitTime S 0 ω = (n : ℕ∞)} ∩
              {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2}) :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ n ∈ Finset.range t,
              ENNReal.ofReal (1 - α) * homogTraj κ z {ω | visitTime S 0 ω = (n : ℕ∞)} :=
            Finset.sum_le_sum fun n _ ↦ hstep_ind n (measurableSet_visitTime_eq hS_meas 0 n)
              (fun _ _ h ↦ visitTime_eq_nat_of_frestrictLe_eq S 0 n h)
              (fun _ h ↦ visitTime_eq_nat_mem_S 0 n h)
        _ = ENNReal.ofReal (1 - α) *
              ∑ n ∈ Finset.range t, homogTraj κ z {ω | visitTime S 0 ω = (n : ℕ∞)} := by
            rw [← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (1 - α) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [← measure_biUnion_finset (f := fun n : ℕ ↦ {ω | visitTime S 0 ω = (n : ℕ∞)})
              (fun n _ m _ hnm ↦ hdisj hnm) (fun n _ ↦ measurableSet_visitTime_eq hS_meas 0 n)]
            exact prob_le_one
        _ = ENNReal.ofReal ((1 - α) ^ (0 + 1)) := by simp
    | succ j ih =>
      let B (n : ℕ) : Set (ℕ → X × X) :=
        {ω | visitTime S (j + 1) ω = (n : ℕ∞) ∧
          (ω ((visitTime S j ω).toNat + 1)).1 ≠ (ω ((visitTime S j ω).toNat + 1)).2}
      have hsub : F (j + 1) ⊆
          (⋃ n ∈ Finset.range t, (B n ∩ {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2})) ∪
            ⋃ n ∈ Finset.range t,
              {ω | ∃ m ≤ n + 1, (ω m).1 = (ω m).2 ∧ (ω (n + 1)).1 ≠ (ω (n + 1)).2} := by
        intro ω ⟨hlt, hne⟩
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hlt.trans (ENat.natCast_lt_top t)).ne
        have hn_lt : n < t := Nat.cast_lt.mp (hn.symm ▸ hlt)
        have hne' : (ω (n + 1)).1 ≠ (ω (n + 1)).2 := by simpa [← hn] using hne
        obtain ⟨m, hmn, hm⟩ := visitTime_lt_of_succ_eq_nat hn.symm
        by_cases hm1 : (ω (m + 1)).1 ≠ (ω (m + 1)).2
        · refine Or.inl (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn_lt, ⟨hn.symm, ?_⟩, hne'⟩)
          simpa [hm] using hm1
        · exact Or.inr (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn_lt, m + 1,
            Nat.succ_le_succ hmn.le, not_not.mp hm1, hne'⟩)
      have hB_eq : ∀ n : ℕ, B n =
          {ω | visitTime S (j + 1) ω = (n : ℕ∞)} ∩
            ⋃ m ∈ Finset.range n,
              ({ω | visitTime S j ω = (m : ℕ∞)} ∩ {ω | (ω (m + 1)).1 ≠ (ω (m + 1)).2}) :=
        fun n ↦ by
          ext ω; simp only [B, mem_ofPred_eq, mem_inter_iff, mem_iUnion, Finset.mem_range,
            exists_prop]
          refine and_congr_right fun hv ↦ ⟨fun hne ↦ ?_, ?_⟩
          · obtain ⟨m, hmn, hm⟩ := visitTime_lt_of_succ_eq_nat hv
            exact ⟨m, hmn, hm, by simpa [hm] using hne⟩
          · rintro ⟨m, _, hm, hne⟩; simpa [hm] using hne
      have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ by
        rw [hB_eq n]
        exact (measurableSet_visitTime_eq hS_meas (j + 1) n).inter
          (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦
            (measurableSet_visitTime_eq hS_meas j m).inter
              (hdiag_meas.preimage (measurable_pi_apply (m + 1))))
      have hB_dep : ∀ n : ℕ, ∀ ω ω', frestrictLe n ω = frestrictLe n ω' →
          (ω ∈ B n ↔ ω' ∈ B n) := fun n ω ω' h ↦ by
        rw [hB_eq n]; simp only [mem_inter_iff, mem_iUnion, Finset.mem_range, exists_prop]
        refine and_congr (visitTime_eq_nat_of_frestrictLe_eq S (j + 1) n h)
          (exists_congr fun m ↦ and_congr_right fun hm_lt ↦ ?_)
        have hm_le : frestrictLe m ω = frestrictLe m ω' :=
          funext fun i ↦ congrFun h ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans hm_lt.le)⟩
        have hm1 : ω (m + 1) = ω' (m + 1) :=
          congrFun h ⟨m + 1, Finset.mem_Iic.2 hm_lt⟩
        exact and_congr (visitTime_eq_nat_of_frestrictLe_eq S j m hm_le)
          (by simp only [mem_ofPred_eq, hm1])
      have hB_disj : Pairwise (fun n m ↦ Disjoint (B n) (B m)) := fun n m hnm ↦
        Set.disjoint_left.2 fun ω h1 h2 ↦ hnm (Nat.cast_injective (h1.1.symm.trans h2.1))
      have hB_sub_F : (⋃ n ∈ Finset.range t, B n) ⊆ F j := fun ω hω ↦ by
        obtain ⟨n, hn, hv, hne⟩ := mem_iUnion₂.1 hω
        obtain ⟨m, hmn, hm⟩ := visitTime_lt_of_succ_eq_nat hv
        exact ⟨hm ▸ Nat.cast_lt.mpr (hmn.trans (Finset.mem_range.1 hn)), hne⟩
      have hnull_diag : homogTraj κ z (⋃ n ∈ Finset.range t,
          {ω | ∃ m ≤ n + 1, (ω m).1 = (ω m).2 ∧ (ω (n + 1)).1 ≠ (ω (n + 1)).2}) = 0 := by
        change homogTraj κ z (⋃ n ∈ (Finset.range t : Set ℕ),
          {ω | ∃ m ≤ n + 1, (ω m).1 = (ω m).2 ∧ (ω (n + 1)).1 ≠ (ω (n + 1)).2}) = 0
        rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
        exact fun n _ ↦ homogTraj_diag_absorb κ hdiag_zero z (n + 1)
      have hF_succ : homogTraj κ z (F (j + 1)) ≤ ENNReal.ofReal (1 - α) * homogTraj κ z (F j) :=
        calc homogTraj κ z (F (j + 1))
            ≤ homogTraj κ z (⋃ n ∈ Finset.range t,
                (B n ∩ {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2})) +
                homogTraj κ z (⋃ n ∈ Finset.range t,
                  {ω | ∃ m ≤ n + 1, (ω m).1 = (ω m).2 ∧ (ω (n + 1)).1 ≠ (ω (n + 1)).2}) :=
              (measure_mono hsub).trans (measure_union_le _ _)
          _ = homogTraj κ z (⋃ n ∈ Finset.range t,
                (B n ∩ {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2})) := by rw [hnull_diag, add_zero]
          _ ≤ ∑ n ∈ Finset.range t,
                homogTraj κ z (B n ∩ {ω | (ω (n + 1)).1 ≠ (ω (n + 1)).2}) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ n ∈ Finset.range t, ENNReal.ofReal (1 - α) * homogTraj κ z (B n) :=
              Finset.sum_le_sum fun n _ ↦ hstep_ind n (hB_meas n) (hB_dep n)
                (fun _ h ↦ visitTime_eq_nat_mem_S (j + 1) n h.1)
          _ = ENNReal.ofReal (1 - α) * ∑ n ∈ Finset.range t, homogTraj κ z (B n) := by
              rw [← Finset.mul_sum]
          _ = ENNReal.ofReal (1 - α) * homogTraj κ z (⋃ n ∈ Finset.range t, B n) := by
              rw [measure_biUnion_finset (fun n _ m _ hnm ↦ hB_disj hnm) (fun n _ ↦ hB_meas n)]
          _ ≤ ENNReal.ofReal (1 - α) * homogTraj κ z (F j) :=
              mul_le_mul_of_nonneg_left (measure_mono hB_sub_F) zero_le
      refine hF_succ.trans ((mul_le_mul_of_nonneg_left ih zero_le).trans ?_)
      rw [← ENNReal.ofReal_mul (by linarith [hα.2]), mul_comm]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  exact (hbad_sub_F k).trans (hF_bound k)

/-- **Fixed-parameter subgeometric coupling bound**: under `HasSimulSubgeomDrift P V φ K` and
`IsSimulLocallyContracting P {p | V p.1 + V p.2 ≤ R} α` where `R = genInv φ (2 * K / (1 - δ))`,
for every `γ : Y`, `x y : X`, `m ≥ 1`, and `t : ℕ`,
`probTVDist ((kernelAt P γ ^ t) x) ((kernelAt P γ ^ t) y) ≤
  (1 - α) ^ m +
    (1 + (r 1 / r 0) * (V x + V y) + C) / subgeomRateInv 1 (fun v ↦ δ * φ v) (t / m)`. -/
theorem probTVDist_kernelAt_pow_le_of_drift {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hcontr : IsSimulLocallyContracting P
      {p : X × X | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))} α)
    (γ : Y) (x y : X) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let R : ℝ := genInv φ (2 * K / (1 - δ))
    let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
    probTVDist ((kernelAt P γ ^ t) x) ((kernelAt P γ ^ t) y) ≤
      (1 - α) ^ m + (1 + (r 1 / r 0) * (V x + V y) + C) / subgeomRateInv 1 ψ (t / m) := by
  dsimp only
  let ψ : ℝ → ℝ := fun v ↦ δ * φ v
  let r : ℝ → ℝ := subgeomRateDeriv ψ
  let R : ℝ := genInv φ (2 * K / (1 - δ))
  let S : Set (X × X) := {p | V p.1 + V p.2 ≤ R}
  let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
  obtain ⟨K_coup, _, hK_prop⟩ := exists_optimalTVCouplingKernel P
  let κ : Kernel (X × X) (X × X) := K_coup.comap (fun p : X × X ↦ ((γ, γ), p))
    (measurable_const.prodMk measurable_id)
  have hκ_markov : IsMarkovKernel κ := by dsimp only [κ]; infer_instance
  have hκ_coup : ∀ p : X × X, TauCeti.IsCoupling (κ p) (P (γ, p.1)) (P (γ, p.2)) := fun p ↦
    (hK_prop γ γ p.1 p.2).1
  have hκ_ne : ∀ p : X × X, κ p {q : X × X | q.1 ≠ q.2} =
      ENNReal.ofReal (probTVDist (P (γ, p.1)) (P (γ, p.2))) := fun p ↦ by
    have htv := (hK_prop γ γ p.1 p.2).2.1
    rw [show probTVDist (P (γ, p.1)) (P (γ, p.2)) = (κ p).real {q : X × X | q.1 ≠ q.2} by
      rw [probTVDist_eq_tvDist_div_two]; simpa [κ] using (by linarith :
        tvDist (P (γ, p.1)) (P (γ, p.2)) / 2 = (K_coup ((γ, γ), p)).real {q | q.1 ≠ q.2}),
      ofReal_measureReal]
  have hdiag_zero : ∀ u : X, κ (u, u) {q : X × X | q.1 ≠ q.2} = 0 := fun u ↦ by
    rw [hκ_ne (u, u), probTVDist_self, ENNReal.ofReal_zero]
  have hS_meas : MeasurableSet S :=
    ((hdrift.measurable_V.comp measurable_fst).add
      (hdrift.measurable_V.comp measurable_snd)) measurableSet_Iic
  have hS_contr : ∀ p ∈ S, κ p {q : X × X | q.1 ≠ q.2} ≤ ENNReal.ofReal (1 - α) := fun p hp ↦ by
    rw [hκ_ne p]; exact ENNReal.ofReal_le_ofReal (hcontr.2 p hp γ)
  have hcoup_t : TauCeti.IsCoupling ((homogTraj κ (x, y)).map fun ω ↦ ω t)
      ((kernelAt P γ ^ t) x) ((kernelAt P γ ^ t) y) := by
    rw [map_eval_homogTraj]; exact isCoupling_pow_slice P κ γ hκ_coup t (x, y)
  refine (probTVDist_le_of_isCoupling hcoup_t).trans ?_
  have hdiag_meas : MeasurableSet {p : X × X | p.1 ≠ p.2} := by
    have hd : {p : X × X | p.1 ≠ p.2} = (diagonal X)ᶜ := by ext ⟨a, b⟩; simp
    rw [hd]; exact measurableSet_diagonal.compl
  rw [map_measureReal_apply (measurable_pi_apply t) hdiag_meas]
  have hsplit : ((fun ω : ℕ → X × X ↦ ω t) ⁻¹' {p : X × X | p.1 ≠ p.2}) ⊆
      {ω | visitTime S (m - 1) ω < (t : ℕ∞) ∧ (ω t).1 ≠ (ω t).2} ∪
        {ω | (t : ℕ∞) ≤ visitTime S (m - 1) ω} := fun ω hω ↦ by
    by_cases hlt : visitTime S (m - 1) ω < (t : ℕ∞)
    · exact Or.inl ⟨hlt, hω⟩
    · exact Or.inr (not_lt.mp hlt)
  have hbad := ENNReal.toReal_mono ENNReal.ofReal_ne_top (prob_badAll_le κ hdiag_zero hS_meas
    hS_contr hcontr.1 (x, y) (m - 1) t)
  rw [ENNReal.toReal_ofReal (pow_nonneg (by linarith [hcontr.1.2]) _), Nat.sub_add_cancel hm,
    ← measureReal_def] at hbad
  have hge := prob_visitTime_ge_le hdrift hδ hκ_coup rfl (x, y) hm t
  exact (measureReal_mono (μ := homogTraj κ (x, y)) hsplit).trans
    ((measureReal_union_le _ _).trans (add_le_add hbad hge))

/-- **Fixed-parameter stationary TV upper bound**: integrating `probTVDist_kernelAt_pow_le_of_drift`
against a `P (γ, ·)`-invariant probability measure `π` with `Integrable V π` gives
`probTVDist ((kernelAt P γ ^ t) x) π ≤
  (1 - α) ^ m + (1 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C) / subgeomRateInv 1 ψ (t / m)`. -/
theorem probTVDist_kernelAt_pow_invariant_le {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ γ : Y, (kernelAt P γ) ∘ₘ π = π) {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) (hV_int : Integrable V π)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hcontr : IsSimulLocallyContracting P
      {p : X × X | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))} α)
    (γ : Y) (x : X) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let R : ℝ := genInv φ (2 * K / (1 - δ))
    let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
    probTVDist ((kernelAt P γ ^ t) x) π ≤
      (1 - α) ^ m +
        (1 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C) / subgeomRateInv 1 ψ (t / m) := by
  dsimp only
  let ψ : ℝ → ℝ := fun v ↦ δ * φ v
  let r : ℝ → ℝ := subgeomRateDeriv ψ
  let R : ℝ := genInv φ (2 * K / (1 - δ))
  let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
  have hpow_inv : (kernelAt P γ ^ t) ∘ₘ π = π := by
    induction t with
    | zero =>
      rw [pow_zero, Kernel.one_def]
      ext A hA
      rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply' _ _ _ hA]
      simp [Kernel.id_apply, lintegral_indicator_one hA]
    | succ t ih =>
      have hp : kernelAt P γ ^ (t + 1) = (kernelAt P γ ^ t) ∘ₖ kernelAt P γ := by
        simpa only [pow_one] using Kernel.pow_add (kernelAt P γ) t 1
      rw [hp, ← Measure.comp_assoc, hinv γ, ih]
  conv_lhs => rw [← hpow_inv, probTVDist_comm]
  refine (probTVDist_comp_le_integral_const (kernelAt P γ ^ t) π ((kernelAt P γ ^ t) x)).trans ?_
  have hmeas_lhs :
      Measurable (fun y : X ↦ probTVDist ((kernelAt P γ ^ t) y) ((kernelAt P γ ^ t) x)) :=
    measurable_probTVDist_kernel (kernelAt P γ ^ t) (Kernel.const X ((kernelAt P γ ^ t) x))
  have hint_lhs :
      Integrable (fun y : X ↦ probTVDist ((kernelAt P γ ^ t) y) ((kernelAt P γ ^ t) x)) π :=
    Integrable.of_bound hmeas_lhs.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (probTVDist_nonneg _ _)]; exact probTVDist_le_one _ _)
  have hint_rhs : Integrable (fun y : X ↦ (1 - α) ^ m +
      (1 + (r 1 / r 0) * (V x + V y) + C) / subgeomRateInv 1 ψ (t / m)) π :=
    Integrable.add (integrable_const _) (Integrable.div_const
      (Integrable.add (Integrable.add (integrable_const _)
        (Integrable.const_mul (Integrable.add (integrable_const _) hV_int) _))
        (integrable_const _)) _)
  refine (integral_mono hint_lhs hint_rhs fun y ↦ ?_).trans_eq ?_
  · rw [probTVDist_comm]; exact probTVDist_kernelAt_pow_le_of_drift P hdrift hδ hcontr γ x y hm t
  · have hiV : Integrable (fun y ↦ V x + V y) π := (integrable_const _).add hV_int
    have hi1 : Integrable (fun y ↦ 1 + (r 1 / r 0) * (V x + V y)) π :=
      (integrable_const _).add (hiV.const_mul _)
    have hi2 : Integrable (fun y ↦ (1 + (r 1 / r 0) * (V x + V y) + C) /
        subgeomRateInv 1 ψ (t / m)) π := (hi1.add (integrable_const _)).div_const _
    rw [integral_add (integrable_const _) hi2, integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_div, integral_add hi1 (integrable_const _),
      integral_add (integrable_const _) (hiV.const_mul _),
      integral_const_mul, integral_add (integrable_const _) hV_int,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul]

end FixedParamCoupling

/-! ### 4. Main Quantitative Subgeometric Upper Bound -/

section MainTheorem

/-- **Uniform fixed-parameter subgeometric upper bound with optimal `m_t`**: choosing
`m_t = ⌈-log (H_{1, δφ}⁻¹(t)) / log (1 - α)⌉` (clamped at `1` if `t = 0`), for every `γ : Y`,
`x : X`, and `t : ℕ`,
`probTVDist ((kernelAt P γ ^ t) x) π ≤ (2 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C) /
  subgeomRateInv 1 (fun v ↦ δ * φ v)
    (t / (-Real.log (subgeomRateInv 1 (fun v ↦ δ * φ v) t) / Real.log (1 - α) + 1))`. -/
theorem theorem_adapt_ub_uniform {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ γ : Y, (kernelAt P γ) ∘ₘ π = π) {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) (hV_int : Integrable V π)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hcontr : IsSimulLocallyContracting P
      {p : X × X | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))} α)
    (γ : Y) (x : X) (t : ℕ) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let R : ℝ := genInv φ (2 * K / (1 - δ))
    let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
    probTVDist ((kernelAt P γ ^ t) x) π ≤
      (2 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C) /
        subgeomRateInv 1 ψ
          ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1)) := by
  dsimp only
  let ψ : ℝ → ℝ := fun v ↦ δ * φ v
  let r : ℝ → ℝ := subgeomRateDeriv ψ
  let R : ℝ := genInv φ (2 * K / (1 - δ))
  let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1
  have hposψ : ∀ v > 0, 0 < ψ v :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2
  have hHt_ge1 : 1 ≤ subgeomRateInv 1 ψ t :=
    le_subgeomRateInv one_pos hconcψ hposψ (t : ℝ)
  have hHt_pos : 0 < subgeomRateInv 1 ψ t := lt_of_lt_of_le zero_lt_one hHt_ge1
  have hlogHt_nonneg : 0 ≤ Real.log (subgeomRateInv 1 ψ t) := Real.log_nonneg hHt_ge1
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hcontr.1.2
  have h1mα_lt : 1 - α < 1 := sub_lt_self 1 hcontr.1.1
  have hlog1mα_neg : Real.log (1 - α) < 0 := Real.log_neg h1mα_pos h1mα_lt
  let q : ℝ := Real.log (subgeomRateInv 1 ψ t) / (-Real.log (1 - α))
  have hq_nonneg : 0 ≤ q := div_nonneg hlogHt_nonneg (neg_pos.mpr hlog1mα_neg).le
  have hq_eq : -Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) = q := by
    simp [q, div_neg, neg_div]
  let m : ℕ := max 1 ⌈q⌉₊
  have hm_ge1 : 1 ≤ m := le_max_left 1 _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge1
  have hm_ge_q : q ≤ m := (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hm_le_q1 : (m : ℝ) ≤ q + 1 := by
    rcases le_total 1 ⌈q⌉₊ with h1 | h1
    · have : m = ⌈q⌉₊ := max_eq_right h1
      rw [this]; exact (Nat.ceil_lt_add_one hq_nonneg).le
    · have : m = 1 := max_eq_left h1
      rw [this, Nat.cast_one]; linarith
  have hpow_le : (1 - α) ^ m ≤ 1 / subgeomRateInv 1 ψ t := by
    have hlog_le : (m : ℝ) * Real.log (1 - α) ≤ -Real.log (subgeomRateInv 1 ψ t) := by
      have := mul_le_mul_of_nonpos_right hm_ge_q hlog1mα_neg.le
      rwa [show q * Real.log (1 - α) = -Real.log (subgeomRateInv 1 ψ t) by
        dsimp [q]; field_simp [hlog1mα_neg.ne]] at this
    rw [← Real.log_rpow h1mα_pos, Real.rpow_natCast, ← Real.log_inv] at hlog_le
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (pow_pos h1mα_pos m), Real.exp_log (inv_pos.mpr hHt_pos), inv_eq_one_div]
      at hexp
  have ht_den_le : (t : ℝ) / (q + 1) ≤ (t : ℝ) / m :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg t) hm_pos hm_le_q1
  have hHden_le : subgeomRateInv 1 ψ ((t : ℝ) / (q + 1)) ≤ subgeomRateInv 1 ψ ((t : ℝ) / m) :=
    monotone_subgeomRateInv one_pos hconcψ hposψ ht_den_le
  have hHden_pos : 0 < subgeomRateInv 1 ψ ((t : ℝ) / (q + 1)) :=
    subgeomRateInv_pos one_pos hconcψ hposψ _
  have hHm_le_Ht : subgeomRateInv 1 ψ ((t : ℝ) / m) ≤ subgeomRateInv 1 ψ t :=
    monotone_subgeomRateInv one_pos hconcψ hposψ
      (div_le_self (Nat.cast_nonneg t) (Nat.one_le_cast.mpr hm_ge1))
  have h1mα_inv : 1 / subgeomRateInv 1 ψ t ≤ 1 / subgeomRateInv 1 ψ ((t : ℝ) / (q + 1)) :=
    one_div_le_one_div_of_le hHden_pos (hHden_le.trans hHm_le_Ht)
  have hnum_nonneg : 0 ≤ 1 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C := by
    have hVpi : 0 ≤ ∫ y, V y ∂π := integral_nonneg fun y ↦ le_trans zero_le_one (hdrift.one_le_V y)
    have hVx : 0 ≤ V x := le_trans zero_le_one (hdrift.one_le_V x)
    have hr : 0 ≤ r 1 / r 0 := div_nonneg (subgeomRateDeriv_pos hconcψ hposψ 1).le
      (subgeomRateDeriv_pos hconcψ hposψ 0).le
    have hR : 0 ≤ R :=
      genInv_nonneg (nonempty_genInv_set_of_tendsto_atTop hdrift.tendsto_phi_atTop _)
    have hC : 0 ≤ C := mul_nonneg hr (add_nonneg hR (mul_nonneg (by linarith [hdrift.K_nonneg]) hr))
    nlinarith
  have hsecond := div_le_div_of_nonneg_left hnum_nonneg hHden_pos hHden_le
  have hmain := probTVDist_kernelAt_pow_invariant_le P π hinv hdrift hV_int hδ hcontr γ x hm_ge1 t
  rw [hq_eq]
  calc probTVDist ((kernelAt P γ ^ t) x) π
      ≤ (1 - α) ^ m + (1 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C) /
          subgeomRateInv 1 ψ ((t : ℝ) / m) := hmain
    _ ≤ 1 / subgeomRateInv 1 ψ ((t : ℝ) / (q + 1)) +
          (1 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C) /
            subgeomRateInv 1 ψ ((t : ℝ) / (q + 1)) :=
        add_le_add (hpow_le.trans h1mα_inv) hsecond
    _ = (2 + (r 1 / r 0) * (V x + ∫ y, V y ∂π) + C) /
          subgeomRateInv 1 ψ ((t : ℝ) / (q + 1)) := by ring

/-- **Witness-form quantitative subgeometric upper bound for adaptive MCMC**: given a concrete
diminishing-adaptation witness `(s_ε, B_ε)` for `ε ∈ (0, 1)`, for every `t : ℕ`, setting
`T = s_ε + invDecayStep G (t ^ 2 / ε)` gives the explicit total variation upper bound. -/
theorem theorem_adapt_ub_of_witness {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ γ : Y, (kernelAt P γ) ∘ₘ π = π) {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) (hV_int : Integrable V π)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hcontr : IsSimulLocallyContracting P
      {p : X × X | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))} α)
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) {G : ℕ → ℝ}
    (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G) (hG_zero : Tendsto G atTop (𝓝 0))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {s_ε : ℕ} {B_ε : Set (ℕ → Y × X)}
    (hB_prob : 1 - ε ≤ (adaptiveLaw P Q γ₀ x₀).real B_ε)
    (hB_da : ∀ ω ∈ B_ε, ∀ (x : X) (t : ℕ), s_ε ≤ t →
      probTVDist (P (paramCoord (t + 1) ω, x)) (P (paramCoord t ω, x)) ≤ G t)
    (t : ℕ) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let R : ℝ := genInv φ (2 * K / (1 - δ))
    let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
    let T : ℕ := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
    probTVDist (adaptiveMarginal P Q γ₀ x₀ (T + t)) π ≤
      (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + K * T) + C) /
        subgeomRateInv 1 ψ
          ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1)) + 2 * ε := by
  dsimp only
  let ψ : ℝ → ℝ := fun v ↦ δ * φ v
  let r : ℝ → ℝ := subgeomRateDeriv ψ
  let R : ℝ := genInv φ (2 * K / (1 - δ))
  let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
  let T : ℕ := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1
  have hposψ : ∀ v > 0, 0 < ψ v :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2
  let D : ℝ := subgeomRateInv 1 ψ
    ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1))
  have hD_pos : 0 < D := subgeomRateInv_pos one_pos hconcψ hposψ _
  have htri := probTVDist_triangle (adaptiveMarginal P Q γ₀ x₀ (T + t))
    (adaptiveMarginal P (frozenAdaptationPlan Q T) γ₀ x₀ (T + t)) π
  have hfreeze := probTVDist_adaptiveMarginal_frozenAdaptationPlan_sub_le P Q γ₀ x₀
    hG_pos hG_anti hG_zero hε hB_prob hB_da t
  have hpost := probTVDist_adaptiveMarginal_frozenAdaptationPlan_le P Q γ₀ x₀ π T t
  let μ := adaptiveLaw P Q γ₀ x₀
  have hmeas_lhs : Measurable (fun ω : ℕ → Y × X ↦
      probTVDist ((kernelAt P (paramCoord T ω) ^ t) (stateCoord T ω)) π) := by
    simpa only [Kernel.comap_apply, iterSliceKernel_apply, Kernel.const_apply] using
      measurable_probTVDist_kernel
        ((iterSliceKernel P t).comap (fun ω ↦ (paramCoord T ω, stateCoord T ω))
          ((measurable_paramCoord T).prodMk (measurable_stateCoord T)))
        (Kernel.const _ π)
  have hint_lhs : Integrable (fun ω : ℕ → Y × X ↦
      probTVDist ((kernelAt P (paramCoord T ω) ^ t) (stateCoord T ω)) π) μ :=
    Integrable.of_bound hmeas_lhs.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (probTVDist_nonneg _ _)]; exact probTVDist_le_one _ _)
  obtain ⟨hVT_int, hVT_le⟩ := integral_V_stateCoord_le P Q γ₀ x₀ hdrift T
  have hint_rhs : Integrable (fun ω : ℕ → Y × X ↦
      (2 + (r 1 / r 0) * (V (stateCoord T ω) + ∫ y, V y ∂π) + C) / D) μ :=
    Integrable.div_const (Integrable.add (Integrable.add (integrable_const _)
      (Integrable.const_mul (hVT_int.add (integrable_const _)) _)) (integrable_const _)) D
  have hpost_int : ∫ ω, probTVDist ((kernelAt P (paramCoord T ω) ^ t) (stateCoord T ω)) π ∂μ ≤
      (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + K * T) + C) / D := by
    refine (integral_mono hint_lhs hint_rhs fun ω ↦
      theorem_adapt_ub_uniform P π hinv hdrift hV_int hδ hcontr (paramCoord T ω)
        (stateCoord T ω) t).trans ?_
    have heq_int : ∫ ω, (2 + (r 1 / r 0) * (V (stateCoord T ω) + ∫ y, V y ∂π) + C) / D ∂μ =
        (2 + (r 1 / r 0) * ((∫ ω, V (stateCoord T ω) ∂μ) + ∫ y, V y ∂π) + C) / D := by
      have hiV : Integrable (fun ω ↦ V (stateCoord T ω) + ∫ y, V y ∂π) μ :=
        hVT_int.add (integrable_const _)
      have hi1 : Integrable (fun ω ↦ 2 + (r 1 / r 0) * (V (stateCoord T ω) + ∫ y, V y ∂π)) μ :=
        (integrable_const _).add (hiV.const_mul _)
      rw [integral_div, integral_add hi1 (integrable_const _),
        integral_add (integrable_const _) (hiV.const_mul _),
        integral_const_mul, integral_add hVT_int (integrable_const _),
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [heq_int]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    have hr_nonneg : 0 ≤ r 1 / r 0 := div_nonneg (subgeomRateDeriv_pos hconcψ hposψ 1).le
      (subgeomRateDeriv_pos hconcψ hposψ 0).le
    have hm_le := mul_le_mul_of_nonneg_left
      (by linarith [hVT_le] : (∫ ω, V (stateCoord T ω) ∂μ) + ∫ y, V y ∂π ≤
        V x₀ + (∫ y, V y ∂π) + K * T) hr_nonneg
    linarith
  linarith

/-- **Subgeometric convergence upper bound for adaptive MCMC**: under invariance, simultaneous
subgeometric drift with `π`-integrable `V`, simultaneous local contraction on
`{p | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))}`, and quantitative diminishing adaptation
`IsQuantDiminishingAdaptive P Q γ₀ x₀ G`, for every `ε ∈ (0, 1)` there exists `s_ε : ℕ` such
that for every `t : ℕ`, with `T = s_ε + invDecayStep G (t ^ 2 / ε)`,
`probTVDist (adaptiveMarginal P Q γ₀ x₀ (T + t)) π ≤
  (2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂π + K * T) + C) /
    subgeomRateInv 1 ψ (t / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1)) + 2 * ε`. -/
theorem theorem_adapt_ub {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ γ : Y, (kernelAt P γ) ∘ₘ π = π) {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) (hV_int : Integrable V π)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hcontr : IsSimulLocallyContracting P
      {p : X × X | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))} α)
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) {G : ℕ → ℝ}
    (hda : IsQuantDiminishingAdaptive P Q γ₀ x₀ G) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    let r : ℝ → ℝ := subgeomRateDeriv ψ
    let R : ℝ := genInv φ (2 * K / (1 - δ))
    let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
    ∃ s_ε : ℕ, ∀ t : ℕ,
      let T : ℕ := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
      probTVDist (adaptiveMarginal P Q γ₀ x₀ (T + t)) π ≤
        (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + K * T) + C) /
          subgeomRateInv 1 ψ
            ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1)) + 2 * ε := by
  obtain ⟨hG_pos, hG_anti, hG_zero, hB⟩ := hda
  obtain ⟨s_ε, _, _, hB_prob, hB_da⟩ := hB ε hε
  exact ⟨s_ε, fun t ↦ theorem_adapt_ub_of_witness P π hinv hdrift hV_int hδ hcontr Q γ₀ x₀
    hG_pos hG_anti hG_zero hε hB_prob hB_da t⟩

/-- **Two-sided total-variation sandwich bound for adaptive MCMC**: combining `theorem_adapt_ub`
with `probTVDist_adaptiveMarginal_ge`, if in addition `V` satisfies
`C₀ * r ^ (-κ) ≤ π.real {x | r ≤ V x}` for `r ≥ 1` and `(P_γ V^(2κ))(x) - V(x)^(2κ) ≤ φ(V(x)^(2κ))`,
there exist constants `M_lo, M_hi > 0` such that for every `ε ∈ (0, 1)` there exists `s_ε : ℕ` with
both lower and upper subgeometric bounds holding at `T_{ε, t} + t` for all `t : ℕ`. -/
theorem probTVDist_sandwich_of_adapt_ub {Y X : Type*} [MeasurableSpace Y]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ γ : Y, (kernelAt P γ) ∘ₘ π = π) {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) (hV_int : Integrable V π)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hcontr : IsSimulLocallyContracting P
      {p : X × X | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))} α)
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) {G : ℕ → ℝ}
    (hda : IsQuantDiminishingAdaptive P Q γ₀ x₀ G)
    {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ)
    (htail : ∀ r ≥ 1, C₀ * r ^ (-κ) ≤ π.real {x | r ≤ V x})
    (hgrowth : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ V y ^ (2 * κ)) (P (γ, x)) ∧
        ∫ y, V y ^ (2 * κ) ∂P (γ, x) - V x ^ (2 * κ) ≤ φ (V x ^ (2 * κ))) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    ∃ M_lo > 0, ∃ M_hi > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ s_ε : ℕ, ∀ t : ℕ,
      let T : ℕ := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
      M_lo / subgeomRateInv (V x₀ ^ (2 * κ)) φ (T + t) ≤
          probTVDist (adaptiveMarginal P Q γ₀ x₀ (T + t)) π ∧
        probTVDist (adaptiveMarginal P Q γ₀ x₀ (T + t)) π ≤
          (M_hi * T) /
            subgeomRateInv 1 ψ
              ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1)) + 2 * ε := by
  dsimp only
  let ψ : ℝ → ℝ := fun v ↦ δ * φ v
  let r : ℝ → ℝ := subgeomRateDeriv ψ
  let R : ℝ := genInv φ (2 * K / (1 - δ))
  let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
  have hC₀_le : C₀ ≤ 1 := by
    calc C₀ = C₀ * (1 : ℝ) ^ (-κ) := by simp
      _ ≤ π.real {x | (1 : ℝ) ≤ V x} := htail 1 le_rfl
      _ ≤ π.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hκ2 : κ < 2 * κ := by linarith
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1
  have hposψ : ∀ v > 0, 0 < ψ v :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2
  have hr_div_pos : 0 < r 1 / r 0 :=
    div_pos (subgeomRateDeriv_pos hconcψ hposψ 1) (subgeomRateDeriv_pos hconcψ hposψ 0)
  have hVint_nonneg : 0 ≤ ∫ y, V y ∂π :=
    integral_nonneg fun y ↦ (zero_le_one : (0 : ℝ) ≤ 1).trans (hdrift.one_le_V y)
  have hR_nonneg : 0 ≤ R :=
    genInv_nonneg (nonempty_genInv_set_of_tendsto_atTop hdrift.2.2.2.2.2.1 _)
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg hr_div_pos.le (add_nonneg hR_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hdrift.K_nonneg) hr_div_pos.le))
  let M_hi : ℝ := 2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + K) + C
  have hM_hi_pos : 0 < M_hi := by
    have hVx : 0 ≤ V x₀ := (zero_le_one : (0 : ℝ) ≤ 1).trans (hdrift.one_le_V x₀)
    have hmid : 0 ≤ (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + K) :=
      mul_nonneg hr_div_pos.le (add_nonneg (add_nonneg hVx hVint_nonneg) hdrift.K_nonneg)
    linarith
  refine ⟨lowerBoundConst C₀ κ (2 * κ), lowerBoundConst_pos hC₀ hκ hκ2, M_hi, hM_hi_pos, ?_⟩
  intro ε hε
  obtain ⟨hG_pos, hG_anti, hG_zero, hB⟩ := hda
  obtain ⟨s₀, B_ε, _, hB_prob, hB_da⟩ := hB ε hε
  refine ⟨s₀ + 1, fun t ↦ ?_⟩
  let T : ℕ := (s₀ + 1) + invDecayStep G ((t : ℝ) ^ 2 / ε)
  have hB_da' : ∀ ω ∈ B_ε, ∀ (x : X) (k : ℕ), s₀ + 1 ≤ k →
      probTVDist (P (paramCoord (k + 1) ω, x)) (P (paramCoord k ω, x)) ≤ G k :=
    fun ω hω x k hk ↦ hB_da ω hω x k (Nat.le_of_succ_le hk)
  refine ⟨?_, ?_⟩
  · have hlb := probTVDist_adaptiveMarginal_ge P π hdrift.measurable_V hdrift.one_le_V
      ⟨hC₀, hC₀_le⟩ hκ hκ2 htail hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos hgrowth Q γ₀ x₀ (T + t)
    have hexp : κ / (2 * κ - κ) = 1 := by
      rw [show 2 * κ - κ = κ by ring, div_self hκ.ne']
    rw [hexp, Real.rpow_one, Nat.cast_add] at hlb
    exact hlb
  · have hub := theorem_adapt_ub_of_witness P π hinv hdrift hV_int hδ hcontr Q γ₀ x₀
      hG_pos hG_anti hG_zero hε hB_prob hB_da' t
    refine hub.trans ?_
    have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    have hden_pos : 0 < subgeomRateInv 1 ψ
        ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1)) :=
      subgeomRateInv_pos zero_lt_one hconcψ hposψ _
    have hnum_le : 2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + K * (T : ℝ)) + C ≤ M_hi * (T : ℝ) := by
      have hVx : 0 ≤ V x₀ := (zero_le_one : (0 : ℝ) ≤ 1).trans (hdrift.one_le_V x₀)
      have hconst_nn : 0 ≤ 2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂π) + C := by positivity
      calc 2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + K * (T : ℝ)) + C
          = (2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂π) + C) * 1 + (r 1 / r 0) * K * (T : ℝ) := by ring
        _ ≤ (2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂π) + C) * (T : ℝ) +
              (r 1 / r 0) * K * (T : ℝ) := by gcongr
        _ = M_hi * (T : ℝ) := by dsimp [M_hi]; ring
    gcongr

/-- **Two-sided bounded-Wasserstein sandwich bound for adaptive MCMC**: combining
`theorem_adapt_ub`, `boundedWassersteinDist_le_probTVDist`, and
`boundedWassersteinDist_sInf_ge_of_target_tails` when `log ∘ V` is Lipschitz continuous. -/
theorem boundedWassersteinDist_sandwich_of_adapt_ub {Y X : Type*} [MeasurableSpace Y]
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ γ : Y, (kernelAt P γ) ∘ₘ π = π) {V : X → ℝ} {φ : ℝ → ℝ} {K : ℝ}
    (hdrift : HasSimulSubgeomDrift P V φ K) (hV_int : Integrable V π)
    (hV_lip : ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ Real.log (V x)))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hcontr : IsSimulLocallyContracting P
      {p : X × X | V p.1 + V p.2 ≤ genInv φ (2 * K / (1 - δ))} α)
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) {G : ℕ → ℝ}
    (hda : IsQuantDiminishingAdaptive P Q γ₀ x₀ G)
    {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ)
    (htail : ∀ r ≥ 1, C₀ * r ^ (-κ) ≤ π.real {x | r ≤ V x})
    (hgrowth : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ V y ^ (2 * κ)) (P (γ, x)) ∧
        ∫ y, V y ^ (2 * κ) ∂P (γ, x) - V x ^ (2 * κ) ≤ φ (V x ^ (2 * κ))) :
    let ψ : ℝ → ℝ := fun v ↦ δ * φ v
    ∃ M_lo > 0, ∃ M_hi > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ s_ε : ℕ, ∀ t : ℕ,
      let T : ℕ := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
      M_lo / subgeomRateInv (V x₀ ^ (2 * κ)) φ (T + t) ≤
          boundedWassersteinDist (adaptiveMarginal P Q γ₀ x₀ (T + t)) π ∧
        boundedWassersteinDist (adaptiveMarginal P Q γ₀ x₀ (T + t)) π ≤
          (M_hi * T) /
            subgeomRateInv 1 ψ
              ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α) + 1)) + 2 * ε := by
  dsimp only
  have hC₀_le : C₀ ≤ 1 := by
    calc C₀ = C₀ * (1 : ℝ) ^ (-κ) := by simp
      _ ≤ π.real {x | (1 : ℝ) ≤ V x} := htail 1 le_rfl
      _ ≤ π.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hκ2 : κ < 2 * κ := by linarith
  obtain ⟨M_w, hM_w_pos, hlb_all⟩ := boundedWassersteinDist_sInf_ge_of_target_tails P π
    hdrift.one_le_V hV_lip ⟨hC₀, hC₀_le⟩ hκ hκ2 htail hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos
    hgrowth γ₀ x₀
  obtain ⟨_, -, M_hi, hM_hi_pos, htv_sand⟩ := probTVDist_sandwich_of_adapt_ub P π hinv hdrift
    hV_int hδ hcontr Q γ₀ x₀ hda hC₀ hκ htail hgrowth
  refine ⟨M_w, hM_w_pos, M_hi, hM_hi_pos, fun ε hε ↦ ?_⟩
  obtain ⟨s_ε, hs_ε⟩ := htv_sand ε hε
  refine ⟨s_ε, fun t ↦ ?_⟩
  let T : ℕ := s_ε + invDecayStep G ((t : ℝ) ^ 2 / ε)
  refine ⟨?_, (boundedWassersteinDist_le_probTVDist _ _).trans (hs_ε t).2⟩
  have hlb := hlb_all (T + t)
  have hexp : κ / (2 * κ - κ) = 1 := by
    rw [show 2 * κ - κ = κ by ring, div_self hκ.ne']
  rw [hexp, Real.rpow_one, Nat.cast_add] at hlb
  have hbdd : BddBelow ((fun Q' : AdaptationPlan Y X ↦
      boundedWassersteinDist (adaptiveMarginal P Q' γ₀ x₀ (T + t)) π) '' univ) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact boundedWassersteinDist_nonneg _ _⟩
  exact hlb.trans (csInf_le hbdd (mem_image_of_mem _ (mem_univ Q)))

end MainTheorem

end Papers.arxiv_2411_17084
