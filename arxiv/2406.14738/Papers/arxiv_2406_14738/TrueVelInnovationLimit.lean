module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v2),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Papers.arxiv_2406_14738.LinearOUSolutions

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# General-Drift Discrete True-Velocity Innovation Limit (Eq. 16)

This module proves the general ($\theta_\ast \in \mathbb{R}$, arbitrary initial velocity $U_0$,
arbitrary continuous parameter path $\theta : [0, T] \to \mathbb{R}$) martingale decomposition,
expectation limit, $L^1(P)$ stochastic-integral convergence, and martingale characterization of the
discrete true-velocity SGD sum (Section 2, Eqs. (15)–(16)) of Jan Albrecht and Sebastian Reich,
*Parameter estimation for partially observed second-order diffusion processes*
(`arXiv:2406.14738v2`).

## Main declarations

* `Papers.arxiv_2406_14738.trueVelSGDMartSum`, `Papers.arxiv_2406_14738.trueVelSGDDriftSum`,
  `Papers.arxiv_2406_14738.IsLinearOU.trueVelSGDSum_eq_mart_add_drift`,
  `Papers.arxiv_2406_14738.trueVelSGDMartSum_condExp_succ`: discrete martingale-plus-drift
  decomposition for general `IsLinearOU θ_star σ`.
* `Papers.arxiv_2406_14738.IsLinearOU.tendsto_integral_trueVelSGDSum_general`: convergence of the
  discrete true-velocity SGD expectation to $\int_0^T (\theta_s - \theta_\ast)\mathbb{E}[U_s^2]ds$.
* `Papers.arxiv_2406_14738.IsLinearOU.tendsto_trueVelSGDSum_L1`,
  `Papers.arxiv_2406_14738.IsLinearOU.martingale_limit_trueVelSGDSum_iff`,
  `Papers.arxiv_2406_14738.exists_wiener_martingale_limit_trueVelSGDSum_witness`: full $L^1(P)$
  convergence of `trueVelSGDSum` to `weightedInnovationIntegral`, full `Martingale` iff
  characterization $\theta_s = \theta_\ast$ on $[0, T]$, and canonical Wiener-space witness.

## Source correspondence

* `draft_v1.tex`, Section 2, Eq. (15) (line 155) & Eq. (16) (line 160).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators Real

namespace Papers.arxiv_2406_14738

section TrueVelInnovationLimit

private lemma integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ae_fst_mem_Ioc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (a b : ℝ) :
    ∀ᵐ p : ℝ × Ω ∂((volume.restrict (Ioc a b)).prod P), p.1 ∈ Ioc a b := by
  change ((volume.restrict (Ioc a b)).prod P) {p : ℝ × Ω | p.1 ∈ Ioc a b}ᶜ = 0
  rw [show {p : ℝ × Ω | p.1 ∈ Ioc a b}ᶜ = (Ioc a b)ᶜ ×ˢ (univ : Set Ω) by ext ⟨_, _⟩; simp,
    Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
    measure_empty, zero_mul]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Martingale part of the discrete true-velocity SGD sum `trueVelSGDSum` for a general linear
Ornstein–Uhlenbeck process `IsLinearOU θ_star σ`. -/
noncomputable def trueVelSGDMartSum (B : ℝ≥0 → Ω → ℝ) (U : ℝ → Ω → ℝ) (θ : ℕ → ℝ)
    (σ τ : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range N, Real.sqrt σ * (1 + θ n * τ / 2) * U (sampleTime τ n) ω *
    (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)

/-- Definitional expansion of `trueVelSGDMartSum`. -/
theorem trueVelSGDMartSum_def (B : ℝ≥0 → Ω → ℝ) (U : ℝ → Ω → ℝ) (θ : ℕ → ℝ)
    (σ τ : ℝ) (N : ℕ) (ω : Ω) :
    trueVelSGDMartSum B U θ σ τ N ω = ∑ n ∈ Finset.range N,
      Real.sqrt σ * (1 + θ n * τ / 2) * U (sampleTime τ n) ω *
        (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω) := by rfl

/-- Drift part of the discrete true-velocity SGD sum `trueVelSGDSum` for a general linear
Ornstein–Uhlenbeck process `IsLinearOU θ_star σ`. -/
noncomputable def trueVelSGDDriftSum (U : ℝ → Ω → ℝ) (θ : ℕ → ℝ) (θ_star τ : ℝ)
    (N : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range N, U (sampleTime τ n) ω *
    (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) + (θ n / 2) *
      (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) +
        2 * U (sampleTime τ n) ω) * τ)

/-- Definitional expansion of `trueVelSGDDriftSum`. -/
theorem trueVelSGDDriftSum_def (U : ℝ → Ω → ℝ) (θ : ℕ → ℝ) (θ_star τ : ℝ)
    (N : ℕ) (ω : Ω) :
    trueVelSGDDriftSum U θ θ_star τ N ω = ∑ n ∈ Finset.range N, U (sampleTime τ n) ω *
      (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) + (θ n / 2) *
        (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) +
          2 * U (sampleTime τ n) ω) * τ) := by rfl

/-- Exact pathwise martingale-plus-drift decomposition of `trueVelSGDSum` for any
$\theta_\ast \in \mathbb{R}$, any initial velocity $U_0$, and any parameter sequence
$\theta : \mathbb{N} \to \mathbb{R}$. -/
theorem IsLinearOU.trueVelSGDSum_eq_mart_add_drift {θ_star σ τ : ℝ} (hτ : 0 ≤ τ)
    {B : ℝ≥0 → Ω → ℝ} {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (θ : ℕ → ℝ) (N : ℕ) (ω : Ω) :
    trueVelSGDSum (U · ω) θ τ N =
      trueVelSGDMartSum B U θ σ τ N ω + trueVelSGDDriftSum U θ θ_star τ N ω := by
  rw [trueVelSGDSum_def, trueVelSGDMartSum, trueVelSGDDriftSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hs0 : 0 ≤ sampleTime τ n := sampleTime_nonneg hτ (Nat.cast_nonneg n)
  have hst : sampleTime τ n ≤ sampleTime τ (n + 1) := by
    rw [sampleTime_def, sampleTime_def]; push_cast; nlinarith
  have hincr := ((isLinearOU_def _ _ _ _ _).mp hOU ω _ _ hs0 hst).2
  rw [hW, hW, ← gridTime_def, ← gridTime_def] at hincr
  have hU1 : U (sampleTime τ (n + 1)) ω = U (sampleTime τ n) ω +
      (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) +
        Real.sqrt σ * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)) := by linarith
  rw [hU1]; ring

private lemma condExp_mul_brownian_incr_eq_zero {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ} (hYs : StronglyMeasurable[ℱ s] Y)
    (hYm : MemLp Y 2 P) :
    Integrable (fun ω ↦ Y ω * (B t ω - B s ω)) P ∧
      P[fun ω ↦ Y ω * (B t ω - B s ω) | ℱ s] =ᵐ[P] 0 := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hBt : MemLp (B t) 2 P := hB.toIsPreBrownianReal.memLp_eval t (p := 2) (by simp)
  have hBs : MemLp (B s) 2 P := hB.toIsPreBrownianReal.memLp_eval s (p := 2) (by simp)
  have hBdiff : MemLp (fun ω ↦ B t ω - B s ω) 2 P := hBt.sub hBs
  have hint : Integrable (fun ω ↦ Y ω * (B t ω - B s ω)) P := hYm.integrable_mul hBdiff
  refine ⟨hint, ?_⟩
  have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hYs hint
    (hBdiff.integrable one_le_two)
  have hceB : P[fun ω ↦ B t ω - B s ω | ℱ s] =ᵐ[P] 0 := by
    have hsub := MeasureTheory.condExp_sub (m := ℱ s) (hB.integrable_eval t) (hB.integrable_eval s)
    have hmt := hB.martingale.condExp_ae_eq hst
    have hcs := condExp_of_stronglyMeasurable (ℱ.le s) (hB.adapted s).stronglyMeasurable
      (hB.integrable_eval s)
    filter_upwards [hsub, hmt] with ω h1 h2
    change (P[fun ω' ↦ B t ω' - B s ω' | ℱ s]) ω = P[B t | ℱ s] ω - P[B s | ℱ s] ω at h1
    change P[B t | ℱ s] ω = B s ω at h2
    have h3 : P[B s | ℱ s] ω = B s ω := congr_fun hcs ω
    simp only [Pi.zero_apply]
    linarith
  filter_upwards [hpull, hceB] with ω h1 h2
  change (P[fun ω' ↦ Y ω' * (B t ω' - B s ω') | ℱ s]) ω = _ at h1
  change (P[fun ω' ↦ B t ω' - B s ω' | ℱ s]) ω = 0 at h2
  simp only [Pi.mul_apply, Pi.zero_apply] at h1 ⊢
  rw [h1, h2, mul_zero]

/-- Each increment of `trueVelSGDMartSum` has zero conditional expectation given `ℱ (gridTime τ n)`,
and the full sum `trueVelSGDMartSum` is integrable with zero expectation. -/
theorem trueVelSGDMartSum_condExp_succ {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    {τ : ℝ} (hτ : 0 ≤ τ) (σ : ℝ) (θ : ℕ → ℝ) {U : ℝ → Ω → ℝ} {N : ℕ}
    (hU_adapt : ∀ n < N, StronglyMeasurable[ℱ (gridTime τ n)] (U (sampleTime τ n)))
    (hU_mem : ∀ n < N, MemLp (U (sampleTime τ n)) 2 P) :
    (∀ n < N,
      P[fun ω ↦ Real.sqrt σ * (1 + θ n * τ / 2) * U (sampleTime τ n) ω *
          (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω) | ℱ (gridTime τ n)] =ᵐ[P] 0) ∧
      Integrable (trueVelSGDMartSum B U θ σ τ N) P ∧
      P[trueVelSGDMartSum B U θ σ τ N] = 0 := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hle (n : ℕ) : gridTime τ n ≤ gridTime τ (n + 1) := by
    rw [← NNReal.coe_le_coe, coe_gridTime hτ (Nat.cast_nonneg n),
      coe_gridTime hτ (by positivity)]
    push_cast; nlinarith
  have hterm (n : ℕ) (hn : n < N) :
      Integrable (fun ω ↦ Real.sqrt σ * (1 + θ n * τ / 2) * U (sampleTime τ n) ω *
        (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)) P ∧
      P[fun ω ↦ Real.sqrt σ * (1 + θ n * τ / 2) * U (sampleTime τ n) ω *
          (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω) | ℱ (gridTime τ n)] =ᵐ[P] 0 := by
    obtain ⟨hint0, hce0⟩ := condExp_mul_brownian_incr_eq_zero hB (hle n)
      (hU_adapt n hn) (hU_mem n hn)
    have heq : (fun ω ↦ Real.sqrt σ * (1 + θ n * τ / 2) * U (sampleTime τ n) ω *
        (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)) =
        (Real.sqrt σ * (1 + θ n * τ / 2)) •
          fun ω ↦ U (sampleTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω) := by
      ext ω; simp [smul_eq_mul, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [heq]; exact hint0.smul _
    · have hsmul := MeasureTheory.condExp_smul (μ := P) (Real.sqrt σ * (1 + θ n * τ / 2))
        (fun ω ↦ U (sampleTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω))
        (ℱ (gridTime τ n))
      rw [heq]
      filter_upwards [hsmul, hce0] with ω h1 h2
      change (P[(Real.sqrt σ * (1 + θ n * τ / 2)) • _ | ℱ (gridTime τ n)]) ω = _ at h1
      change (P[_ | ℱ (gridTime τ n)]) ω = 0 at h2
      rw [h1]; simp [Pi.smul_apply, smul_eq_mul, h2]
  refine ⟨fun n hn ↦ (hterm n hn).2, ?_, ?_⟩
  · change Integrable (fun ω ↦ ∑ n ∈ Finset.range N, Real.sqrt σ * (1 + θ n * τ / 2) *
        U (sampleTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)) P
    exact integrable_finset_sum _ fun n hn ↦ (hterm n (Finset.mem_range.mp hn)).1
  · change ∫ ω, ∑ n ∈ Finset.range N, Real.sqrt σ * (1 + θ n * τ / 2) *
        U (sampleTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω) ∂P = 0
    rw [integral_finsetSum _ fun n hn ↦ (hterm n (Finset.mem_range.mp hn)).1]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hce := (hterm n (Finset.mem_range.mp hn)).2
    rw [← MeasureTheory.integral_condExp (ℱ.le (gridTime τ n)), integral_congr_ae hce]
    simp

private lemma integrable_trueVelSGDDriftSum {P : Measure Ω} [IsProbabilityMeasure P]
    {θ_star T : ℝ} (hT : 0 < T) {U : ℝ → Ω → ℝ} (hUc : ∀ ω, Continuous (U · ω))
    (hU_mem : ∀ t ∈ Icc 0 T, MemLp (U t) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (θ : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hNT : (N : ℝ) * τ ≤ T) :
    Integrable (trueVelSGDDriftSum U θ θ_star τ N) P := by
  change Integrable (fun ω ↦ ∑ n ∈ Finset.range N, U (sampleTime τ n) ω *
    (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) +
      (θ n / 2) * (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) +
        2 * U (sampleTime τ n) ω) * τ)) P
  refine integrable_finset_sum _ fun n hn ↦ ?_
  have hn' : n < N := Finset.mem_range.mp hn
  have htn : sampleTime τ n ∈ Icc 0 T := by
    refine ⟨sampleTime_nonneg hτ.le (Nat.cast_nonneg n), ?_⟩
    rw [sampleTime_def]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.le) hτ.le) hNT
  have htn1 : sampleTime τ (n + 1) ≤ T := by
    rw [sampleTime_def]; push_cast
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hτ.le) hNT
  have hle_t : sampleTime τ n ≤ sampleTime τ (n + 1) := by
    rw [sampleTime_def, sampleTime_def]; push_cast; nlinarith
  have hUn : MemLp (U (sampleTime τ n)) 2 P := hU_mem _ htn
  have hI_mem : MemLp (fun ω ↦ ∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) 2 P :=
    memLp_intervalIntegral_U hT hUc (fun t ht ↦ (hU_mem t ht).aestronglyMeasurable) hU_int
      htn.1 hle_t htn1
  have hright : MemLp (fun ω ↦
      -θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) +
        (θ n / 2) *
          (-θ_star * (∫ r in sampleTime τ n..sampleTime τ (n + 1), U r ω) +
            2 * U (sampleTime τ n) ω) * τ) 2 P :=
    (hI_mem.const_mul _).add
      ((((hI_mem.const_mul _).add (hUn.const_mul _)).const_mul _).mul_const _)
  exact hUn.integrable_mul hright

private lemma integrable_drift_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {θ_star t T M_θ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {U : ℝ → Ω → ℝ}
    (hUc : ∀ ω, Continuous (U · ω)) (hU_mem : ∀ s ∈ Icc 0 T, MemLp (U s) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 T)) (hθ_bd : ∀ s ∈ Icc 0 T, |θ s| ≤ M_θ) :
    Integrable (fun p : ℝ × Ω ↦ (θ p.1 - θ_star) * (U p.1 p.2) ^ 2)
        ((volume.restrict (Ioc 0 t)).prod P) ∧
      Integrable (fun ω ↦ weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t) P := by
  have hT : 0 < T := lt_of_lt_of_le ht0 htT
  have hmeas_prod := aestronglyMeasurable_uncurry_Ioc hT hUc
    fun s hs ↦ (hU_mem s hs).aestronglyMeasurable
  have hInt_t : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2)
      ((volume.restrict (Ioc 0 t)).prod P) :=
    hU_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl) le_rfl)
  have hθ_meas : AEStronglyMeasurable (fun s ↦ θ s - θ_star) (volume.restrict (Ioc 0 t)) :=
    ((hθ_cont.sub continuousOn_const).mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right htT))).aestronglyMeasurable measurableSet_Ioc
  have hm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ (θ p.1 - θ_star) * (U p.1 p.2) ^ 2)
      ((volume.restrict (Ioc 0 t)).prod P) :=
    (hθ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((hmeas_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl) le_rfl)).pow 2)
  have hprod_int : Integrable (fun p : ℝ × Ω ↦ (θ p.1 - θ_star) * (U p.1 p.2) ^ 2)
      ((volume.restrict (Ioc 0 t)).prod P) := by
    refine (hInt_t.const_mul (M_θ + |θ_star|)).mono' hm ?_
    filter_upwards [ae_fst_mem_Ioc P 0 t] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (U p.1 p.2))]
    have hsub : |θ p.1 - θ_star| ≤ M_θ + |θ_star| :=
      (abs_sub _ _).trans (add_le_add (hθ_bd p.1 ⟨hp.1.le, hp.2.trans htT⟩) le_rfl)
    exact mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
  refine ⟨hprod_int, ?_⟩
  simp_rw [weightedInnovationDrift_def, one_mul, intervalIntegral.integral_of_le ht0.le]
  exact hprod_int.swap.integral_prod_left.congr
    (ae_of_all _ fun ω ↦ setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp; ring)

private lemma integral_sq_vel_sub_le_pre {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {θ_star σ T M_U : ℝ} (hσ : 0 ≤ σ) (_hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T)
    (hUs_mem : MemLp (U s) 2 P) (hUr_mem : MemLp (U r) 2 P) :
    ∫ ω, (U r ω - U s ω) ^ 2 ∂P ≤ 2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * (r - s) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hBdiff_mem : MemLp (fun ω ↦ B r.toNNReal ω - B s.toNNReal ω) 2 P :=
    (hB.memLp_eval _ (p := 2) (by simp)).sub (hB.memLp_eval _ (p := 2) (by simp))
  have hBdiff_sq : ∫ ω, (B r.toNNReal ω - B s.toNNReal ω) ^ 2 ∂P = r - s := by
    simpa [Real.coe_toNNReal r (hs.trans hsr), Real.coe_toNNReal s hs] using
      hB.integral_sub_sq (Real.toNNReal_le_toNNReal hsr)
  have hInt_Ioc : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2)
      ((volume.restrict (Ioc s r)).prod P) :=
    hU_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc hs hr) le_rfl) le_rfl)
  have hpt : ∀ ω, (U r ω - U s ω) ^ 2 ≤ 2 * θ_star ^ 2 * (r - s) * (∫ u in s..r, (U u ω) ^ 2) +
      2 * σ * (B r.toNNReal ω - B s.toNNReal ω) ^ 2 := fun ω ↦ by
    have heq := ((isLinearOU_def _ _ _ _ _).mp hOU ω s r hs hsr).2
    rw [hW, hW] at heq
    have hcs := sq_intervalIntegral_le_of_continuous (hUc ω) hsr
    have hsq2 : (U r ω - U s ω) ^ 2 ≤ 2 * (θ_star * ∫ u in s..r, U u ω) ^ 2 +
        2 * (Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω)) ^ 2 := by
      have hsub : U r ω - U s ω =
          -(θ_star * ∫ u in s..r, U u ω) + Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω) := by
        linarith
      rw [hsub]; nlinarith [sq_nonneg (-(θ_star * ∫ u in s..r, U u ω) -
        Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω))]
    have ht1 : (θ_star * ∫ u in s..r, U u ω) ^ 2 ≤
        θ_star ^ 2 * (r - s) * ∫ u in s..r, (U u ω) ^ 2 := by
      rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have ht2 : (Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω)) ^ 2 =
        σ * (B r.toNNReal ω - B s.toNNReal ω) ^ 2 := by rw [mul_pow, Real.sq_sqrt hσ]
    linarith
  have hint_rhs1 : Integrable (fun ω ↦ 2 * θ_star ^ 2 * (r - s) * ∫ u in s..r, (U u ω) ^ 2) P := by
    simp_rw [intervalIntegral.integral_of_le hsr]; exact hInt_Ioc.integral_prod_right.const_mul _
  have hint_rhs2 : Integrable (fun ω ↦ 2 * σ * (B r.toNNReal ω - B s.toNNReal ω) ^ 2) P :=
    hBdiff_mem.integrable_sq.const_mul _
  have hle_int := MeasureTheory.integral_mono ((hUr_mem.sub hUs_mem).integrable_sq)
    (hint_rhs1.add hint_rhs2) hpt
  have hswap : ∫ ω, (∫ u in s..r, (U u ω) ^ 2) ∂P = ∫ u in s..r, (∫ ω, (U u ω) ^ 2 ∂P) := by
    simp_rw [intervalIntegral.integral_of_le hsr]
    exact MeasureTheory.integral_integral_swap hInt_Ioc.swap
  have hbound_int : ∫ u in s..r, (∫ ω, (U u ω) ^ 2 ∂P) ≤ M_U * (r - s) := by
    rw [intervalIntegral.integral_of_le hsr]
    refine (setIntegral_mono_on hInt_Ioc.integral_prod_left
      (integrableOn_const (hs := by simp)) measurableSet_Ioc fun u hu ↦
        hU_bound u ⟨lt_of_le_of_lt hs hu.1, hu.2.trans hr⟩).trans ?_
    simp [Real.volume_real_Ioc_of_le hsr, smul_eq_mul, mul_comm]
  dsimp only [Pi.add_apply, Pi.sub_apply] at hle_int
  rw [MeasureTheory.integral_add hint_rhs1 hint_rhs2, integral_const_mul,
    integral_const_mul, hswap, hBdiff_sq] at hle_int
  have hfac := mul_le_mul_of_nonneg_left hbound_int (by positivity [sub_nonneg.mpr hsr] :
    0 ≤ 2 * θ_star ^ 2 * (r - s))
  linarith

private lemma integral_abs_trueVelSGDDriftSum_sub_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {θ_star σ t T M_U M_θ : ℝ} (hσ : 0 ≤ σ) (ht0 : 0 < t)
    (htT : t ≤ T) {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    (hU_mem : ∀ s ∈ Icc 0 T, MemLp (U s) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 T))
    (hθ_bd : ∀ s ∈ Icc 0 T, |θ s| ≤ M_θ)
    {ε : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hθ_unif : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, |r - s| ≤ t / (N : ℝ) → |θ r - θ s| ≤ ε) :
    let τ : ℝ := t / (N : ℝ)
    Integrable (fun ω ↦ |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
      weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t|) P ∧
    ∫ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| ∂P ≤
      t * (ε * max M_U (∫ ω, (U 0 ω) ^ 2 ∂P) +
        (M_θ + |θ_star|) *
          Real.sqrt (4 * max M_U (∫ ω, (U 0 ω) ^ 2 ∂P) *
            (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        |θ_star| *
          Real.sqrt (max M_U (∫ ω, (U 0 ω) ^ 2 ∂P) *
            (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        (M_θ * |θ_star| * max M_U (∫ ω, (U 0 ω) ^ 2 ∂P) / 2) * τ) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hT : 0 < T := lt_of_lt_of_le ht0 htT
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let τ : ℝ := t / (N : ℝ)
  have hτ : 0 < τ := div_pos ht0 hNp
  have hNT : (N : ℝ) * τ = t := mul_div_cancel₀ t hNp.ne'
  let M₀ : ℝ := max M_U (∫ ω, (U 0 ω) ^ 2 ∂P)
  have hU_bound' : ∀ s ∈ Icc 0 T, ∫ ω, (U s ω) ^ 2 ∂P ≤ M₀ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact le_max_right _ _
    · exact (hU_bound s ⟨hpos, hs.2⟩).trans (le_max_left _ _)
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry U)
      ((volume.restrict (Ioc 0 T)).prod P) :=
    aestronglyMeasurable_uncurry_Ioc hT hUc fun s hs ↦ (hU_mem s hs).aestronglyMeasurable
  have hint_drift_sum : Integrable (trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N)
      P :=
    integrable_trueVelSGDDriftSum hT hUc hU_mem hU_int _ hτ (hNT.le.trans htT)
  have hint_cont_drift :=
    (integrable_drift_prod (θ_star := θ_star) ht0 htT hUc hU_mem hU_int hθ_cont hθ_bd).2
  have hint_abs : Integrable (fun ω ↦
      |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t|) P :=
    (hint_drift_sum.sub hint_cont_drift).abs
  refine ⟨hint_abs, ?_⟩
  let errTerm : ℕ → Ω → ℝ := fun n ω ↦
    let a := sampleTime τ n
    let b := sampleTime τ (n + 1)
    U a ω * (-θ_star * (∫ r in a..b, U r ω) +
        (θ a / 2) * (-θ_star * (∫ r in a..b, U r ω) + 2 * U a ω) * τ) -
      ∫ s in a..b, (θ s - θ_star) * (U s ω) ^ 2
  have hsum_eq (ω : Ω) :
      trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t =
      ∑ n ∈ Finset.range N, errTerm n ω := by
    have hsplit : weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t =
        ∑ n ∈ Finset.range N,
          ∫ s in sampleTime τ n..sampleTime τ (n + 1), (θ s - θ_star) * (U s ω) ^ 2 := by
      rw [weightedInnovationDrift_def]
      have hadj : ∀ k < N, IntervalIntegrable
          (fun s ↦ 1 * U s ω * ((θ s - θ_star) * U s ω)) volume
          (sampleTime τ k) (sampleTime τ (k + 1)) := fun k hk ↦ by
        have hk0 : 0 ≤ sampleTime τ k := sampleTime_nonneg hτ.le (Nat.cast_nonneg k)
        have hk1 : sampleTime τ (k + 1) ≤ T := by
          rw [sampleTime_def]; push_cast
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hτ.le).trans
            (hNT.le.trans htT)
        have hcont : ContinuousOn (fun s ↦ 1 * U s ω * ((θ s - θ_star) * U s ω))
            (uIcc (sampleTime τ k) (sampleTime τ (k + 1))) := by
          have hle : sampleTime τ k ≤ sampleTime τ (k + 1) := by
            rw [sampleTime_def, sampleTime_def]; push_cast; nlinarith
          rw [uIcc_of_le hle]
          have hsub : Icc (sampleTime τ k) (sampleTime τ (k + 1)) ⊆ Icc 0 T :=
            Icc_subset_Icc hk0 hk1
          exact ((continuousOn_const.mul (hUc ω).continuousOn).mul
            (((hθ_cont.mono hsub).sub continuousOn_const).mul (hUc ω).continuousOn))
        exact hcont.intervalIntegrable
      have htot := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) hadj
      simp only [Nat.cast_zero, sampleTime_zero] at htot
      rw [show sampleTime τ (N : ℤ) = t by
        rw [sampleTime_def, Int.cast_natCast]; exact hNT] at htot
      rw [← htot]
      refine Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [trueVelSGDDriftSum, hsplit, ← Finset.sum_sub_distrib]
  let boundTerm : ℕ → ℝ := fun n ↦
    τ * (ε * M₀ +
      (M_θ + |θ_star|) *
        Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
      |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
      (M_θ * |θ_star| * M₀ / 2) * τ)
  have herr_le (n : ℕ) (hn : n ∈ Finset.range N) :
      Integrable (fun ω ↦ |errTerm n ω|) P ∧ ∫ ω, |errTerm n ω| ∂P ≤ boundTerm n := by
    have hn' : n < N := Finset.mem_range.mp hn
    let a := sampleTime τ n
    let b := sampleTime τ (n + 1)
    have ha0 : 0 ≤ a := sampleTime_nonneg hτ.le (Nat.cast_nonneg n)
    have hab : a ≤ b := by
      dsimp only [a, b]; rw [sampleTime_def, sampleTime_def]; push_cast; nlinarith
    have hba : b - a = τ := by
      dsimp only [a, b]; rw [sampleTime_def, sampleTime_def]; push_cast; ring
    have hbT : b ≤ T := by
      dsimp only [b]; rw [sampleTime_def, Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hτ.le).trans (hNT.le.trans htT)
    have haT : a ∈ Icc 0 T := ⟨ha0, hab.trans hbT⟩
    have hInt_ab2 : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2)
        ((volume.restrict (Ioc a b)).prod P) :=
      hU_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc ha0 hbT) le_rfl) le_rfl)
    have hmeas_ab : AEStronglyMeasurable (Function.uncurry U)
        ((volume.restrict (Ioc a b)).prod P) :=
      hmeas_prod.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc ha0 hbT) le_rfl) le_rfl)
    have hMem_ab : MemLp (Function.uncurry U) 2 ((volume.restrict (Ioc a b)).prod P) :=
      memLp_two_iff_integrable_sq hmeas_ab |>.mpr hInt_ab2
    have hUa_mem : MemLp (U a) 2 P := hU_mem a haT
    let g_maj : ℝ → Ω → ℝ := fun s ω ↦
      ε * (U a ω) ^ 2 + (M_θ + |θ_star|) * |(U a ω) ^ 2 - (U s ω) ^ 2| +
        |θ_star| * (|U a ω| * |U s ω - U a ω|) +
        (M_θ * |θ_star| * τ / 2) * (|U a ω| * |U s ω|)
    have hg_pt (ω : Ω) : |errTerm n ω| ≤ ∫ s in Ioc a b, g_maj s ω ∂volume := by
      have h1 : errTerm n ω =
          ∫ s in a..b, ((θ a - θ s) * (U a ω) ^ 2 + (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2) -
            θ_star * (U a ω * (U s ω - U a ω)) -
            (θ a * θ_star * τ / 2) * (U a ω * U s ω)) := by
        have hcon1 : Continuous fun s : ℝ ↦ (θ a - θ_star) * (U a ω) ^ 2 := by fun_prop
        have hcon2 : Continuous fun s : ℝ ↦ U a ω * (U s ω - U a ω) :=
          continuous_const.mul ((hUc ω).sub continuous_const)
        have hcon3 : Continuous fun s : ℝ ↦ U a ω * U s ω := continuous_const.mul (hUc ω)
        have hint_lhs1 : IntervalIntegrable (fun _ : ℝ ↦ (θ a - θ_star) * (U a ω) ^ 2)
            volume a b := hcon1.intervalIntegrable a b
        have hint_lhs2 : IntervalIntegrable (fun s : ℝ ↦ (θ s - θ_star) * (U s ω) ^ 2)
            volume a b :=
          (((hθ_cont.mono (Icc_subset_Icc ha0 hbT)).sub continuousOn_const).mul
            ((hUc ω).pow 2).continuousOn).intervalIntegrable_of_Icc hab
        have hrew : errTerm n ω =
            (∫ s in a..b, (θ a - θ_star) * (U a ω) ^ 2) -
              (∫ s in a..b, (θ s - θ_star) * (U s ω) ^ 2) -
              θ_star * (∫ s in a..b, U a ω * (U s ω - U a ω)) -
              (θ a * θ_star * τ / 2) * (∫ s in a..b, U a ω * U s ω) := by
          dsimp only [errTerm]
          have hI1 : ∫ s in a..b, U a ω * (U s ω - U a ω) =
              U a ω * (∫ s in a..b, U s ω) - τ * (U a ω) ^ 2 := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub ((hUc ω).intervalIntegrable a b)
                intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul, hba]
            ring
          have hI2 : ∫ s in a..b, U a ω * U s ω = U a ω * ∫ s in a..b, U s ω := by
            rw [intervalIntegral.integral_const_mul]
          have hI0 : ∫ _ in a..b, (θ a - θ_star) * (U a ω) ^ 2 =
              τ * ((θ a - θ_star) * (U a ω) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba]
          rw [hI0, hI1, hI2]
          ring
        rw [hrew, ← intervalIntegral.integral_sub hint_lhs1 hint_lhs2]
        have hint_12 := hint_lhs1.sub hint_lhs2
        have hint_3 := (hcon2.intervalIntegrable (μ := volume) a b).const_mul θ_star
        have hint_4 := (hcon3.intervalIntegrable (μ := volume) a b).const_mul
          (θ a * θ_star * τ / 2)
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hint_12 hint_3,
          ← intervalIntegral.integral_sub (hint_12.sub hint_3) hint_4]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [h1, intervalIntegral.integral_of_le hab]
      have hg_int_ω : IntegrableOn (fun s ↦ g_maj s ω) (Ioc a b) volume := by
        have hcu : ContinuousOn (fun s ↦ g_maj s ω) (Icc a b) := by
          refine (((continuousOn_const.add (continuousOn_const.mul
            ((continuousOn_const.sub ((hUc ω).pow 2).continuousOn).abs))).add
            (continuousOn_const.mul (continuousOn_const.mul
              (((hUc ω).sub continuous_const).continuousOn.abs)))).add
            (continuousOn_const.mul (continuousOn_const.mul (hUc ω).continuousOn.abs)))
        exact (hcu.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hle_in : ∀ s ∈ Ioc a b,
          |(θ a - θ s) * (U a ω) ^ 2 + (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2) -
            θ_star * (U a ω * (U s ω - U a ω)) -
            (θ a * θ_star * τ / 2) * (U a ω * U s ω)| ≤ g_maj s ω := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨ha0.trans hs.1.le, hs.2.trans hbT⟩
        have hdist : |s - a| ≤ τ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          linarith [hs.2, hba]
        have hθ1 : |θ a - θ s| ≤ ε := by
          simpa [abs_sub_comm] using hθ_unif a haT s hsT hdist
        have hθ2 : |θ s - θ_star| ≤ M_θ + |θ_star| :=
          (abs_sub _ _).trans (add_le_add (hθ_bd s hsT) le_rfl)
        have hθ3 : |θ a * θ_star * τ / 2| ≤ M_θ * |θ_star| * τ / 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr
          exact hθ_bd a haT
        calc |(θ a - θ s) * (U a ω) ^ 2 + (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2) -
              θ_star * (U a ω * (U s ω - U a ω)) -
              (θ a * θ_star * τ / 2) * (U a ω * U s ω)|
            = |((θ a - θ s) * (U a ω) ^ 2 + (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2)) -
                (θ_star * (U a ω * (U s ω - U a ω)) +
                (θ a * θ_star * τ / 2) * (U a ω * U s ω))| := by congr 1; ring
          _ ≤ |(θ a - θ s) * (U a ω) ^ 2 + (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2)| +
                |θ_star * (U a ω * (U s ω - U a ω))| +
                |(θ a * θ_star * τ / 2) * (U a ω * U s ω)| := by
                  have := abs_sub ((θ a - θ s) * (U a ω) ^ 2 +
                    (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2))
                    (θ_star * (U a ω * (U s ω - U a ω)) +
                      (θ a * θ_star * τ / 2) * (U a ω * U s ω))
                  have := abs_add_le (θ_star * (U a ω * (U s ω - U a ω)))
                    ((θ a * θ_star * τ / 2) * (U a ω * U s ω))
                  linarith
          _ ≤ (|(θ a - θ s) * (U a ω) ^ 2| + |(θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2)|) +
                |θ_star * (U a ω * (U s ω - U a ω))| +
                |(θ a * θ_star * τ / 2) * (U a ω * U s ω)| := by
                  linarith [abs_add_le ((θ a - θ s) * (U a ω) ^ 2)
                    ((θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2))]
          _ ≤ g_maj s ω := by
                dsimp only [g_maj]
                rw [abs_mul, abs_of_nonneg (sq_nonneg (U a ω)), abs_mul, abs_mul, abs_mul,
                  abs_mul, abs_mul]
                gcongr
      calc |∫ s in Ioc a b, ((θ a - θ s) * (U a ω) ^ 2 +
              (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2) -
              θ_star * (U a ω * (U s ω - U a ω)) -
              (θ a * θ_star * τ / 2) * (U a ω * U s ω))|
          ≤ ∫ s in Ioc a b, |((θ a - θ s) * (U a ω) ^ 2 +
              (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2) -
              θ_star * (U a ω * (U s ω - U a ω)) -
              (θ a * θ_star * τ / 2) * (U a ω * U s ω))| := by
            have hnorm := norm_integral_le_integral_norm
              (μ := (volume : Measure ℝ).restrict (Ioc a b))
              (fun s ↦ (θ a - θ s) * (U a ω) ^ 2 +
                (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2) -
                θ_star * (U a ω * (U s ω - U a ω)) -
                (θ a * θ_star * τ / 2) * (U a ω * U s ω))
            simpa only [Real.norm_eq_abs] using hnorm
        _ ≤ ∫ s in Ioc a b, g_maj s ω ∂volume := by
            refine setIntegral_mono_on ?_ hg_int_ω measurableSet_Ioc hle_in
            have hcu2 : ContinuousOn (fun s ↦
                |(θ a - θ s) * (U a ω) ^ 2 +
                  (θ s - θ_star) * ((U a ω) ^ 2 - (U s ω) ^ 2) -
                  θ_star * (U a ω * (U s ω - U a ω)) -
                  (θ a * θ_star * τ / 2) * (U a ω * U s ω)|) (Icc a b) := by
              refine (((((continuousOn_const.sub (hθ_cont.mono (Icc_subset_Icc ha0 hbT))).mul
                continuousOn_const).add (((hθ_cont.mono (Icc_subset_Icc ha0 hbT)).sub
                continuousOn_const).mul (continuousOn_const.sub ((hUc ω).pow 2).continuousOn))).sub
                (continuousOn_const.mul (continuousOn_const.mul
                  ((hUc ω).continuousOn.sub continuousOn_const)))).sub
                (continuousOn_const.mul (continuousOn_const.mul (hUc ω).continuousOn))).abs
            exact hcu2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_err : Integrable (fun ω ↦ |errTerm n ω|) P := by
      have h1 : Integrable (fun ω ↦ U a ω * (-θ_star * (∫ r in a..b, U r ω) +
            (θ a / 2) * (-θ_star * (∫ r in a..b, U r ω) + 2 * U a ω) * τ)) P := by
        have hI_mem := memLp_intervalIntegral_U hT hUc
          (fun s hs ↦ (hU_mem s hs).aestronglyMeasurable) hU_int ha0 hab hbT
        exact hUa_mem.integrable_mul ((hI_mem.const_mul _).add
          ((((hI_mem.const_mul _).add (hUa_mem.const_mul _)).const_mul _).mul_const _))
      have h2 : Integrable (fun ω ↦ ∫ s in a..b, (θ s - θ_star) * (U s ω) ^ 2) P := by
        have hInt_ab_sq : Integrable (fun p : ℝ × Ω ↦ (θ p.1 - θ_star) * (U p.1 p.2) ^ 2)
            ((volume.restrict (Ioc a b)).prod P) := by
          have hθ_m : AEStronglyMeasurable (fun s ↦ θ s - θ_star) (volume.restrict (Ioc a b)) :=
            ((hθ_cont.sub continuousOn_const).mono (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc ha0 hbT))).aestronglyMeasurable measurableSet_Ioc
          have hm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ (θ p.1 - θ_star) * (U p.1 p.2) ^ 2)
              ((volume.restrict (Ioc a b)).prod P) :=
            (hθ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
              (hmeas_ab.pow 2)
          refine (hInt_ab2.const_mul (M_θ + |θ_star|)).mono' hm ?_
          filter_upwards [ae_fst_mem_Ioc P a b] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (U p.1 p.2))]
          have hsub_le : |θ p.1 - θ_star| ≤ M_θ + |θ_star| :=
            (abs_sub _ _).trans (add_le_add (hθ_bd p.1 ⟨ha0.trans hp.1.le, hp.2.trans hbT⟩) le_rfl)
          exact mul_le_mul_of_nonneg_right hsub_le (sq_nonneg _)
        rw [show (fun ω ↦ ∫ s in a..b, (θ s - θ_star) * (U s ω) ^ 2) =
            fun ω ↦ ∫ s in Ioc a b, (θ s - θ_star) * (U s ω) ^ 2 by
          ext ω; rw [intervalIntegral.integral_of_le hab]]
        exact hInt_ab_sq.swap.integral_prod_left
      exact (h1.sub h2).abs
    let μ_ab := (volume.restrict (Ioc a b)).prod P
    have hUa_prod : MemLp (fun p : ℝ × Ω ↦ U a p.2) 2 μ_ab := by
      have hm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ U a p.2) μ_ab :=
        hUa_mem.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine memLp_two_iff_integrable_sq hm |>.mpr ?_
      change Integrable (fun p : ℝ × Ω ↦ (U a p.2) ^ 2) ((volume.restrict (Ioc a b)).prod P)
      exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).integrable.mul_prod
        hUa_mem.integrable_sq |>.congr (ae_of_all _ fun ⟨_, ω⟩ ↦ by simp)
    have hg_prod : Integrable (Function.uncurry g_maj) μ_ab := by
      have hU2 : Integrable (fun p : ℝ × Ω ↦ (U a p.2) ^ 2) μ_ab := hUa_prod.integrable_sq
      have hsub2 : Integrable (fun p : ℝ × Ω ↦ (U a p.2) ^ 2 - (U p.1 p.2) ^ 2) μ_ab :=
        hU2.sub hInt_ab2
      have hUa_abs : MemLp (fun p : ℝ × Ω ↦ |U a p.2|) 2 μ_ab := hUa_prod.abs
      have hUs_sub_mem : MemLp (fun p : ℝ × Ω ↦ |U p.1 p.2 - U a p.2|) 2 μ_ab :=
        (hMem_ab.sub hUa_prod).abs
      have hUs_mem : MemLp (fun p : ℝ × Ω ↦ |U p.1 p.2|) 2 μ_ab := hMem_ab.abs
      exact (((hU2.const_mul ε).add (hsub2.abs.const_mul (M_θ + |θ_star|))).add
        ((hUa_abs.integrable_mul hUs_sub_mem).const_mul |θ_star|)).add
        ((hUa_abs.integrable_mul hUs_mem).const_mul (M_θ * |θ_star| * τ / 2))
    have hswap_g : ∫ ω, (∫ s in Ioc a b, g_maj s ω ∂volume) ∂P =
        ∫ s in Ioc a b, (∫ ω, g_maj s ω ∂P) ∂volume :=
      (MeasureTheory.integral_integral_swap (f := g_maj) hg_prod).symm
    have hs_bound : ∀ s ∈ Ioc a b,
        ∫ ω, g_maj s ω ∂P ≤
          ε * M₀ + (M_θ + |θ_star|) *
            Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          (M_θ * |θ_star| * M₀ / 2) * τ := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨ha0.trans hs.1.le, hs.2.trans hbT⟩
      have hUs_mem : MemLp (U s) 2 P := hU_mem s hsT
      have has : a ≤ s := hs.1.le
      have hsa : s - a ≤ τ := by linarith [hs.2, hba]
      have hsub_sq : ∫ ω, (U s ω - U a ω) ^ 2 ∂P ≤
          2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ := by
        have h1 := integral_sq_vel_sub_le_pre hB hσ hT hW hOU hUc hU_int hU_bound ha0 has hsT.2
          hUa_mem hUs_mem
        have h2 : (s - a) ^ 2 ≤ τ ^ 2 := by nlinarith [sub_nonneg.mpr has]
        have hM_nn : 0 ≤ M_U :=
          le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hU_bound T ⟨hT, le_rfl⟩)
        calc ∫ ω, (U s ω - U a ω) ^ 2 ∂P
            ≤ 2 * θ_star ^ 2 * M_U * (s - a) ^ 2 + 2 * σ * (s - a) := h1
          _ ≤ 2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ := by gcongr
      have hsum_sq : ∫ ω, (U a ω + U s ω) ^ 2 ∂P ≤ 4 * M₀ := by
        have h2 := integral_add_two_sq_le hUa_mem hUs_mem
        linarith [hU_bound' a haT, hU_bound' s hsT]
      have hM₀_nn : 0 ≤ M₀ :=
        le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_right _ _)
      have hterm1 : ∫ ω, (U a ω) ^ 2 ∂P ≤ M₀ := hU_bound' a haT
      have hterm2 : ∫ ω, |(U a ω) ^ 2 - (U s ω) ^ 2| ∂P ≤
          Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) := by
        have heq : (fun ω ↦ |(U a ω) ^ 2 - (U s ω) ^ 2|) =
            fun ω ↦ |U s ω - U a ω| * |U a ω + U s ω| := by
          ext ω; rw [← abs_mul, abs_sub_comm]; congr 1; ring
        rw [heq]
        refine (integral_mul_abs_le_sqrt_mul_sqrt (hUs_mem.sub hUa_mem)
          (hUa_mem.add hUs_mem)).trans ?_
        apply Real.sqrt_le_sqrt
        rw [mul_comm (4 * M₀)]
        exact mul_le_mul hsub_sq hsum_sq (integral_nonneg fun _ ↦ sq_nonneg _)
          (le_trans (integral_nonneg fun _ ↦ sq_nonneg _) hsub_sq)
      have hterm3 : ∫ ω, |U a ω| * |U s ω - U a ω| ∂P ≤
          Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) := by
        refine (integral_mul_abs_le_sqrt_mul_sqrt hUa_mem (hUs_mem.sub hUa_mem)).trans ?_
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hterm1 hsub_sq (integral_nonneg fun _ ↦ sq_nonneg _)
          (le_trans (integral_nonneg fun _ ↦ sq_nonneg _) hterm1)
      have hterm4 : ∫ ω, |U a ω| * |U s ω| ∂P ≤ M₀ := by
        refine (integral_mul_abs_le_sqrt_mul_sqrt hUa_mem hUs_mem).trans ?_
        rw [Real.sqrt_le_iff]
        refine ⟨le_trans (integral_nonneg fun _ ↦ sq_nonneg _) hterm1, ?_⟩
        nlinarith [hterm1, hU_bound' s hsT, integral_nonneg (μ := P) fun ω ↦ sq_nonneg (U a ω),
          integral_nonneg (μ := P) fun ω ↦ sq_nonneg (U s ω)]
      have hi1 : Integrable (fun ω ↦ ε * (U a ω) ^ 2) P := hUa_mem.integrable_sq.const_mul _
      have hi2 : Integrable (fun ω ↦ (M_θ + |θ_star|) * |(U a ω) ^ 2 - (U s ω) ^ 2|) P :=
        (hUa_mem.integrable_sq.sub hUs_mem.integrable_sq).abs.const_mul _
      have hi3 : Integrable (fun ω ↦ |θ_star| * (|U a ω| * |U s ω - U a ω|)) P :=
        (hUa_mem.abs.integrable_mul (hUs_mem.sub hUa_mem).abs).const_mul _
      have hi4 : Integrable (fun ω ↦ (M_θ * |θ_star| * τ / 2) * (|U a ω| * |U s ω|)) P :=
        (hUa_mem.abs.integrable_mul hUs_mem.abs).const_mul _
      have hint_eq : ∫ ω, g_maj s ω ∂P =
          ε * (∫ ω, (U a ω) ^ 2 ∂P) + (M_θ + |θ_star|) * (∫ ω, |(U a ω) ^ 2 - (U s ω) ^ 2| ∂P) +
            |θ_star| * (∫ ω, |U a ω| * |U s ω - U a ω| ∂P) +
            (M_θ * |θ_star| * τ / 2) * (∫ ω, |U a ω| * |U s ω| ∂P) := by
        dsimp only [g_maj]
        rw [MeasureTheory.integral_add
            (f := fun ω ↦ ε * (U a ω) ^ 2 + (M_θ + |θ_star|) * |(U a ω) ^ 2 - (U s ω) ^ 2| +
              |θ_star| * (|U a ω| * |U s ω - U a ω|))
            (g := fun ω ↦ (M_θ * |θ_star| * τ / 2) * (|U a ω| * |U s ω|))
            ((hi1.add hi2).add hi3) hi4,
          MeasureTheory.integral_add
            (f := fun ω ↦ ε * (U a ω) ^ 2 + (M_θ + |θ_star|) * |(U a ω) ^ 2 - (U s ω) ^ 2|)
            (g := fun ω ↦ |θ_star| * (|U a ω| * |U s ω - U a ω|)) (hi1.add hi2) hi3,
          MeasureTheory.integral_add (f := fun ω ↦ ε * (U a ω) ^ 2)
            (g := fun ω ↦ (M_θ + |θ_star|) * |(U a ω) ^ 2 - (U s ω) ^ 2|) hi1 hi2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hint_eq]
      have hε_nn : 0 ≤ ε := by
        simpa only [sub_self, abs_zero] using
          hθ_unif a haT a haT (by rw [sub_self, abs_zero]; exact hτ.le)
      have hMθ_nn : 0 ≤ M_θ := le_trans (abs_nonneg _) (hθ_bd 0 ⟨le_rfl, hT.le⟩)
      have ht1 : ε * (∫ ω, (U a ω) ^ 2 ∂P) ≤ ε * M₀ := mul_le_mul_of_nonneg_left hterm1 hε_nn
      have ht2 : (M_θ + |θ_star|) * (∫ ω, |(U a ω) ^ 2 - (U s ω) ^ 2| ∂P) ≤
          (M_θ + |θ_star|) * Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) :=
        mul_le_mul_of_nonneg_left hterm2 (by positivity)
      have ht3 : |θ_star| * (∫ ω, |U a ω| * |U s ω - U a ω| ∂P) ≤
          |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) :=
        mul_le_mul_of_nonneg_left hterm3 (abs_nonneg _)
      have ht4 : (M_θ * |θ_star| * τ / 2) * (∫ ω, |U a ω| * |U s ω| ∂P) ≤
          (M_θ * |θ_star| * M₀ / 2) * τ := by
        calc (M_θ * |θ_star| * τ / 2) * (∫ ω, |U a ω| * |U s ω| ∂P)
            ≤ (M_θ * |θ_star| * τ / 2) * M₀ := mul_le_mul_of_nonneg_left hterm4 (by positivity)
          _ = (M_θ * |θ_star| * M₀ / 2) * τ := by ring
      linarith
    refine ⟨hint_err, ?_⟩
    have hle_g := MeasureTheory.integral_mono hint_err hg_prod.swap.integral_prod_left hg_pt
    have hle_g' : ∫ ω, |errTerm n ω| ∂P ≤ ∫ ω, (∫ s in Ioc a b, g_maj s ω ∂volume) ∂P :=
      hle_g
    rw [hswap_g] at hle_g'
    have hset_le : ∫ s in Ioc a b, (∫ ω, g_maj s ω ∂P) ∂volume ≤
        ∫ _ in Ioc a b, (ε * M₀ + (M_θ + |θ_star|) *
            Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          (M_θ * |θ_star| * M₀ / 2) * τ) ∂volume := by
      refine setIntegral_mono_on hg_prod.integral_prod_left (integrableOn_const (hs := by simp))
        measurableSet_Ioc hs_bound
    have hconst_val : ∫ _ in Ioc a b, (ε * M₀ + (M_θ + |θ_star|) *
            Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          (M_θ * |θ_star| * M₀ / 2) * τ) ∂volume = boundTerm n := by
      simp [Real.volume_real_Ioc_of_le hab, hba, smul_eq_mul, boundTerm]
    exact hle_g'.trans (hset_le.trans_eq hconst_val)
  have hsum_abs_le : ∫ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| ∂P ≤
      ∑ n ∈ Finset.range N, boundTerm n := by
    have hpt_sum : ∀ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| ≤
        ∑ n ∈ Finset.range N, |errTerm n ω| := fun ω ↦ by
      rw [hsum_eq ω]
      exact Finset.abs_sum_le_sum_abs _ _
    have hint_sum_abs : Integrable (fun ω ↦ ∑ n ∈ Finset.range N, |errTerm n ω|) P :=
      integrable_finset_sum _ fun n hn ↦ (herr_le n hn).1
    calc ∫ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
            weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| ∂P
        ≤ ∫ ω, ∑ n ∈ Finset.range N, |errTerm n ω| ∂P :=
          MeasureTheory.integral_mono hint_abs hint_sum_abs hpt_sum
      _ = ∑ n ∈ Finset.range N, ∫ ω, |errTerm n ω| ∂P :=
          integral_finsetSum _ fun n hn ↦ (herr_le n hn).1
      _ ≤ ∑ n ∈ Finset.range N, boundTerm n :=
          Finset.sum_le_sum fun n hn ↦ (herr_le n hn).2
  have hsum_const : ∑ n ∈ Finset.range N, boundTerm n =
      t * (ε * M₀ +
        (M_θ + |θ_star|) *
          Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        |θ_star| *
          Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        (M_θ * |θ_star| * M₀ / 2) * τ) := by
    dsimp only [boundTerm]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hNT]
  exact hsum_abs_le.trans_eq hsum_const

/-- General expectation limit for Eq. (16): for arbitrary $\theta_\ast \in \mathbb{R}$,
arbitrary square-integrable adapted velocity process $U^\dagger$ solving `IsLinearOU θ_star σ`,
and arbitrary continuous $\theta : [0, T] \to \mathbb{R}$,
$$\lim_{N \to \infty} \mathbb{E}\!\left[\mathrm{trueVelSGDSum}\!\left(U^\dagger,
\theta(t_\cdot), \frac{T}{N}, N\right)\right] =
\int_0^T (\theta_s - \theta_\ast)\,\mathbb{E}[(U_s^\dagger)^2]\,\mathrm{d}s.$$ -/
theorem IsLinearOU.tendsto_integral_trueVelSGDSum_general {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    {θ_star σ T M_U : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    (hU_adapt : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t.toNNReal] (U t))
    (hU_mem : ∀ t ∈ Icc 0 T, MemLp (U t) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 T)) :
    Tendsto (fun N : ℕ ↦
      let τ := T / (N : ℝ)
      P[fun ω ↦ trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N])
      atTop (𝓝 (∫ s in (0 : ℝ)..T, (θ s - θ_star) * ∫ ω, (U s ω) ^ 2 ∂P)) := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨M_θ, hMθ⟩ : ∃ M_θ : ℝ, ∀ s ∈ Icc 0 T, |θ s| ≤ M_θ := by
    rcases (isCompact_Icc.image_of_continuousOn hθ_cont.abs).bddAbove with ⟨M_θ, hM⟩
    exact ⟨M_θ, fun s hs ↦ hM ⟨s, hs, rfl⟩⟩
  obtain ⟨hint_prod, hint_cont_drift⟩ :=
    integrable_drift_prod (θ_star := θ_star) hT le_rfl hUc hU_mem hU_int hθ_cont hMθ
  have hlim_val : P[fun ω ↦ weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) T] =
      ∫ s in (0 : ℝ)..T, (θ s - θ_star) * ∫ ω, (U s ω) ^ 2 ∂P := by
    simp_rw [weightedInnovationDrift_def, intervalIntegral.integral_of_le hT.le]
    have hcon : (fun ω ↦ ∫ s in Ioc 0 T, 1 * U s ω * ((θ s - θ_star) * U s ω)) =
        fun ω ↦ ∫ s in Ioc 0 T, (θ s - θ_star) * (U s ω) ^ 2 := by
      ext ω; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    rw [hcon, ← MeasureTheory.integral_integral_swap
      (f := fun s ω ↦ (θ s - θ_star) * (U s ω) ^ 2) hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [integral_const_mul]
  rw [← hlim_val, Metric.tendsto_atTop]
  intro η hη
  let M₀ : ℝ := max M_U (∫ ω, (U 0 ω) ^ 2 ∂P)
  have hM₀_nn : 0 ≤ M₀ := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_right _ _)
  let ε : ℝ := η / (2 * T * (M₀ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hθ_cont) ε hε
  have hcont_tail : Tendsto (fun N : ℕ ↦
      let τ := T / (N : ℝ)
      T * ((M_θ + |θ_star|) *
        Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
      |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
      (M_θ * |θ_star| * M₀ / 2) * τ)) atTop (𝓝 0) := by
    have hτ_lim : Tendsto (fun N : ℕ ↦ T / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hc : Continuous fun τ : ℝ ↦
        T * ((M_θ + |θ_star|) *
          Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        (M_θ * |θ_star| * M₀ / 2) * τ) := by fun_prop
    simpa only [Function.comp_def, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_zero]
      using hc.continuousAt.tendsto.comp hτ_lim
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hcont_tail (η / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (T / δ)
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT hNp
  have hτ_lt_δ : τ < δ := by
    have hN2' : (T / δ : ℝ) < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hNN2)
    rw [div_lt_iff₀ hδ, mul_comm] at hN2'
    dsimp only [τ]
    rwa [div_lt_iff₀ hNp]
  have hθ_unif : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, |r - s| ≤ τ → |θ r - θ s| ≤ ε :=
    fun s hs r hr hrs ↦ (hδ_prop r hr s hs (by simpa [Real.dist_eq] using hrs.trans_lt hτ_lt_δ)).le
  have hNT : (N : ℝ) * τ = T := mul_div_cancel₀ T hNp.ne'
  have htn_mem : ∀ n < N, sampleTime τ n ∈ Icc 0 T := fun n hn ↦ by
    refine ⟨sampleTime_nonneg hτ.le (Nat.cast_nonneg n), ?_⟩
    rw [sampleTime_def]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hτ.le).trans hNT.le
  have hU_adapt_grid : ∀ n < N, StronglyMeasurable[ℱ (gridTime τ n)] (U (sampleTime τ n)) :=
    fun n hn ↦ by rw [gridTime_def]; exact hU_adapt (sampleTime τ (n : ℤ)) (htn_mem n hn)
  have hU_mem_grid : ∀ n < N, MemLp (U (sampleTime τ n)) 2 P :=
    fun n hn ↦ hU_mem (sampleTime τ n) (htn_mem n hn)
  obtain ⟨_, hmart_int, hmart_eq⟩ := trueVelSGDMartSum_condExp_succ hB hτ.le σ
    (fun n ↦ θ (sampleTime τ n)) hU_adapt_grid hU_mem_grid
  have hdrift_int := integrable_trueVelSGDDriftSum (θ_star := θ_star) hT hUc hU_mem hU_int
    (fun n ↦ θ (sampleTime τ n)) hτ hNT.le
  have hsum_eq : (fun ω ↦ trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N) =
      fun ω ↦ trueVelSGDMartSum B U (fun n ↦ θ (sampleTime τ n)) σ τ N ω +
        trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω :=
    funext fun ω ↦ hOU.trueVelSGDSum_eq_mart_add_drift hτ.le hW _ N ω
  have hE_eq : P[fun ω ↦ trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N] =
      P[trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N] := by
    rw [hsum_eq, MeasureTheory.integral_add hmart_int hdrift_int, hmart_eq, zero_add]
  obtain ⟨_, habs_le⟩ := integral_abs_trueVelSGDDriftSum_sub_le hB.toIsPreBrownianReal hσ hT
    le_rfl hW hOU hUc hU_mem hU_int hU_bound hθ_cont hMθ hN1 hθ_unif
  have hdiff_le : |P[trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N] -
      P[fun ω ↦ weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) T]| ≤
      ∫ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) T| ∂P := by
    rw [← MeasureTheory.integral_sub hdrift_int hint_cont_drift]
    exact (Real.norm_eq_abs _).symm.le.trans (MeasureTheory.norm_integral_le_integral_norm _)
  have hε_term : T * (ε * M₀) < η / 2 := by
    dsimp only [ε]
    have heq : T * (η / (2 * T * (M₀ + 1)) * M₀) = (η / 2) * (M₀ / (M₀ + 1)) := by
      have hTne : T ≠ 0 := hT.ne'
      have hMne : M₀ + 1 ≠ 0 := by linarith
      field_simp
    rw [heq]
    have hlt1 : M₀ / (M₀ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  have htail_lt : T * ((M_θ + |θ_star|) *
        Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
      |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
      (M_θ * |θ_star| * M₀ / 2) * τ) < η / 2 := by
    have h := hN₁ N hNN1
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  rw [Real.dist_eq, hE_eq]
  exact lt_of_le_of_lt (hdiff_le.trans habs_le) (by linarith)

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, (f x) ^ 2 ∂μ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all μ fun x ↦ sq_nonneg (f x))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (f x)) (by norm_num)]
  norm_num

private lemma eLpNorm_two_le_of_integral_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) {C : ℝ} (_hC : 0 ≤ C)
    (hle : ∫ x, (f x) ^ 2 ∂μ ≤ C) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hf]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hle)

private lemma integral_abs_le_toReal_eLpNorm_two {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ (eLpNorm f 2 P).toReal := by
  have hcs := integral_mul_abs_le_sqrt_mul_sqrt (memLp_const (1 : ℝ)) hf
  simp only [abs_one, one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  simpa [eLpNorm_two_eq_ofReal_sqrt_integral_sq hf, Real.sqrt_nonneg] using hcs

private lemma grid_mem_Ioc {t : ℝ} (ht0 : 0 < t) {N : ℕ} (hN : 1 ≤ N) {s : ℝ≥0}
    (hs : s ∈ Ioc 0 t.toNNReal) :
    ∃ j < N, s ∈ Ioc (gridTime (t / (N : ℝ)) j) (gridTime (t / (N : ℝ)) (j + 1)) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let τ : ℝ := t / (N : ℝ); have hτ : 0 < τ := div_pos ht0 hNp
  have hNT : (N : ℝ) * τ = t := mul_div_cancel₀ t hNp.ne'
  have hs_le : (s : ℝ) ≤ t := by
    simpa [Real.coe_toNNReal t ht0.le] using NNReal.coe_le_coe.mpr hs.2
  have hlast : s ≤ gridTime τ (((N - 1 : ℕ) : ℤ) + 1) := by
    rw [show ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) by omega, ← NNReal.coe_le_coe,
      coe_gridTime hτ.le (Nat.cast_nonneg N), Int.cast_natCast, hNT]
    exact hs_le
  have hex_j : ∃ j : ℕ, s ≤ gridTime τ ((j : ℤ) + 1) := ⟨N - 1, hlast⟩
  classical
  let j : ℕ := Nat.find hex_j
  refine ⟨j, ?_, ?_, Nat.find_spec hex_j⟩
  · by_contra! hge
    exact absurd hlast (Nat.find_min hex_j (by omega : N - 1 < j))
  · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · rw [hj0, Nat.cast_zero, gridTime_zero]; exact hs.1
    · have hnot : ¬ s ≤ gridTime τ (((j - 1 : ℕ) : ℤ) + 1) := Nat.find_min hex_j (by omega)
      rw [show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega] at hnot
      exact lt_of_not_ge hnot

/-- Full $L^1(P)$ convergence for Eq. (16): for arbitrary $\theta_\ast \in \mathbb{R}$,
arbitrary square-integrable adapted `IsLinearOU θ_star σ` solution $U^\dagger$, and arbitrary
continuous $\theta : [0, T] \to \mathbb{R}$, at every $t \in (0, T]$ the discrete true-velocity
SGD sum `trueVelSGDSum` converges in $L^1(P)$ as $\tau = t / N \to 0$ to the continuous-time
weighted innovation stochastic integral `weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U`. -/
theorem IsLinearOU.tendsto_trueVelSGDSum_L1 {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {θ_star σ t T M_U : ℝ} (hσ : 0 ≤ σ) (ht0 : 0 < t) (htT : t ≤ T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    (hU_adapt : ∀ s ∈ Icc 0 T, StronglyMeasurable[ℱ s.toNNReal] (U s))
    (hU_mem : ∀ s ∈ Icc 0 T, MemLp (U s) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    (hH : TauCeti.BrownianIntegrable ℱ P (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω))
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 T)) :
    Tendsto (fun N : ℕ ↦
      let τ := t / (N : ℝ)
      ∫ ω, |trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N -
        weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U t.toNNReal ω| ∂P)
      atTop (𝓝 0) := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hT : 0 < T := lt_of_lt_of_le ht0 htT
  obtain ⟨M_θ, hMθ⟩ : ∃ M_θ : ℝ, ∀ s ∈ Icc 0 T, |θ s| ≤ M_θ := by
    rcases (isCompact_Icc.image_of_continuousOn hθ_cont.abs).bddAbove with ⟨M_θ, hM⟩
    exact ⟨M_θ, fun s hs ↦ hM ⟨s, hs, rfl⟩⟩
  let M₀ : ℝ := max M_U (∫ ω, (U 0 ω) ^ 2 ∂P)
  have hM₀_nn : 0 ≤ M₀ := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_right _ _)
  have hM_U_nn : 0 ≤ M_U :=
    le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hU_bound T ⟨hT, le_rfl⟩)
  have hMθ_nn : 0 ≤ M_θ := le_trans (abs_nonneg _) (hMθ 0 ⟨le_rfl, hT.le⟩)
  have hU_bound' : ∀ s ∈ Icc 0 T, ∫ ω, (U s ω) ^ 2 ∂P ≤ M₀ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact le_max_right _ _
    · exact (hU_bound s ⟨hpos, hs.2⟩).trans (le_max_left _ _)
  let grid : ℕ → ℕ → ℝ≥0 := fun N j ↦ gridTime (t / (N : ℝ)) j
  let a1 : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ U (sampleTime (t / (N : ℝ)) j) ω
  let a2 : ℕ → ℕ → Ω → ℝ := fun N j ω ↦
    (θ (sampleTime (t / (N : ℝ)) j) * (t / (N : ℝ)) / 2) * U (sampleTime (t / (N : ℝ)) j) ω
  have hgrid_mono (N : ℕ) : MonotoneOn (grid N) (Set.Iic N) := fun i _ j _ hij ↦ by
    dsimp only [grid]
    rw [gridTime_def, gridTime_def]
    refine Real.toNNReal_le_toNNReal ?_
    rw [sampleTime_def, sampleTime_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij)
      (div_nonneg ht0.le (Nat.cast_nonneg N))
  have htn_L1_mem (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : j < N) :
      sampleTime (t / (N : ℝ)) j ∈ Icc 0 T := by
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hτ : 0 < t / (N : ℝ) := div_pos ht0 hNp
    refine ⟨sampleTime_nonneg hτ.le (Nat.cast_nonneg j), ?_⟩
    rw [sampleTime_def]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hτ.le).trans
      ((mul_div_cancel₀ t hNp.ne').le.trans htT)
  have ha1_adapt (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : j < N) :
      StronglyMeasurable[ℱ (grid N j)] (a1 N j) := by
    change StronglyMeasurable[ℱ (gridTime (t / (N : ℝ)) (j : ℤ))]
      (U (sampleTime (t / (N : ℝ)) (j : ℤ)))
    rw [gridTime_def]
    exact hU_adapt (sampleTime (t / (N : ℝ)) (j : ℤ)) (htn_L1_mem N hN j hj)
  have ha1_mem (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : j < N) : MemLp (a1 N j) 2 P :=
    hU_mem (sampleTime (t / (N : ℝ)) j) (htn_L1_mem N hN j hj)
  have ha2_adapt (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : j < N) :
      StronglyMeasurable[ℱ (grid N j)] (a2 N j) :=
    (ha1_adapt N hN j hj).const_mul _
  have ha2_mem (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : j < N) : MemLp (a2 N j) 2 P :=
    (ha1_mem N hN j hj).const_mul _
  let N' : ℕ → ℕ := fun N ↦ max 1 N
  let grid' : ℕ → ℕ → ℝ≥0 := fun N ↦ grid (N' N)
  let a1' : ℕ → ℕ → Ω → ℝ := fun N ↦ a1 (N' N)
  have hhold_err (N : ℕ) (hN : 1 ≤ N) :
      eLpNorm (fun p : ℝ≥0 × Ω ↦
          TauCeti.Finance.simpleHolding (grid N) N (a1 N) p.1 p.2 - (1 : ℝ) * U (p.1 : ℝ) p.2) 2
          ((TauCeti.Probability.timeMeasure t.toNNReal).prod P) ≤
        ENNReal.ofReal (Real.sqrt (t * (2 * θ_star ^ 2 * M_U * (t / (N : ℝ)) ^ 2 +
          2 * σ * (t / (N : ℝ))))) := by
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let τ : ℝ := t / (N : ℝ)
    have hτ : 0 < τ := div_pos ht0 hNp
    let μ_t := (TauCeti.Probability.timeMeasure t.toNNReal).prod P
    have hsh_mem : MemLp (Function.uncurry (TauCeti.Finance.simpleHolding (grid N) N (a1 N)))
        2 μ_t :=
      (TauCeti.Finance.brownianIntegrable_simpleHolding (ha1_adapt N hN)
        (ha1_mem N hN)).memLp_timeMeasure t.toNNReal
    have hdiff_mem : MemLp (fun p : ℝ≥0 × Ω ↦
        TauCeti.Finance.simpleHolding (grid N) N (a1 N) p.1 p.2 - (1 : ℝ) * U (p.1 : ℝ) p.2)
        2 μ_t :=
      hsh_mem.sub (hH.memLp_timeMeasure t.toNNReal)
    refine eLpNorm_two_le_of_integral_sq_le hdiff_mem (by positivity) ?_
    have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦
        (TauCeti.Finance.simpleHolding (grid N) N (a1 N) p.1 p.2 -
          (1 : ℝ) * U (p.1 : ℝ) p.2) ^ 2) μ_t :=
      hdiff_mem.integrable_sq
    rw [MeasureTheory.integral_prod _ hint_sq]
    have hs_ae : ∀ᵐ s ∂(TauCeti.Probability.timeMeasure t.toNNReal),
        ∫ ω, (TauCeti.Finance.simpleHolding (grid N) N (a1 N) s ω -
          (1 : ℝ) * U (s : ℝ) ω) ^ 2 ∂P ≤ 2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_timeMeasure t.toNNReal] with s hs
      obtain ⟨j, hj_lt, hj_gt, hj_le⟩ := grid_mem_Ioc ht0 hN hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := hs.1
      have hs_le : (s : ℝ) ≤ t := by
        simpa [Real.coe_toNNReal t ht0.le] using NNReal.coe_le_coe.mpr hs.2
      have hsh_eq : ∀ ω, TauCeti.Finance.simpleHolding (grid N) N (a1 N) s ω =
          U (sampleTime τ j) ω := fun ω ↦
        TauCeti.Finance.simpleHolding_of_mem_Ioc (hgrid_mono N) hj_lt ⟨hj_gt, hj_le⟩ ω
      have ha_nn : 0 ≤ sampleTime τ j := sampleTime_nonneg hτ.le (Nat.cast_nonneg j)
      have ha_le_s : sampleTime τ j ≤ (s : ℝ) := by
        have h := NNReal.coe_le_coe.mpr hj_gt.le
        rw [coe_gridTime hτ.le (Nat.cast_nonneg j)] at h
        rw [sampleTime_def, Int.cast_natCast]; exact h
      have hs_le_b : (s : ℝ) ≤ sampleTime τ ((j : ℤ) + 1) := by
        have h := NNReal.coe_le_coe.mpr hj_le
        rw [coe_gridTime hτ.le (by omega)] at h
        rw [sampleTime_def]; exact h
      have hsT : (s : ℝ) ∈ Icc 0 T := ⟨hs_pos.le, hs_le.trans htT⟩
      have haT : sampleTime τ j ∈ Icc 0 T := ⟨ha_nn, ha_le_s.trans (hs_le.trans htT)⟩
      have hsub_le_τ : (s : ℝ) - sampleTime τ j ≤ τ := by
        have hba : sampleTime τ ((j : ℤ) + 1) - sampleTime τ (j : ℤ) = τ := by
          rw [sampleTime_def, sampleTime_def]; push_cast; ring
        linarith
      have hvel := integral_sq_vel_sub_le ⟨hB.toIsPreBrownianReal, hc⟩ hσ hT hW hOU hUc hU_int
        hU_bound ha_nn ha_le_s (hs_le.trans htT) (hU_mem _ haT) (hU_mem _ hsT)
      have heq_fn : (fun ω ↦ (TauCeti.Finance.simpleHolding (grid N) N (a1 N) s ω -
          (1 : ℝ) * U (s : ℝ) ω) ^ 2) = fun ω ↦ (U (s : ℝ) ω - U (sampleTime τ j) ω) ^ 2 := by
        ext ω; rw [hsh_eq ω, one_mul]; ring
      rw [heq_fn]
      have hsq_diff : ((s : ℝ) - sampleTime τ j) ^ 2 ≤ τ ^ 2 := by
        nlinarith [sub_nonneg.mpr ha_le_s]
      calc ∫ ω, (U (s : ℝ) ω - U (sampleTime τ j) ω) ^ 2 ∂P
          ≤ 2 * θ_star ^ 2 * M_U * ((s : ℝ) - sampleTime τ j) ^ 2 +
              2 * σ * ((s : ℝ) - sampleTime τ j) := hvel
        _ ≤ 2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ := by gcongr
    have hconst_int : Integrable (fun _ : ℝ≥0 ↦ 2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)
        (TauCeti.Probability.timeMeasure t.toNNReal) := integrable_const _
    refine (MeasureTheory.integral_mono_ae hint_sq.integral_prod_left hconst_int hs_ae).trans_eq ?_
    rw [integral_const, smul_eq_mul, Measure.real_def, TauCeti.Probability.timeMeasure_univ,
      ENNReal.coe_toReal, Real.coe_toNNReal t ht0.le, mul_comm]
  have hito_tendsto :
      Tendsto (fun N ↦ eLpNorm (TauCeti.Finance.simpleGains (grid' N) (N' N) (a1' N) B t.toNNReal -
        hB.itoIntegral (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω) t.toNNReal) 2 P) atTop (𝓝 0) := by
    refine (hB.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t.toNNReal N' grid' a1'
      (fun N ↦ hgrid_mono (N' N))
      (fun N j hj ↦ ha1_adapt (N' N) (le_max_left 1 N) j hj)
      (fun N j hj ↦ ha1_mem (N' N) (le_max_left 1 N) j hj) ?_
    have hbound : ∀ N : ℕ, eLpNorm (fun p : ℝ≥0 × Ω ↦
        TauCeti.Finance.simpleHolding (grid' N) (N' N) (a1' N) p.1 p.2 -
          (1 : ℝ) * U (p.1 : ℝ) p.2) 2
        ((TauCeti.Probability.timeMeasure t.toNNReal).prod P) ≤
        ENNReal.ofReal (Real.sqrt (t * (2 * θ_star ^ 2 * M_U * (t / (N' N : ℝ)) ^ 2 +
          2 * σ * (t / (N' N : ℝ))))) :=
      fun N ↦ hhold_err (N' N) (le_max_left 1 N)
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        ENNReal.ofReal (Real.sqrt (t * (2 * θ_star ^ 2 * M_U * (t / (N' N : ℝ)) ^ 2 +
          2 * σ * (t / (N' N : ℝ)))))) atTop (𝓝 0) := by
      have hN'_top : Tendsto N' atTop atTop :=
        tendsto_atTop_mono (fun N ↦ le_max_right 1 N) tendsto_id
      have hτ_lim : Tendsto (fun N : ℕ ↦ t / (N' N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hN'_top
      have hc0 : Continuous fun τ : ℝ ↦
          Real.sqrt (t * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) := by fun_prop
      simpa only [Function.comp_def, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_zero,
        ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hc0.continuousAt.tendsto.comp hτ_lim))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ zero_le) hbound
  have hpiece2_L1 : Tendsto (fun N : ℕ ↦
      ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
        hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω| ∂P) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun N ↦
        (eLpNorm (TauCeti.Finance.simpleGains (grid' N) (N' N) (a1' N) B t.toNNReal -
          hB.itoIntegral (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω) t.toNNReal) 2 P).toReal)
        atTop (𝓝 0) := by
      have hc0 : ContinuousAt ENNReal.toReal 0 := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
      simpa only [Function.comp_def, ENNReal.toReal_zero] using hc0.tendsto.comp hito_tendsto
    have hev : (fun N : ℕ ↦
        ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
          hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω| ∂P) ≤ᶠ[atTop]
        fun N : ℕ ↦
          (eLpNorm (TauCeti.Finance.simpleGains (grid' N) (N' N) (a1' N) B t.toNNReal -
            hB.itoIntegral (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω) t.toNNReal) 2 P).toReal := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN'_eq : N' N = N := max_eq_right hN
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgrid_N : grid N N = t.toNNReal := by
        dsimp only [grid]
        rw [gridTime_def, sampleTime_def, Int.cast_natCast, mul_div_cancel₀ t hNp.ne']
      have hg_mem :
          MemLp (TauCeti.Finance.simpleGains (grid' N) (N' N) (a1' N) B t.toNNReal) 2 P := by
        rw [show TauCeti.Finance.simpleGains (grid' N) (N' N) (a1' N) B t.toNNReal =
            fun ω ↦ ∑ i ∈ Finset.range N,
              a1 N i ω * (B (grid N (i + 1)) ω - B (grid N i) ω) by
          ext ω; simp only [grid', a1', hN'_eq]; rw [← hgrid_N]
          exact TauCeti.Finance.simpleGains_apply_eq_sum (hgrid_mono N) le_rfl B ω]
        exact hB.memLp_sum_mul_sub (hgrid_mono N) (ha1_adapt N hN) (ha1_mem N hN)
      have hI_mem : MemLp (hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal) 2 P :=
        hB.memLp_itoIntegral hc hH t.toNNReal
      simpa [grid', a1', hN'_eq] using integral_abs_le_toReal_eLpNorm_two (hg_mem.sub hI_mem)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htoReal
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hev
  have hpiece3_L1 : Tendsto (fun N : ℕ ↦
      ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω| ∂P) atTop (𝓝 0) := by
    have hbound3 : ∀ᶠ N in atTop,
        ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω| ∂P ≤
          Real.sqrt (t * ((M_θ * (t / (N : ℝ)) / 2) ^ 2 * M₀)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      let τ : ℝ := t / (N : ℝ)
      have hτ : 0 < τ := div_pos ht0 hNp
      have hNT : (N : ℝ) * τ = t := mul_div_cancel₀ t hNp.ne'
      have hgrid_N : grid N N = t.toNNReal := by
        dsimp only [grid]
        rw [gridTime_def, sampleTime_def, Int.cast_natCast, hNT]
      have hg2_mem : MemLp (TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal) 2 P := by
        rw [show TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal =
            fun ω ↦ ∑ i ∈ Finset.range N,
              a2 N i ω * (B (grid N (i + 1)) ω - B (grid N i) ω) by
          ext ω; rw [← hgrid_N]
          exact TauCeti.Finance.simpleGains_apply_eq_sum (hgrid_mono N) le_rfl B ω]
        exact hB.memLp_sum_mul_sub (hgrid_mono N) (ha2_adapt N hN) (ha2_mem N hN)
      have hsh2_mem :
          MemLp (Function.uncurry (TauCeti.Finance.simpleHolding (grid N) N (a2 N))) 2
            ((TauCeti.Probability.timeMeasure t.toNNReal).prod P) :=
        (TauCeti.Finance.brownianIntegrable_simpleHolding (ha2_adapt N hN)
          (ha2_mem N hN)).memLp_timeMeasure t.toNNReal
      have hiso := hB.eLpNorm_simpleGains_eq (hgrid_mono N) (ha2_adapt N hN) (ha2_mem N hN)
        t.toNNReal
      have hsh2_le : eLpNorm (Function.uncurry (TauCeti.Finance.simpleHolding (grid N) N (a2 N))) 2
          ((TauCeti.Probability.timeMeasure t.toNNReal).prod P) ≤
          ENNReal.ofReal (Real.sqrt (t * ((M_θ * τ / 2) ^ 2 * M₀))) := by
        refine eLpNorm_two_le_of_integral_sq_le hsh2_mem (by positivity) ?_
        have hint2 : Integrable (fun p : ℝ≥0 × Ω ↦
            (TauCeti.Finance.simpleHolding (grid N) N (a2 N) p.1 p.2) ^ 2)
            ((TauCeti.Probability.timeMeasure t.toNNReal).prod P) := hsh2_mem.integrable_sq
        change ∫ p : ℝ≥0 × Ω, (TauCeti.Finance.simpleHolding (grid N) N (a2 N) p.1 p.2) ^ 2
          ∂((TauCeti.Probability.timeMeasure t.toNNReal).prod P) ≤ _
        rw [MeasureTheory.integral_prod _ hint2]
        have hs_ae : ∀ᵐ s ∂(TauCeti.Probability.timeMeasure t.toNNReal),
            ∫ ω, (TauCeti.Finance.simpleHolding (grid N) N (a2 N) s ω) ^ 2 ∂P ≤
              (M_θ * τ / 2) ^ 2 * M₀ := by
          filter_upwards [TauCeti.Probability.ae_mem_Ioc_timeMeasure t.toNNReal] with s hs
          obtain ⟨j, hj_lt, hj_gt, hj_le⟩ := grid_mem_Ioc ht0 hN hs
          have hsh_eq : ∀ ω, TauCeti.Finance.simpleHolding (grid N) N (a2 N) s ω =
              (θ (sampleTime τ j) * τ / 2) * U (sampleTime τ j) ω := fun ω ↦
            TauCeti.Finance.simpleHolding_of_mem_Ioc (hgrid_mono N) hj_lt ⟨hj_gt, hj_le⟩ ω
          have ha_nn : 0 ≤ sampleTime τ j := sampleTime_nonneg hτ.le (Nat.cast_nonneg j)
          have ha_le_T : sampleTime τ j ≤ T := by
            rw [sampleTime_def]
            calc (j : ℝ) * τ ≤ (N : ℝ) * τ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) hτ.le
              _ = t := hNT
              _ ≤ T := htT
          have hθ_sq : (θ (sampleTime τ j) * τ / 2) ^ 2 ≤ (M_θ * τ / 2) ^ 2 := by
            have h1 : |θ (sampleTime τ j) * τ / 2| ≤ M_θ * τ / 2 := by
              rw [abs_div, abs_mul, abs_of_pos hτ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              gcongr
              exact hMθ _ ⟨ha_nn, ha_le_T⟩
            simpa [sq_abs] using
              sq_le_sq' (by linarith [abs_nonneg (θ (sampleTime τ j) * τ / 2)]) h1
          have hU_sq := hU_bound' (sampleTime τ j) ⟨ha_nn, ha_le_T⟩
          simp_rw [hsh_eq, mul_pow, integral_const_mul]
          exact mul_le_mul hθ_sq hU_sq (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        have hconst_int : Integrable (fun _ : ℝ≥0 ↦ (M_θ * τ / 2) ^ 2 * M₀)
            (TauCeti.Probability.timeMeasure t.toNNReal) := integrable_const _
        refine (MeasureTheory.integral_mono_ae
          hint2.integral_prod_left hconst_int hs_ae).trans_eq ?_
        rw [integral_const, smul_eq_mul, Measure.real_def, TauCeti.Probability.timeMeasure_univ,
          ENNReal.coe_toReal, Real.coe_toNNReal t ht0.le, mul_comm]
      have htoReal :
          (eLpNorm (TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal) 2 P).toReal ≤
          Real.sqrt (t * ((M_θ * τ / 2) ^ 2 * M₀)) := by
        rw [hiso]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsh2_le).trans_eq
          (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
      exact (integral_abs_le_toReal_eLpNorm_two hg2_mem).trans htoReal
    have hlim3_rhs : Tendsto (fun N : ℕ ↦
        Real.sqrt (t * ((M_θ * (t / (N : ℝ)) / 2) ^ 2 * M₀))) atTop (𝓝 0) := by
      have hτ_lim : Tendsto (fun N : ℕ ↦ t / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hc0 : Continuous fun τ : ℝ ↦ Real.sqrt (t * ((M_θ * τ / 2) ^ 2 * M₀)) := by fun_prop
      simpa only [Function.comp_def, mul_zero, zero_div, zero_pow two_ne_zero, zero_mul,
        Real.sqrt_zero] using hc0.continuousAt.tendsto.comp hτ_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim3_rhs
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound3
  have hpiece1_L1 : Tendsto (fun N : ℕ ↦
      let τ := t / (N : ℝ)
      ∫ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let ε : ℝ := η / (2 * t * (M₀ + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hθ_cont) ε hε
    have hcont_tail : Tendsto (fun N : ℕ ↦
        let τ := t / (N : ℝ)
        t * ((M_θ + |θ_star|) *
          Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        (M_θ * |θ_star| * M₀ / 2) * τ)) atTop (𝓝 0) := by
      have hτ_lim : Tendsto (fun N : ℕ ↦ t / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hc0 : Continuous fun τ : ℝ ↦
          t * ((M_θ + |θ_star|) *
            Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
          (M_θ * |θ_star| * M₀ / 2) * τ) := by fun_prop
      simpa only [Function.comp_def, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_zero]
        using hc0.continuousAt.tendsto.comp hτ_lim
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hcont_tail (η / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (t / δ)
    refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
    have hN1_ge : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let τ : ℝ := t / (N : ℝ)
    have hτ_lt_δ : τ < δ := by
      have hN2' : (t / δ : ℝ) < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hNN2)
      rw [div_lt_iff₀ hδ, mul_comm] at hN2'
      dsimp only [τ]
      rwa [div_lt_iff₀ hNp]
    have hθ_unif : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, |r - s| ≤ τ → |θ r - θ s| ≤ ε :=
      fun s hs r hr hrs ↦
        (hδ_prop r hr s hs (by simpa [Real.dist_eq] using hrs.trans_lt hτ_lt_δ)).le
    obtain ⟨_, habs_le⟩ := integral_abs_trueVelSGDDriftSum_sub_le hB.toIsPreBrownianReal hσ
      ht0 htT hW hOU hUc hU_mem hU_int hU_bound hθ_cont hMθ hN1_ge hθ_unif
    have hε_term : t * (ε * M₀) < η / 2 := by
      dsimp only [ε]
      have heq : t * (η / (2 * t * (M₀ + 1)) * M₀) = (η / 2) * (M₀ / (M₀ + 1)) := by
        have htne : t ≠ 0 := ht0.ne'
        have hMne : M₀ + 1 ≠ 0 := by linarith
        field_simp
      rw [heq]
      have hlt1 : M₀ / (M₀ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    have htail_lt : t * ((M_θ + |θ_star|) *
          Real.sqrt (4 * M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        |θ_star| * Real.sqrt (M₀ * (2 * θ_star ^ 2 * M_U * τ ^ 2 + 2 * σ * τ)) +
        (M_θ * |θ_star| * M₀ / 2) * τ) < η / 2 := by
      have h := hN₁ N hNN1
      rw [Real.dist_eq, sub_zero] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact lt_of_le_of_lt habs_le (by linarith)
  have hint_cont_drift :=
    (integrable_drift_prod (θ_star := θ_star) ht0 htT hUc hU_mem hU_int hθ_cont hMθ).2
  have hcomb_bound : ∀ᶠ N : ℕ in atTop,
      (let τ := t / (N : ℝ)
       ∫ ω, |trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N -
        weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U t.toNNReal ω| ∂P) ≤
      (let τ := t / (N : ℝ)
       ∫ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| ∂P) +
      Real.sqrt σ * ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
        hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω| ∂P +
      Real.sqrt σ * ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω| ∂P := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let τ : ℝ := t / (N : ℝ)
    have hτ : 0 < τ := div_pos ht0 hNp
    have hNT : (N : ℝ) * τ = t := mul_div_cancel₀ t hNp.ne'
    have hgrid_N : grid N N = t.toNNReal := by
      dsimp only [grid]
      rw [gridTime_def, sampleTime_def, Int.cast_natCast, hNT]
    have hmart_split : ∀ ω, trueVelSGDMartSum B U (fun n ↦ θ (sampleTime τ n)) σ τ N ω =
        Real.sqrt σ * TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω +
          Real.sqrt σ * TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω := by
      intro ω
      rw [← hgrid_N,
        TauCeti.Finance.simpleGains_apply_eq_sum (hgrid_mono N) le_rfl B ω,
        TauCeti.Finance.simpleGains_apply_eq_sum (hgrid_mono N) le_rfl B ω,
        trueVelSGDMartSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [a1, a2, grid, τ]
      push_cast
      ring
    have hpt_split : ∀ ω,
        trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N -
          weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U t.toNNReal ω =
        (trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
          weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t) +
        Real.sqrt σ * (TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
          hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω) +
        Real.sqrt σ * TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω := fun ω ↦ by
      rw [hOU.trueVelSGDSum_eq_mart_add_drift hτ.le hW _ N ω, hmart_split ω,
        weightedInnovationIntegral_def, Real.coe_toNNReal t ht0.le]
      ring
    have hpt_le : ∀ ω,
        |trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N -
          weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U t.toNNReal ω| ≤
        |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
          weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| +
        Real.sqrt σ * |TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
          hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω| +
        Real.sqrt σ * |TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω| := by
      intro ω
      rw [hpt_split ω]
      have h1 := abs_add_le
        ((trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
          weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t) +
          Real.sqrt σ * (TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
            hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω))
        (Real.sqrt σ * TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω)
      have h2 := abs_add_le
        (trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
          weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t)
        (Real.sqrt σ * (TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
          hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω))
      have hsqrt_nn : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
      rw [abs_mul, abs_of_nonneg hsqrt_nn] at h1 h2
      linarith
    have hp1_int : Integrable (fun ω ↦
        |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
          weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t|) P :=
      (integrable_trueVelSGDDriftSum hT hUc hU_mem hU_int (fun n ↦ θ (sampleTime τ n)) hτ
        (hNT.le.trans htT) |>.sub hint_cont_drift).abs
    have hp2_int : Integrable (fun ω ↦
        |TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
          hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω|) P :=
      ((hB.integrable_simpleGains_eval (hgrid_mono N) (ha1_adapt N hN) (ha1_mem N hN)
        t.toNNReal).sub ((hB.memLp_itoIntegral hc hH t.toNNReal).integrable one_le_two)).abs
    have hp3_int : Integrable (fun ω ↦
        |TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω|) P :=
      (hB.integrable_simpleGains_eval (hgrid_mono N) (ha2_adapt N hN) (ha2_mem N hN)
        t.toNNReal).abs
    have hmart_int := (trueVelSGDMartSum_condExp_succ hB hτ.le σ
      (fun n ↦ θ (sampleTime τ n)) (ha1_adapt N hN) (ha1_mem N hN)).2.1
    have hdrift_int := integrable_trueVelSGDDriftSum (θ_star := θ_star) hT hUc hU_mem hU_int
      (fun n ↦ θ (sampleTime τ n)) hτ (hNT.le.trans htT)
    have hsum_int : Integrable (fun ω ↦ trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N)
        P := by
      rw [show (fun ω ↦ trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N) =
          fun ω ↦ trueVelSGDMartSum B U (fun n ↦ θ (sampleTime τ n)) σ τ N ω +
            trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω by
        ext ω; exact hOU.trueVelSGDSum_eq_mart_add_drift hτ.le hW _ N ω]
      exact hmart_int.add hdrift_int
    have hwi_int : Integrable (fun ω ↦
        weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U t.toNNReal ω) P := by
      simp_rw [weightedInnovationIntegral_def, Real.coe_toNNReal t ht0.le]
      exact hint_cont_drift.add
        (((hB.memLp_itoIntegral hc hH t.toNNReal).integrable one_le_two).const_mul _)
    have hle := MeasureTheory.integral_mono (hsum_int.sub hwi_int).abs
      ((hp1_int.add (hp2_int.const_mul (Real.sqrt σ))).add
        (hp3_int.const_mul (Real.sqrt σ))) hpt_le
    have h1 := MeasureTheory.integral_add
      (hp1_int.add (hp2_int.const_mul (Real.sqrt σ))) (hp3_int.const_mul (Real.sqrt σ))
    have h2 := MeasureTheory.integral_add hp1_int (hp2_int.const_mul (Real.sqrt σ))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hle h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul] at hle; exact hle
  have hsum_rhs : Tendsto (fun N : ℕ ↦
      (let τ := t / (N : ℝ)
       ∫ ω, |trueVelSGDDriftSum U (fun n ↦ θ (sampleTime τ n)) θ_star τ N ω -
        weightedInnovationDrift (fun _ ↦ 1) θ θ_star (U · ω) t| ∂P) +
      Real.sqrt σ * ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a1 N) B t.toNNReal ω -
        hB.itoIntegral (fun s ω' ↦ (1 : ℝ) * U (s : ℝ) ω') t.toNNReal ω| ∂P +
      Real.sqrt σ * ∫ ω, |TauCeti.Finance.simpleGains (grid N) N (a2 N) B t.toNNReal ω| ∂P)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hpiece1_L1.add (hpiece2_L1.const_mul (Real.sqrt σ))).add
        (hpiece3_L1.const_mul (Real.sqrt σ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_rhs
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hcomb_bound

/-- Full martingale characterization for Eq. (16) (`draft_v1.tex`, lines 158–162): for arbitrary
$\theta_\ast \in \mathbb{R}$, arbitrary square-integrable adapted `IsLinearOU θ_star σ` velocity
process $U^\dagger$ with $\mathbb{E}[(U_s^\dagger)^2] > 0$ on $(0, T)$, and arbitrary continuous
$\theta : [0, T] \to \mathbb{R}$, the discrete true-velocity SGD sum `trueVelSGDSum` converges
in $L^1(P)$ at every $t \in (0, T]$ to the continuous-time weighted innovation stochastic integral
`weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U`, and that limiting horizon-$T$-stopped
process is an `ℱ`-martingale if and only if $\theta_s = \theta_\ast$ for all $s \in [0, T]$. -/
theorem IsLinearOU.martingale_limit_trueVelSGDSum_iff {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {θ_star σ T M_U : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    (hU_adapt : ∀ s ∈ Icc 0 T, StronglyMeasurable[ℱ s.toNNReal] (U s))
    (hU_mem : ∀ s ∈ Icc 0 T, MemLp (U s) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    (hU_var_pos : ∀ s ∈ Ioo 0 T, 0 < ∫ ω, (U s ω) ^ 2 ∂P)
    (hH : TauCeti.BrownianIntegrable ℱ P (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω))
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 T)) :
    (∀ t ∈ Ioc 0 T, Tendsto (fun N : ℕ ↦
      let τ := t / (N : ℝ)
      ∫ ω, |trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N -
        weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U t.toNNReal ω| ∂P)
      atTop (𝓝 0)) ∧
    (Martingale (fun (t : ℝ≥0) ω ↦
        weightedInnovationIntegral hB (fun _ ↦ 1) θ θ_star σ U (min t T.toNNReal) ω) ℱ P ↔
      ∀ s ∈ Icc 0 T, θ s = θ_star) := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨fun t ht ↦ hOU.tendsto_trueVelSGDSum_L1 hB hc hσ ht.1 ht.2 hW hUc hU_adapt hU_mem
    hU_int hU_bound hH hθ_cont, ?_⟩
  obtain ⟨M_θ, hMθ⟩ : ∃ M_θ : ℝ, ∀ s ∈ Icc 0 T, |θ s| ≤ M_θ := by
    rcases (isCompact_Icc.image_of_continuousOn hθ_cont.abs).bddAbove with ⟨M_θ, hM⟩
    exact ⟨M_θ, fun s hs ↦ hM ⟨s, hs, rfl⟩⟩
  have hswap := (integrable_drift_prod (θ_star := θ_star) hT le_rfl hUc hU_mem hU_int hθ_cont hMθ).1
  have hint_prod : Integrable (fun p : Ω × ℝ ↦ (1 : ℝ) * U p.2 p.1 * ((θ p.2 - θ_star) * U p.2 p.1))
      (P.prod (volume.restrict (Ioc 0 T))) :=
    hswap.swap.congr (ae_of_all _ fun ⟨_, _⟩ ↦ by
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]; ring)
  exact martingale_weightedInnovationIntegral_iff hB hc hT continuousOn_const
    (fun _ _ ↦ zero_lt_one) hθ_cont hH hint_prod
    (hOU.continuousOn_integral_sq ⟨hB.toIsPreBrownianReal, hc⟩ hσ hT hW hUc hU_mem hU_int
      hU_bound)
    hU_var_pos

/-- Canonical Wiener-space witness on `stdWienerInfinitePi` driven by `gluedWienerProcess`
showing that all joint hypotheses of `IsLinearOU.martingale_limit_trueVelSGDSum_iff` are
simultaneously inhabited at $\theta_\ast = 1, \sigma = 1, T = 1, M_U = 1$ (realizing $L^1$
convergence, martingale property at $\theta \equiv 1$, and non-martingale failure at
$\theta \equiv 0$). -/
theorem exists_wiener_martingale_limit_trueVelSGDSum_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))))
        (B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ)
        (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B stdWienerInfinitePi)
        (W X U : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ),
        IsLinearOU 1 1 W X U ∧
        (∀ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) →
          (∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun N : ℕ ↦ let τ := t / (N : ℝ)
            ∫ ω, |trueVelSGDSum (U · ω) (fun n ↦ θ (sampleTime τ n)) τ N -
              weightedInnovationIntegral hB (fun _ ↦ 1) θ 1 1 U t.toNNReal ω|
              ∂stdWienerInfinitePi) atTop (𝓝 0)) ∧
          (Martingale (fun (t : ℝ≥0) ω ↦
            weightedInnovationIntegral hB (fun _ ↦ 1) θ 1 1 U (min t 1) ω)
            ℱ stdWienerInfinitePi ↔ ∀ s ∈ Icc (0 : ℝ) 1, θ s = 1)) := by
  obtain ⟨hnt, ℱ, B, hB, W, X, U, hBc, hW, hOU, hUc, hU_adapt, hU_mem, hU_int, hU_bd,
      hU_pos, hH, _⟩ := exists_wiener_filtered_ou_witness
  refine ⟨hnt, ℱ, B, hB, W, X, U, hOU, fun θ hθ_cont ↦ ?_⟩
  simpa using hOU.martingale_limit_trueVelSGDSum_iff hB hBc zero_le_one one_pos hW hUc
    hU_adapt hU_mem hU_int hU_bd hU_pos hH hθ_cont

end TrueVelInnovationLimit

end Papers.arxiv_2406_14738
